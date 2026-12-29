package x86

import (
	"encoding/hex"
	"flag"
	"os"
	"os/exec"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

var update = flag.Bool("update", false, "write down what the encoder gives, for which llvm-mc has to be there")

const known = "testdata/encodings.txt"

// Each instruction stands next to what it is meant to be, in the words of a
// disassembler of others. testdata has the bytes that one has read that way, so
// that the comparison needs none.
var encodings = []struct {
	text  string
	write func(a *asm)
}{
	// All registers, in each part of an instruction.
	{"mov rax, r15", func(a *asm) { a.op(wide, 0x8B, rax, in(r15)) }},
	{"mov r15, rax", func(a *asm) { a.op(wide, 0x8B, r15, in(rax)) }},
	{"mov ecx, r9d", func(a *asm) { a.op(0, 0x8B, rcx, in(r9)) }},
	{"mov word ptr [rsi], r8w", func(a *asm) { a.op(p66, 0x89, r8, at(rsi, 0)) }},
	{"mov byte ptr [rcx], sil", func(a *asm) { a.op(low, 0x88, rsi, at(rcx, 0)) }},
	{"mov byte ptr [rcx], dl", func(a *asm) { a.op(low, 0x88, rdx, at(rcx, 0)) }},
	{"mov byte ptr [r13], r14b", func(a *asm) { a.op(low, 0x88, r14, at(r13, 0)) }},
	{"movzx edi, dil", func(a *asm) { a.op(low, 0x0FB6, rdi, in(rdi)) }},
	{"movzx eax, word ptr [rdi + 2]", func(a *asm) { a.op(0, 0x0FB7, rax, at(rdi, 2)) }},
	// All ways to say where memory is.
	{"mov rdi, qword ptr [rsp]", func(a *asm) { a.move(rdi, at(rsp, 0)) }},
	{"mov rdi, qword ptr [rsp + 8]", func(a *asm) { a.move(rdi, at(rsp, 8)) }},
	{"mov rdi, qword ptr [rsp + 4096]", func(a *asm) { a.move(rdi, at(rsp, 4096)) }},
	{"mov rdi, qword ptr [r12]", func(a *asm) { a.move(rdi, at(r12, 0)) }},
	{"mov rdi, qword ptr [r12 - 128]", func(a *asm) { a.move(rdi, at(r12, -128)) }},
	{"mov rdi, qword ptr [rbp]", func(a *asm) { a.move(rdi, at(rbp, 0)) }},
	{"mov rdi, qword ptr [r13]", func(a *asm) { a.move(rdi, at(r13, 0)) }},
	{"mov rdi, qword ptr [r13 + 128]", func(a *asm) { a.move(rdi, at(r13, 128)) }},
	{"mov r9, qword ptr [rbp + r12]", func(a *asm) { a.move(r9, indexed(rbp, r12, 0, 0)) }},
	{"mov r9, qword ptr [r13 + 8*rbp + 16]", func(a *asm) { a.move(r9, indexed(r13, rbp, 3, 16)) }},
	{"mov r9, qword ptr [r12 + 4*r13 - 4096]", func(a *asm) { a.move(r9, indexed(r12, r13, 2, -4096)) }},
	{"mov r9, qword ptr [rsp + 2*r15]", func(a *asm) { a.move(r9, indexed(rsp, r15, 1, 0)) }},
	{"lea r11, [rdi + rsi - 1]", func(a *asm) { a.op(wide, 0x8D, r11, indexed(rdi, rsi, 0, -1)) }},
	// Constants.
	{"mov ebx, 1", func(a *asm) { a.load(rbx, 1) }},
	{"mov r12d, 4294967295", func(a *asm) { a.load(r12, 1<<32-1) }},
	{"mov rdx, -2", func(a *asm) { a.load(rdx, ^uint64(1)) }},
	{"movabs r13, 9218868437227405312", func(a *asm) { a.load(r13, 0x7FF0000000000000) }},
	{"movabs rsi, 4294967296", func(a *asm) { a.load(rsi, 1<<32) }},
	{"add rdi, -1", func(a *asm) { a.with(wide, add, in(rdi), -1) }},
	{"add r14, 128", func(a *asm) { a.with(wide, add, in(r14), 128) }},
	{"and eax, 4095", func(a *asm) { a.with(0, and, in(rax), 4095) }},
	{"xor r8, 1", func(a *asm) { a.with(wide, xor, in(r8), 1) }},
	{"or rsi, 2147483647", func(a *asm) { a.with(wide, or, in(rsi), 1<<31-1) }},
	{"cmp qword ptr [rsp + 16], 5", func(a *asm) { a.with(wide, cmp, at(rsp, 16), 5) }},
	{"mov qword ptr [r9 + 8], -1", func(a *asm) { a.op(wide, 0xC7, 0, at(r9, 8), small(-1)...) }},
	// Whole numbers.
	{"add rax, r8", func(a *asm) { a.op(wide, add, rax, in(r8)) }},
	{"sub r8d, eax", func(a *asm) { a.op(0, sub, r8, in(rax)) }},
	{"and rcx, qword ptr [rsp + 8]", func(a *asm) { a.op(wide, and, rcx, at(rsp, 8)) }},
	{"or r10, rbx", func(a *asm) { a.op(wide, or, r10, in(rbx)) }},
	{"xor rbx, r10", func(a *asm) { a.op(wide, xor, rbx, in(r10)) }},
	{"sbb r11, r11", func(a *asm) { a.op(wide, sbb, r11, in(r11)) }},
	{"cmp rdi, r14", func(a *asm) { a.op(wide, cmp, rdi, in(r14)) }},
	{"cmp qword ptr [rsp], rdi", func(a *asm) { a.op(wide, 0x39, rdi, at(rsp, 0)) }},
	{"test r9, r9", func(a *asm) { a.test(in(r9)) }},
	{"cmp qword ptr [r15 + 64], 0", func(a *asm) { a.test(at(r15, 64)) }},
	{"neg r13", func(a *asm) { a.op(wide, 0xF7, 3, in(r13)) }},
	{"div rcx", func(a *asm) { a.op(wide, 0xF7, 6, in(rcx)) }},
	{"div dword ptr [rsp + 8]", func(a *asm) { a.op(0, 0xF7, 6, at(rsp, 8)) }},
	{"adc r11, rax", func(a *asm) { a.op(wide, adc, r11, in(rax)) }},
	{"adc qword ptr [rdi + 8], r11", func(a *asm) { a.op(wide, adc-2, r11, at(rdi, 8)) }},
	{"sbb qword ptr [rdi + 8], r11", func(a *asm) { a.op(wide, sbb-2, r11, at(rdi, 8)) }},
	{"adc rcx, 0", func(a *asm) { a.with(wide, adc, in(rcx), 0) }},
	{"test r8b, 1", func(a *asm) { a.op(low, 0xF6, 0, in(r8), 1) }},
	{"shr r8", func(a *asm) { a.op(wide, 0xD1, 5, in(r8)) }},
	{"mulx rcx, r11, qword ptr [r10 + 8]", func(a *asm) { a.vex(mulX, rcx, r11, at(r10, 8)) }},
	{"imul r9, r10", func(a *asm) { a.op(wide, 0x0FAF, r9, in(r10)) }},
	{"imul r9, r10, 100", func(a *asm) { a.op(wide, 0x6B, r9, in(r10), 100) }},
	{"imul r11, r11, 100000000", func(a *asm) { a.op(wide, 0x69, r11, in(r11), small(100000000)...) }},
	{"shl r11, 6", func(a *asm) { a.op(wide, 0xC1, 4, in(r11), 6) }},
	{"shr rdx, 63", func(a *asm) { a.op(wide, 0xC1, 5, in(rdx), 63) }},
	{"bswap r12", func(a *asm) { a.swap(wide, r12) }},
	{"bswap eax", func(a *asm) { a.swap(0, rax) }},
	{"cmovb rdi, rax", func(a *asm) { a.op(wide, 0x0F42, rdi, in(rax)) }},
	{"cmova r9, qword ptr [rsp + 24]", func(a *asm) { a.op(wide, 0x0F47, r9, at(rsp, 24)) }},
	{"cmovae rdi, rcx", func(a *asm) { a.op(wide, 0x0F43, rdi, in(rcx)) }},
	{"cmovs rdi, rcx", func(a *asm) { a.op(wide, 0x0F48, rdi, in(rcx)) }},
	{"cmovl rcx, rdi", func(a *asm) { a.op(wide, 0x0F4C, rcx, in(rdi)) }},
	{"setg bpl", func(a *asm) { a.op(low, 0x0F9F, 0, in(rbp)) }},
	{"bts ecx, edi", func(a *asm) { a.op(0, 0x0FAB, rdi, in(rcx)) }},
	{"tzcnt edi, ecx", func(a *asm) { a.op(pF3, 0x0FBC, rdi, in(rcx)) }},
	{"tzcnt r8, r9", func(a *asm) { a.op(wide|pF3, 0x0FBC, r8, in(r9)) }},
	{"lzcnt rdx, rdx", func(a *asm) { a.op(wide|pF3, 0x0FBD, rdx, in(rdx)) }},
	{"popcnt r8, rdi", func(a *asm) { a.op(wide|pF3, 0x0FB8, r8, in(rdi)) }},
	{"andn rax, r9, qword ptr [rsp]", func(a *asm) { a.vex(andNot, rax, r9, at(rsp, 0)) }},
	{"bzhi rdi, rcx, rdi", func(a *asm) { a.vex(cutX, rdi, rdi, in(rcx)) }},
	{"shlx r8, rdi, r11", func(a *asm) { a.vex(shlX, r8, r11, in(rdi)) }},
	{"shrx rdi, qword ptr [rsp + 8], rcx", func(a *asm) { a.vex(shrX, rdi, rcx, at(rsp, 8)) }},
	{"sarx rdi, qword ptr [rsp + 8], rcx", func(a *asm) { a.vex(sarX, rdi, rcx, at(rsp, 8)) }},
	{"rorx r10d, edi, 7", func(a *asm) { a.vex(rorX, r10, nothing, in(rdi), 7) }},
	{"rorx rdi, r10, 41", func(a *asm) { a.vex(rorX|vW, rdi, nothing, in(r10), 41) }},
	{"mulx rdx, r11, r8", func(a *asm) { a.vex(mulX, rdx, r11, in(r8)) }},
	// Between threads and with the system.
	{"xchg qword ptr [r8], rcx", func(a *asm) { a.op(wide, 0x87, rcx, at(r8, 0)) }},
	{"lock xadd qword ptr [r11], rsi", func(a *asm) { a.op(wide|locked, 0x0FC1, rsi, at(r11, 0)) }},
	{"lock cmpxchg qword ptr [rdi + 8], rdx", func(a *asm) { a.op(wide|locked, 0x0FB1, rdx, at(rdi, 8)) }},
	{"pause", func(a *asm) { a.bytes(0xF3, 0x90) }},
	{"call r11", func(a *asm) { a.Blr(16) }},
	{"jmp r11", func(a *asm) { a.Br(16) }},
	{"syscall", func(a *asm) { a.bytes(0x0F, 0x05) }},
	{"cpuid", func(a *asm) { a.bytes(0x0F, 0xA2) }},
	{"xgetbv", func(a *asm) { a.bytes(0x0F, 0x01, 0xD0) }},
	{"push rax", func(a *asm) { a.bytes(0x50) }},
	{"push rdx", func(a *asm) { a.bytes(0x52) }},
	{"pop rdx", func(a *asm) { a.bytes(0x5A) }},
	{"pop rax", func(a *asm) { a.bytes(0x58) }},
	{"ret", func(a *asm) { a.Ret() }},
	// Floats.
	{"vmovsd xmm9, qword ptr [rsp + 8]", func(a *asm) { a.vex(loadD, 9, nothing, at(rsp, 8)) }},
	{"vmovsd qword ptr [r12 + 8*rax], xmm3", func(a *asm) { a.vex(storeD, 3, nothing, indexed(r12, rax, 3, 0)) }},
	{"vmovapd xmm1, xmm12", func(a *asm) { a.vex(moveD, 1, nothing, in(12)) }},
	{"vmovq xmm12, r9", func(a *asm) { a.vex(loadX, 12, nothing, in(r9)) }},
	{"vmovq r9, xmm12", func(a *asm) { a.vex(storeX, 12, nothing, in(r9)) }},
	{"vmovd xmm12, ecx", func(a *asm) { a.vex(load4, 12, nothing, in(rcx)) }},
	{"vmovd dword ptr [rdi], xmm13", func(a *asm) { a.vex(storeX&^vW, 13, nothing, at(rdi, 0)) }},
	{"vmovq xmm14, qword ptr [rsi]", func(a *asm) { a.vex(loadQ, 14, nothing, at(rsi, 0)) }},
	{"vmovq qword ptr [rsi], xmm14", func(a *asm) { a.vex(storeQ, 14, nothing, at(rsi, 0)) }},
	{"vaddsd xmm0, xmm1, xmm2", func(a *asm) { a.vex(addSD, 0, 1, in(2)) }},
	{"vsubsd xmm8, xmm9, xmm10", func(a *asm) { a.vex(subSD, 8, 9, in(10)) }},
	{"vmulsd xmm3, xmm3, qword ptr [rsp]", func(a *asm) { a.vex(mulSD, 3, 3, at(rsp, 0)) }},
	{"vdivsd xmm3, xmm4, xmm5", func(a *asm) { a.vex(divSD, 3, 4, in(5)) }},
	{"vsqrtsd xmm3, xmm4, xmm4", func(a *asm) { a.vex(rootSD, 3, 4, in(4)) }},
	{"vroundsd xmm3, xmm4, xmm4, 9", func(a *asm) { a.vex(roundSD, 3, 4, in(4), down) }},
	{"vroundpd ymm3, ymm4, 10", func(a *asm) { a.vex(roundPD|v256, 3, nothing, in(4), up) }},
	{"vucomisd xmm8, xmm1", func(a *asm) { a.vex(testD, 8, nothing, in(1)) }},
	{"vcvtsi2sd xmm2, xmm2, r9", func(a *asm) { a.vex(ofInt, 2, 2, in(r9)) }},
	{"vcvttsd2si r9, xmm2", func(a *asm) { a.vex(toInt, r9, nothing, in(2)) }},
	{"vcmplt_oqsd xmm13, xmm1, xmm2", func(a *asm) { a.vex(cmpSD, 13, 1, in(2), 17) }},
	{"vcmple_oqpd ymm13, ymm1, ymm2", func(a *asm) { a.vex(cmpSD^packed|v256, 13, 1, in(2), 18) }},
	{"vcmpunordpd xmm13, xmm1, xmm1", func(a *asm) { a.vex(cmpSD^packed, 13, 1, in(1), 3) }},
	{"vblendvpd xmm1, xmm2, xmm3, xmm13", func(a *asm) { a.vex(pickPD, 1, 2, in(3), 13<<4) }},
	{"vfmadd231sd xmm1, xmm2, xmm3", func(a *asm) { a.vex(fma231, 1, 2, in(3)) }},
	{"vfmadd213sd xmm1, xmm2, xmm3", func(a *asm) { a.vex(fma213, 1, 2, in(3)) }},
	{"vfmadd132sd xmm1, xmm2, xmm3", func(a *asm) { a.vex(fma132, 1, 2, in(3)) }},
	{"vfmadd231pd ymm1, ymm2, ymm3", func(a *asm) { a.vex(fma231^onAll, 1, 2, in(3)) }},
	{"vfmadd213pd ymm1, ymm2, ymm3", func(a *asm) { a.vex(fma213^onAll, 1, 2, in(3)) }},
	{"vfmadd132pd ymm1, ymm2, ymm3", func(a *asm) { a.vex(fma132^onAll, 1, 2, in(3)) }},
	{"vfmadd231pd xmm1, xmm2, xmm3", func(a *asm) { a.vex(fma231^(onAll&^v256), 1, 2, in(3)) }},
	{"vaddpd ymm1, ymm2, ymm3", func(a *asm) { a.vex(addSD^packed|v256, 1, 2, in(3)) }},
	{"vsubpd ymm1, ymm2, ymm3", func(a *asm) { a.vex(subSD^packed|v256, 1, 2, in(3)) }},
	{"vmulpd ymm1, ymm2, ymm3", func(a *asm) { a.vex(mulSD^packed|v256, 1, 2, in(3)) }},
	{"vdivpd ymm1, ymm2, ymm3", func(a *asm) { a.vex(divSD^packed|v256, 1, 2, in(3)) }},
	{"vsqrtpd ymm1, ymm3", func(a *asm) { a.vex(rootSD^packed|v256, 1, nothing, in(3)) }},
	{"vxorps xmm1, xmm1, xmm1", func(a *asm) { a.vex(xorPS, 1, 1, in(1)) }},
	{"vxorpd xmm1, xmm2, xmm3", func(a *asm) { a.vex(xorPD, 1, 2, in(3)) }},
	{"vandpd ymm1, ymm2, ymm3", func(a *asm) { a.vex(andPD|v256, 1, 2, in(3)) }},
	{"vorpd ymm1, ymm2, ymm3", func(a *asm) { a.vex(orPD|v256, 1, 2, in(3)) }},
	// Bytes.
	{"vmovdqu ymm9, ymmword ptr [rdi + r11 + 32]", func(a *asm) { a.vex(loadV|v256, 9, nothing, indexed(rdi, r11, 0, 32)) }},
	{"vmovdqu ymmword ptr [rsp - 64], ymm9", func(a *asm) { a.vex(storeV|v256, 9, nothing, at(rsp, -64)) }},
	{"vmovdqu xmm0, xmmword ptr [rsi]", func(a *asm) { a.vex(loadV, 0, nothing, at(rsi, 0)) }},
	{"vpaddb ymm1, ymm12, ymm3", func(a *asm) { a.vex(addB|v256, 1, 12, in(3)) }},
	{"vpaddd ymm1, ymm2, ymm3", func(a *asm) { a.vex(add4|v256, 1, 2, in(3)) }},
	{"vpaddq ymm1, ymm2, ymm3", func(a *asm) { a.vex(add8|v256, 1, 2, in(3)) }},
	{"vpcmpeqd ymm1, ymm2, ymm3", func(a *asm) { a.vex(same4|v256, 1, 2, in(3)) }},
	{"vpminud ymm9, ymm2, ymm13", func(a *asm) { a.vex(min4|v256, 9, 2, in(13)) }},
	{"vpmulld ymm1, ymm2, ymm3", func(a *asm) { a.vex(times4|v256, 1, 2, in(3)) }},
	{"vpmovzxwq ymm1, qword ptr [rsi + 8]", func(a *asm) { a.vex(wide2|v256, 1, nothing, at(rsi, 8)) }},
	{"vshufps ymm1, ymm2, ymm3, 136", func(a *asm) { a.vex(mixPS|v256, 1, 2, in(3), 0x88) }},
	{"vpcmpgtq ymm1, ymm2, ymm3", func(a *asm) { a.vex(over8|v256, 1, 2, in(3)) }},
	{"vpsubd ymm1, ymm2, ymm3", func(a *asm) { a.vex(sub4|v256, 1, 2, in(3)) }},
	{"vpinsrb xmm1, xmm2, byte ptr [rsi], 0", func(a *asm) { a.vex(put1, 1, 2, at(rsi, 0), 0) }},
	{"vpmovzxbq ymm1, dword ptr [rsi]", func(a *asm) { a.vex(wide1|v256, 1, nothing, at(rsi, 0)) }},
	{"vpmovzxdq ymm1, xmmword ptr [rsi]", func(a *asm) { a.vex(wide4|v256, 1, nothing, at(rsi, 0)) }},
	{"vpsubb ymm1, ymm2, ymm3", func(a *asm) { a.vex(subB|v256, 1, 2, in(3)) }},
	{"vpand ymm1, ymm2, ymm3", func(a *asm) { a.vex(andV|v256, 1, 2, in(3)) }},
	{"vpor ymm1, ymm2, ymm3", func(a *asm) { a.vex(orV|v256, 1, 2, in(3)) }},
	{"vpxor ymm1, ymm2, ymm3", func(a *asm) { a.vex(xorV|v256, 1, 2, in(3)) }},
	{"vpcmpeqb ymm1, ymm2, ymm3", func(a *asm) { a.vex(sameB|v256, 1, 2, in(3)) }},
	{"vpcmpeqq ymm1, ymm2, ymm3", func(a *asm) { a.vex(same8|v256, 1, 2, in(3)) }},
	{"vpminub ymm11, ymm2, ymm3", func(a *asm) { a.vex(minB|v256, 11, 2, in(3)) }},
	{"vpshufb ymm1, ymm2, ymm13", func(a *asm) { a.vex(lookup|v256, 1, 2, in(13)) }},
	{"vpsrlw ymm11, ymm9, 4", func(a *asm) { a.vex(shift2|v256, 2, 11, in(9), 4) }},
	{"vpsrlq ymm11, ymm9, 32", func(a *asm) { a.vex(shift8|v256, 2, 11, in(9), 32) }},
	{"vpslld ymm13, ymm4, 12", func(a *asm) { a.vex(shift4|v256, 6, 13, in(4), 12) }},
	{"vpsrld xmm4, xmm4, 20", func(a *asm) { a.vex(shift4, 2, 4, in(4), 20) }},
	{"vpunpckldq ymm12, ymm0, ymm1", func(a *asm) { a.vex(low4|v256, 12, 0, in(1)) }},
	{"vpunpckhdq ymm13, ymm0, ymm1", func(a *asm) { a.vex(high4|v256, 13, 0, in(1)) }},
	{"vpunpcklqdq xmm0, xmm12, xmm14", func(a *asm) { a.vex(low8, 0, 12, in(14)) }},
	{"vpunpckhqdq xmm1, xmm12, xmm14", func(a *asm) { a.vex(high8, 1, 12, in(14)) }},
	{"vpsllq ymm11, ymm9, 6", func(a *asm) { a.vex(shift8|v256, 6, 11, in(9), 6) }},
	{"vpmovmskb ecx, ymm10", func(a *asm) { a.vex(signs|v256, rcx, nothing, in(10)) }},
	{"vpsadbw ymm15, ymm2, ymm3", func(a *asm) { a.vex(sumB|v256, 15, 2, in(3)) }},
	{"vpmaddubsw ymm15, ymm2, ymm3", func(a *asm) { a.vex(pairs1|v256, 15, 2, in(3)) }},
	{"vpmaddwd ymm15, ymm2, ymm3", func(a *asm) { a.vex(pairs2|v256, 15, 2, in(3)) }},
	{"vpmuludq xmm1, xmm2, xmm3", func(a *asm) { a.vex(mul4, 1, 2, in(3)) }},
	{"vptest xmm13, xmm13", func(a *asm) { a.vex(testV, 13, nothing, in(13)) }},
	{"vpblendvb ymm1, ymm2, ymm3, ymm4", func(a *asm) { a.vex(pickB|v256, 1, 2, in(3), 4<<4) }},
	{"vpblendd ymm1, ymm2, ymm3, 170", func(a *asm) { a.vex(pick4|v256, 1, 2, in(3), 0xAA) }},
	{"vpbroadcastb ymm1, byte ptr [r15 + 8]", func(a *asm) { a.vex(every1|v256, 1, nothing, at(r15, 8)) }},
	{"vpbroadcastw xmm1, word ptr [rdi]", func(a *asm) { a.vex(every2, 1, nothing, at(rdi, 0)) }},
	{"vpbroadcastd ymm1, xmm1", func(a *asm) { a.vex(every4|v256, 1, nothing, in(1)) }},
	{"vpbroadcastq ymm1, xmm1", func(a *asm) { a.vex(every8|v256, 1, nothing, in(1)) }},
	{"vextracti128 xmm15, ymm12, 1", func(a *asm) { a.vex(upper, 12, nothing, in(15), 1) }},
	{"vpinsrw xmm13, xmm13, word ptr [rdi + 1], 1", func(a *asm) { a.vex(put2, 13, 13, at(rdi, 1), 1) }},
	{"vpinsrd xmm13, xmm13, dword ptr [rdi + 1], 1", func(a *asm) { a.vex(put4, 13, 13, at(rdi, 1), 1) }},
	{"vpinsrq xmm13, xmm13, qword ptr [rdi + 1], 1", func(a *asm) { a.vex(put8, 13, 13, at(rdi, 1), 1) }},
	{"vpextrb byte ptr [rdi], xmm13, 0", func(a *asm) { a.vex(take1, 13, nothing, at(rdi, 0), 0) }},
	{"vpextrw word ptr [rdi], xmm13, 0", func(a *asm) { a.vex(take2, 13, nothing, at(rdi, 0), 0) }},
	{"vpextrq r8, xmm1, 1", func(a *asm) { a.vex(take8, 1, nothing, in(r8), 1) }},
}

func TestEncodings(t *testing.T) {
	var lines []string
	for _, e := range encodings {
		a := &asm{}
		e.write(a)
		lines = append(lines, hex.EncodeToString(a.code)+" "+e.text)
	}
	if *update {
		reads(t, lines)
		if err := os.WriteFile(known, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	data, err := os.ReadFile(known)
	if err != nil {
		t.Fatal(err)
	}
	want := strings.Split(strings.TrimSuffix(string(data), "\n"), "\n")
	if len(want) != len(lines) {
		t.Fatalf("%d instructions are known and %d are written", len(want), len(lines))
	}
	for i := range lines {
		if lines[i] != want[i] {
			t.Errorf("got %s, which should be %s", lines[i], want[i])
		}
	}
}

// TestReads asks a disassembler, if there is one, for its opinion on what is
// known.
func TestReads(t *testing.T) {
	if _, err := exec.LookPath("llvm-mc"); err != nil {
		t.Skip("llvm-mc is not in PATH")
	}
	data, err := os.ReadFile(known)
	if err != nil {
		t.Fatal(err)
	}
	reads(t, strings.Split(strings.TrimSuffix(string(data), "\n"), "\n"))
}

func reads(t *testing.T, lines []string) {
	var in strings.Builder
	for _, l := range lines {
		code, _, _ := strings.Cut(l, " ")
		for i := 0; i < len(code); i += 2 {
			in.WriteString("0x" + code[i:i+2] + " ")
		}
		in.WriteString("\n")
	}
	c := exec.Command("llvm-mc", "-disassemble", "-triple=x86_64", "-mcpu=x86-64-v3", "--output-asm-variant=1")
	c.Stdin = strings.NewReader(in.String())
	out, err := c.CombinedOutput()
	if err != nil {
		t.Fatal(err, string(out))
	}
	var got []string
	for _, l := range strings.Split(strings.ReplaceAll(string(out), "lock\n", "lock "), "\n") {
		l, _, _ = strings.Cut(l, "#")
		if l = strings.Join(strings.Fields(l), " "); l != "" && !strings.HasPrefix(l, ".") {
			got = append(got, l)
		}
	}
	if len(got) != len(lines) {
		t.Fatalf("%d instructions became %d:\n%s", len(lines), len(got), out)
	}
	for i, l := range lines {
		if code, text, _ := strings.Cut(l, " "); got[i] != text {
			t.Errorf("%s is %q and not %q", code, got[i], text)
		}
	}
}

// Jumps are short where they can be, whatever lies between.
func TestJumps(t *testing.T) {
	for _, n := range []int{0, 1, 126, 127, 128, 129, 130, 131, 1000, 70000} {
		a := &asm{labels: map[string]place{}}
		a.B("end")
		start := a.Here()
		a.Bcond(native.Lo, "end")
		a.bytes(make([]byte, n)...)
		a.B("start")
		a.Label("end")
		end := a.Here()
		a.Align()
		aligned := a.Here()
		a.labels["start"] = a.places[start]
		code, where, err := a.Finish()
		if err != nil {
			t.Fatal(err)
		}
		// target gives where the jump at i goes, and where the next one is.
		target := func(i int) (int, int) {
			far := func(at int) int {
				return at + 4 + int(int32(uint32(code[at])|uint32(code[at+1])<<8|uint32(code[at+2])<<16|uint32(code[at+3])<<24))
			}
			switch b := code[i]; {
			case b == 0xEB || b == 0x72:
				return i + 2 + int(int8(code[i+1])), i + 2
			case b == 0xE9:
				return far(i + 1), i + 5
			case b == 0x0F && code[i+1] == 0x82:
				return far(i + 2), i + 6
			}
			t.Fatalf("%d bytes: no jump at %d in % x", n, i, code)
			return 0, 0
		}
		to, next := target(0)
		if to != where(end) || next != where(start) {
			t.Errorf("%d bytes: the first jump goes to %d and not %d", n, to, where(end))
		}
		if to, next = target(next); to != where(end) {
			t.Errorf("%d bytes: the second jump goes to %d and not %d", n, to, where(end))
		}
		if to, next = target(next + n); to != where(start) || next != where(end) {
			t.Errorf("%d bytes: the last jump goes to %d and not %d", n, to, where(start))
		}
		if where(aligned)%16 != 0 || where(aligned)-where(end) > 15 {
			t.Errorf("%d bytes: the room at the end goes from %d to %d", n, where(end), where(aligned))
		}
		if short := code[0] == 0xEB; short != (n+2 <= 125) {
			t.Errorf("%d bytes: the first jump has %d bytes", n, where(start))
		}
	}
}
