#include <metal_stdlib>
using namespace metal;

struct Point { float4 place [[position]]; float2 p; };

struct Rocket { packed_float2 at; float age; };
struct Facts { float now, wide, since, lit, note, a, b, c; Rocket sky[5]; };
struct Line { float now, wide, since, y, high, columns, rows, kind; };

vertex Point everywhere(uint i [[vertex_id]], const device packed_float2 *at [[buffer(0)]], constant Facts &f [[buffer(1)]]) {
    float2 p = at[i];
    return { float4(p, 0, 1), p * float2(f.wide, 1) };
}

float hash(float2 p) {
    float3 q = fract(float3(p.xyx) * 0.1031);
    q += dot(q, q.yzx + 33.33);
    return fract((q.x + q.y) * q.z);
}

float noise(float2 p) {
    float2 i = floor(p), f = fract(p);
    f = f * f * (3 - 2 * f);
    return mix(mix(hash(i), hash(i + float2(1, 0)), f.x), mix(hash(i + float2(0, 1)), hash(i + 1), f.x), f.y);
}

float3 hue(float h) { return 0.5 + 0.5 * cos(6.2832 * (h + float3(0, 0.33, 0.67))); }

// How much of a pixel lies within a shape whose edge is at 0.
float in(float d) { float w = max(fwidth(d), 1e-4); return 1 - smoothstep(-w, w, d); }

float box(float2 p, float2 size, float round) {
    float2 q = abs(p) - size + round;
    return length(max(q, 0.0)) + min(max(q.x, q.y), 0.0) - round;
}

// A triangle with its tip at 0 that gets wider below.
float tier(float2 p, float half_, float high) {
    float2 n = normalize(float2(high, half_));
    float sag = -high - 0.018 * cos(p.x * 46.0);
    return max(dot(float2(abs(p.x), p.y), n), sag - p.y);
}

float star5(float2 p, float r, float inner) {
    const float2 a = float2(0.809016994, -0.587785252), b = float2(-a.x, a.y);
    p.x = abs(p.x);
    p -= 2 * max(dot(a, p), 0.0) * a;
    p -= 2 * max(dot(b, p), 0.0) * b;
    p.x = abs(p.x);
    p.y -= r;
    float2 ba = inner * float2(-a.y, a.x) - float2(0, 1);
    float h = clamp(dot(p, ba) / dot(ba, ba), 0.0, r);
    return length(p - ba * h) * sign(p.y * ba.x - p.x * ba.y);
}

float ground(float x) { return -0.56 + 0.05 * sin(x * 1.7 + 0.6) + 0.02 * sin(x * 4.1); }

float3 sky(float2 p, constant Facts &f) {
    float h = p.y * 0.5 + 0.5;
    float3 c = mix(float3(0.16, 0.13, 0.33), float3(0.015, 0.025, 0.10), smoothstep(0.1, 1.0, h));
    float2 s = p * 26;
    float2 cell = floor(s);
    float pick = hash(cell);
    if (pick > 0.86) {
        float2 at = fract(s) - 0.5 - 0.3 * (float2(hash(cell + 7), hash(cell + 13)) - 0.5);
        c += smoothstep(0.09, 0.0, length(at)) * (0.55 + 0.45 * sin(f.now * (1 + 3 * hash(cell + 3)) + pick * 90)) * float3(0.9, 0.95, 1);
    }
    // Northern lights.
    float wave = p.y - 0.18 - 0.16 * noise(float2(p.x * 1.3 + f.now * 0.06, 1)) - 0.05 * sin(p.x * 3 + f.now * 0.3);
    float rays = 0.55 + 0.45 * noise(float2(p.x * 11 + f.now * 0.25, f.now * 0.15));
    c += rays * exp(-max(wave, 0.0) * 4.5) * smoothstep(-0.07, 0.04, wave) * mix(float3(0.05, 0.42, 0.30), float3(0.30, 0.12, 0.45), saturate(wave * 2.2)) * 0.75;
    // The moon.
    float2 m = p - float2(f.wide - 0.24, 0.72);
    float face = in(length(m) - 0.105);
    c += float3(1, 0.93, 0.75) * 0.16 * exp(-max(length(m) - 0.1, 0.0) * 6);
    return mix(c, float3(1, 0.95, 0.82) * (0.86 + 0.14 * noise(m * 22)), face);
}

float3 burst(float2 p, constant Facts &f) {
    float3 c = 0;
    for (int r = 0; r < 5; r++) {
        float t = f.sky[r].age;
        if (t < 0 || t > 2.2) continue;
        float2 q = p - float2(f.sky[r].at);
        float seed = f.sky[r].at.x * 17.3 + f.sky[r].at.y * 31.7;
        c += hue(seed) * exp(-dot(q, q) * 30) * exp(-t * 9) * 1.5;
        float far = 0.48 * (1 - exp(-2.6 * t));
        for (int i = 0; i < 42; i++) {
            float a = 6.2832 * (i + hash(float2(i, seed))) / 42;
            float v = far * (0.45 + 0.55 * hash(float2(seed, i)));
            float2 at = float2(cos(a), sin(a)) * v - float2(0, 0.16 * t * t);
            float d = length(q - at);
            float fade = exp(-1.7 * t) * smoothstep(2.2, 1.6, t);
            c += mix(hue(seed + 0.12 * hash(float2(i, 3))), float3(1), 0.25) * fade * (0.000055 / (d * d + 0.00004)) * (0.7 + 0.3 * sin(t * 40 + i));
        }
    }
    return c;
}

float3 tree(float3 c, float2 p, constant Facts &f) {
    float2 q = p - float2(-0.98 * f.wide / 1.57, -0.60);
    if (abs(q.x) > 0.6 || q.y > 1.5 || q.y < -0.15) return c;
    c = mix(c, float3(0.0, 0.01, 0.05), 0.35 * exp(-dot(q * float2(2.6, 13), q * float2(2.6, 13))));
    c = mix(c, float3(0.27, 0.15, 0.08) * (0.7 + 0.5 * noise(q * float2(90, 8))), in(box(q - float2(0, 0.03), float2(0.035, 0.09), 0.01)));
    for (int i = 0; i < 4; i++) {
        float half_ = 0.34 - 0.065 * i;
        float high = 0.34 - 0.03 * i;
        float2 u = q - float2(0, 0.42 + 0.155 * i);
        float d = tier(u, half_, high);
        float body = in(d);
        float needles = noise(u * float2(110, 60) + i * 9);
        float3 green = mix(float3(0.02, 0.17, 0.12), float3(0.07, 0.42, 0.22), saturate(0.55 - u.x * 1.6) * (0.55 + 0.45 * needles));
        green *= 0.55 + 0.45 * smoothstep(-0.02, -high, u.y);
        // Snow on the ends of the branches.
        float snow = smoothstep(-0.034 - 0.02 * noise(u * 34 + i), -0.006, d) * smoothstep(-0.05, -high * 0.6, u.y);
        c = mix(c, mix(green, float3(0.85, 0.92, 1.0), snow * 0.85), body);
    }
    float beat = exp(-3.5 * f.since);
    for (int i = 0; i < 30; i++) {
        int row = i % 10;
        float y = 0.13 + 0.078 * row;
        float reach = max(0.29 - 0.29 * row / 10.5, 0.02) * (0.86 + 0.14 * sin(row * 5.0));
        float x = (float(i / 10) - 1 + 0.25 * sin(row * 2.3)) * reach * 0.8;
        float2 at = q - float2(x, y);
        float3 tint = hue(float(i) * 0.31);
        float on = 0.35 + 0.65 * pow(0.5 + 0.5 * sin(f.now * 2.1 + i * 2.4), 2.0) + 0.9 * beat * float((i + int(f.note)) % 3 == 0);
        float d = length(at);
        c = mix(c, mix(tint, float3(1), 0.35) * (0.5 + 0.6 * on), in(d - 0.0125));
        c += tint * on * 0.00028 / (d * d + 0.0008) * smoothstep(0.25, 0.1, d);
    }
    float2 s = q - float2(0, 0.905);
    float l = length(s);
    float star = star5(s, 0.062, 0.45);
    c = mix(c, mix(float3(1, 0.72, 0.15), float3(1, 0.96, 0.7), saturate(s.y * 12 + 0.5)), in(star));
    c += float3(1, 0.75, 0.3) * (0.0022 + 0.0022 * beat) / (l * l + 0.006) * smoothstep(0.55, 0.2, l);
    return c;
}

float3 gift(float3 c, float2 q, float2 size, float3 paper, float3 ribbon) {
    float2 u = q - float2(0, size.y);
    float d = box(u, size, 0.008);
    float3 g = paper * (0.72 + 0.28 * smoothstep(-size.x, size.x, -u.x)) * (0.93 + 0.07 * step(0.5, fract((u.x + u.y) * 26)));
    g = mix(g, ribbon, step(abs(u.x), 0.014));
    g = mix(g, ribbon * 0.9, step(abs(u.y - size.y * 0.35), 0.011));
    c = mix(c, g, in(d));
    float2 b = float2(abs(u.x) - 0.026, u.y - size.y - 0.016);
    float bow = abs(length(b * float2(1, 1.5)) - 0.021) - 0.0065;
    return mix(c, ribbon, in(bow));
}

float3 cake(float3 c, float2 p, constant Facts &f) {
    float2 q = p - float2(0.62 * f.wide / 1.57, -0.66);
    if (abs(q.x) > 0.75 || q.y < -0.35 || q.y > 1.2) return c;
    float warm = f.lit * (0.9 + 0.1 * sin(f.now * 13) * sin(f.now * 7.3));
    c += float3(1, 0.55, 0.2) * 0.20 * warm * exp(-dot(q - float2(0, 0.45), q - float2(0, 0.45)) * 5) * smoothstep(0.75, 0.35, length(q - float2(0, 0.45)));
    c = mix(c, float3(0.0, 0.01, 0.05), 0.4 * exp(-dot(q * float2(1.9, 15), q * float2(1.9, 15))));
    // The plate.
    c = mix(c, mix(float3(0.62, 0.68, 0.8), float3(0.97, 0.98, 1), saturate(0.5 - q.x)), in(length(q * float2(1, 8.5)) - 0.43));
    for (int i = 0; i < 2; i++) {
        float2 size = i == 0 ? float2(0.35, 0.105) : float2(0.235, 0.085);
        float2 u = q - float2(0, i == 0 ? 0.115 : 0.300);
        float d = box(u, size, 0.03);
        float light = 0.74 + 0.26 * cos(u.x / size.x * 1.35 + 0.35);
        float3 dough = i == 0 ? float3(0.98, 0.62, 0.70) : float3(1.0, 0.86, 0.72);
        dough = mix(dough, dough * float3(0.78, 0.52, 0.5), smoothstep(0.012, 0.004, abs(u.y + size.y * 0.42)));
        // Cream that runs down the side.
        float drip = size.y * 0.42 - 0.026 * sin(u.x * 52 + i * 2) - 0.014 * sin(u.x * 23 + 1);
        float cream = smoothstep(drip - 0.004, drip + 0.004, u.y);
        dough = mix(dough, float3(1, 0.985, 0.96), cream);
        float2 cell = floor(u * 34);
        float2 bit = fract(u * 34) - 0.5;
        float turn = hash(cell + i) * 6.28;
        bit = float2(bit.x * cos(turn) - bit.y * sin(turn), bit.x * sin(turn) + bit.y * cos(turn));
        float crumb = in(box(bit, float2(0.26, 0.085), 0.08)) * step(0.62, hash(cell + 5 + i));
        dough = mix(dough, hue(hash(cell + 9)), crumb * 0.9 * (0.35 + 0.65 * cream));
        c = mix(c, dough * light * (0.8 + 0.28 * warm), in(d));
        // Cherries around the lower one.
        if (i == 0) for (int k = -4; k <= 4; k++) {
            if (abs(k) < 4 && abs(k) * 0.075 < 0.235) continue;
            float2 r = q - float2(k * 0.075, 0.232);
            c = mix(c, float3(0.85, 0.06, 0.13) + 0.6 * exp(-dot(r - float2(-0.008, 0.008), r - float2(-0.008, 0.008)) * 26000), in(length(r) - 0.021));
        }
    }
    for (int k = 0; k < 5; k++) {
        float x = (k - 2) * 0.088;
        float high = 0.062 - 0.007 * abs(k - 2);
        float2 u = q - float2(x, 0.385 + high);
        float3 wax = mix(hue(k * 0.21 + 0.05), float3(1), 0.35);
        wax = mix(wax, float3(1), step(0.5, fract((u.y + u.x * 0.8) * 22)) * 0.75);
        c = mix(c, wax * (0.8 + 0.25 * warm), in(box(u, float2(0.0115, high), 0.004)));
        float2 v = u - float2(0, high + 0.011);
        c = mix(c, float3(0.1), in(box(v, float2(0.0018, 0.011), 0.001)));
        v.y -= 0.036;
        v.x += 0.010 * (noise(float2(f.now * 4.5, k * 9)) - 0.5) * (1 + v.y * 40);
        float size = max(f.lit, 0.001);
        float2 w = v / size;
        float flame = length(float2(w.x * (1.75 + 26 * max(w.y + 0.012, 0.0)), w.y)) - 0.030;
        c = mix(c, mix(float3(1, 0.42, 0.06), float3(1, 0.96, 0.62), saturate(-flame * 55)), in(flame * size) * smoothstep(0.05, 0.3, f.lit));
        c += float3(1, 0.58, 0.18) * warm * 0.0016 / (dot(v, v) + 0.0035) * smoothstep(0.55, 0.2, length(v));
        // Smoke when they are out.
        float up = v.y + 0.03;
        float wisp = v.x - 0.018 * sin(up * 30 - f.now * 3 + k) * smoothstep(0.0, 0.2, up);
        c += 0.17 * (1 - f.lit) * smoothstep(0.0, 0.03, up) * smoothstep(0.34, 0.05, up) * exp(-wisp * wisp * 16000);
    }
    return c;
}

fragment float4 scene(Point at [[stage_in]], constant Facts &f [[buffer(1)]]) {
    float2 p = at.p;
    float3 c = sky(p, f);
    float3 fire = burst(p, f);
    c += fire;
    // Hills with a wood on the far one.
    float far = -0.30 + 0.10 * sin(p.x * 1.3 + 2) + 0.04 * sin(p.x * 3.7);
    float wood = far + 0.075 * hash(float2(floor(p.x * 24), 4)) * (1 - 2 * abs(fract(p.x * 24) - 0.5)) + 0.01;
    c = mix(c, float3(0.045, 0.07, 0.16), in(p.y - wood));
    c = mix(c, mix(float3(0.13, 0.17, 0.33), float3(0.24, 0.30, 0.50), saturate((p.y - far) * 5 + 1)), in(p.y - far));
    float near = ground(p.x);
    float3 snow = mix(float3(0.42, 0.52, 0.76), float3(0.78, 0.86, 0.98), saturate((p.y - near) * 3.2 + 1));
    snow *= 0.93 + 0.07 * noise(p * 40);
    snow += step(0.985, hash(floor(p * 190))) * (0.5 + 0.5 * sin(f.now * 3 + hash(floor(p * 190) + 1) * 60)) * 0.3;
    snow += float3(1, 0.5, 0.18) * 0.22 * f.lit * exp(-pow((p.x - 0.62 * f.wide / 1.57) * 1.7, 2.0)) * smoothstep(-1.0, -0.6, p.y);
    snow += 0.10 * hue(f.now * 0.1) * exp(-pow((p.x + 0.98 * f.wide / 1.57) * 2.4, 2.0));
    c = mix(c, snow, in(p.y - near));
    c = tree(c, p, f);
    float left = -0.98 * f.wide / 1.57;
    c = gift(c, p - float2(left + 0.20, -0.66), float2(0.085, 0.07), float3(0.85, 0.12, 0.17), float3(1, 0.85, 0.35));
    c = gift(c, p - float2(left + 0.40, -0.70), float2(0.07, 0.095), float3(0.10, 0.45, 0.62), float3(0.98, 0.95, 0.9));
    c = gift(c, p - float2(left - 0.20, -0.70), float2(0.095, 0.06), float3(0.45, 0.20, 0.62), float3(1, 0.72, 0.8));
    c = cake(c, p, f);
    c *= 1 - 0.22 * dot(at.p / float2(f.wide, 1), at.p / float2(f.wide, 1)) * 0.5;
    return float4(c, 1);
}

// Snow that falls ahead of everything.
fragment float4 front(Point at [[stage_in]], constant Facts &f [[buffer(1)]]) {
    float a = 0;
    for (int i = 0; i < 6; i++) {
        float size = 5.0 + 3.2 * i;
        float2 p = at.p * size;
        p.y += f.now * (1.15 + 0.22 * i);
        p.x += 0.5 * sin(f.now * 0.35 + i * 2) + i * 5.3;
        float2 cell = floor(p);
        float2 off = float2(hash(cell + i * 17), hash(cell + i * 29 + 5));
        off = 0.5 + 0.32 * (off * 2 - 1) + float2(0.12 * sin(f.now * 1.3 + off.x * 20), 0);
        float d = length(fract(p) - off);
        float r = 0.045 + 0.05 * hash(cell + 3);
        a = max(a, smoothstep(r, r * 0.25, d) * step(0.35, hash(cell + i)) * (0.9 - 0.08 * i));
    }
    return float4(0.95, 0.98, 1, a);
}

struct Ink { float4 place [[position]]; float2 at; float in; };

vertex Ink letter(uint i [[vertex_id]], const device uchar *edge [[buffer(0)]], constant Line &l [[buffer(1)]]) {
    const float2 corners[6] = { {0, 0}, {1, 0}, {0, 1}, {1, 0}, {1, 1}, {0, 1} };
    uint cell = i / 6, across = uint(l.columns) - 1;
    float2 g = (float2(cell % across, cell / across) + corners[i % 6]) / float2(l.columns - 1, l.rows - 1);
    float wide = l.high * l.columns / l.rows;
    float grow = 1 + 0.028 * exp(-5 * max(l.since, 0.0));
    float2 p = float2((g.x - 0.5) * wide, (0.5 - g.y) * l.high) * grow;
    p.y += l.y + 0.012 * sin(l.now * 1.4 + g.x * 5 + l.kind * 2);
    return { float4(p.x / l.wide, p.y, 0, 1), g, edge[i] / 255.0f };
}

fragment float4 glow(Ink k [[stage_in]], constant Line &l [[buffer(1)]]) {
    float d = k.in - 0.5;
    float w = max(fwidth(d), 0.004);
    float body = smoothstep(-w, w, d);
    float rim = smoothstep(-w, w, d + 0.10);
    float3 high = l.kind < 0.5 ? float3(1.0, 0.95, 0.66) : float3(1.0, 1.0, 1.0);
    float3 low = l.kind < 0.5 ? float3(0.98, 0.62, 0.14) : float3(1.0, 0.62, 0.76);
    float3 ink = mix(high, low, smoothstep(0.2, 0.8, k.at.y));
    float shine = fract(k.at.x * 0.8 + k.at.y * 0.12 - l.now * 0.16);
    ink += 0.55 * exp(-pow((shine - 0.5) * 16, 2.0));
    float3 edge = l.kind < 0.5 ? float3(0.62, 0.05, 0.09) : float3(0.42, 0.08, 0.36);
    float3 halo = l.kind < 0.5 ? float3(1.0, 0.45, 0.1) : float3(1.0, 0.35, 0.7);
    float around = smoothstep(-0.5, -0.08, d);
    float strength = around * around * (0.34 + 0.3 * exp(-3 * max(l.since, 0.0)));
    float3 c = mix(halo, mix(edge, ink, body), rim);
    return float4(c, max(rim, strength));
}
