import { readFileSync } from 'node:fs';
import type { Language } from '../../shared/highlight';
import { repository } from '../../shared/library';

const at = (file: string) => readFileSync(`programs/failures/${file}`, 'utf8');

/** What the page on failures shows. site/programs/programs_test.go holds each file to what saru says. */
export const program = { spec: at('program/spec.sa'), code: at('program/bank.sa'), main: at('program/main.sa'), output: at('program/output.txt') };
export const unchecked = { code: at('unchecked/bank.sa'), check: at('unchecked/check.txt') };
export const forgotten = { spec: at('forgotten/spec.sa'), check: at('forgotten/check.txt') };
export const vague = { code: at('vague/bank.sa'), output: at('vague/output.txt') };

export const others: { name: string; language: Language; code: string }[] = [
  { name: 'Python', language: 'python', code: at('_others/withdraw.py') },
  { name: 'Go', language: 'go', code: at('_others/withdraw.go') },
  { name: 'Rust', language: 'rust', code: at('_others/withdraw.rs') },
  { name: 'TypeScript', language: 'typescript', code: at('_others/withdraw.ts') },
];

/** The part of a program from the line with one text to the line with another one. */
export function part(code: string, first: string, last: string): string {
  const lines = code.split('\n');
  const from = lines.findIndex((l) => l.includes(first));
  const to = lines.findIndex((l, i) => i >= from && l.includes(last));
  if (from < 0 || to < 0) throw new Error(`the program has no part from ${first} to ${last}`);
  return lines.slice(from, to + 1).join('\n');
}

/** Where the message of a refused program points to. */
export function place(check: string): { file: string; line: number; column: number } {
  const [, file, line, column] = check.match(/^(\S+?):(\d+):(\d+): /) ?? [];
  if (!file) throw new Error('the message names no place');
  return { file, line: Number(line), column: Number(column) };
}

const adr = (name: string) => `${repository}/blob/main/docs/adr/${name}`;
export const links = {
  sums: adr('0005-sums-of-times-stop-at-the-ends.md'),
  string: adr('0007-a-string-is-a-record-of-the-library.md'),
  tries: `${repository}/issues/106`,
  waits: `${repository}/issues/95`,
};
