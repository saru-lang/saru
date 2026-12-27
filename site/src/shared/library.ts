import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';

/** A part of a program: its text, what it is, and where it is declared. */
export type Piece = string | [text: string, kind: string] | [text: string, kind: string, to: string];

export interface Item {
  id: string;
  name: string;
  of?: string;
  kind: 'function' | 'method' | 'type' | 'interface' | 'constant' | 'case' | 'field' | 'law';
  proof?: boolean;
  doc?: string;
  line: number;
  sig: Piece[];
  code?: Piece[];
  promises?: Piece[];
  body?: Piece[];
  members?: Item[];
}

export interface Module {
  name: string;
  /** The type of the language whose methods these are. They need no use line. */
  type?: string;
  doc: string;
  file: string;
  items: Item[];
}

/** What cmd/stddocs wrote: `npm run data`. */
export const modules: Module[] = JSON.parse(readFileSync('data/library.json', 'utf8'));

/** What the menu calls a module. An int is stored in several ways, which have one page. */
export const labelOf = (m: Module) => (m.type === 'int' ? 'int (u8 … u64)' : (m.type ?? m.name));

export const pathOf = (m: Module) => `/library/${m.name.replaceAll('::', '/')}/`;

export const repository = 'https://github.com/saru-lang/saru';

/** The commit that the pages are made from, so that a line number stays right. */
const commit = execFileSync('git', ['rev-parse', 'HEAD'], { encoding: 'utf8' }).trim();

export const sourceOf = (file: string, line?: number) =>
  `${repository}/blob/${commit}/${file}${line ? `#L${line}` : ''}`;
