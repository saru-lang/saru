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
  /** Where it is, if that is another file than the one of its module. */
  file?: string;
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
  /** What it is for, in one line. */
  purpose: string;
  doc: string;
  file: string;
  items: Item[];
}

/** What cmd/stddocs wrote: `npm run data`. */
const written: Module[] = JSON.parse(readFileSync('data/library.json', 'utf8'));

/** The modules of the library that are a part of another one to readers: what a type of the
 * language can do is in several modules, so that a program has only what it needs. */
const parts = new Map(
  written.flatMap((m) => {
    const whole = m.type && written.find((w) => w.type === m.type && m.name.startsWith(`${w.name}::`));
    return whole ? [[m.name, whole.name] as const] : [];
  }),
);

/** Data of cmd/stddocs, in which the parts are those of the whole. */
export const joinParts = (json: string) => {
  let out = json;
  for (const [part, whole] of parts) {
    out = out.replaceAll(`"${part}"`, `"${whole}"`);
    out = out.replaceAll(`"${part.replaceAll('::', '/')}#`, `"${whole.replaceAll('::', '/')}#`);
  }
  return out;
};

/** A page for each module, with those that a page has above it ahead of it. */
export const modules: Module[] = Object.values(
  Object.groupBy(JSON.parse(joinParts(JSON.stringify(written))) as Module[], (m) => m.name),
)
  .map((same) => {
    const [whole, ...rest] = same!.sort((a, b) => a.file.length - b.file.length);
    return {
      ...whole!,
      doc: [whole!, ...rest].map((m) => m.doc).filter(Boolean).join('\n\n'),
      items: [whole!, ...rest].flatMap((m) => m.items.map((i) => ({ ...i, file: m.file }))),
    };
  })
  .sort((a, b) => compareNames(a.name, b.name));

function compareNames(a: string, b: string) {
  const [as, bs] = [a.split('::'), b.split('::')];
  const at = as.findIndex((word, i) => word !== bs[i]);
  return at < 0 ? as.length - bs.length : (as[at] ?? '').localeCompare(bs[at] ?? '');
}

/** What needs no use line. */
export const isBuiltIn = (m: Module) => m.name.startsWith('builtin::');

export const titleOf = (m: Module) => m.type ?? m.name.replace(/^builtin::/, '');

/** What the menu calls a module. An int is stored in several ways, which have one page. */
export const labelOf = (m: Module) => (m.type === 'int' ? 'int (u8 … u64)' : titleOf(m));

export const pathOf = (m: Module) => `/library/${m.name.replaceAll('::', '/')}/`;

/** What the modules are for, with the first words of their names. */
const topics: [title: string, first: string[]][] = [
  ['Built in', ['builtin']],
  ['Files and programs', ['fs', 'path', 'io', 'os', 'cli', 'errors', 'log', 'metrics', 'time', 'test']],
  ['Text', ['text', 'regex', 'template']],
  ['Formats', ['encoding', 'mime']],
  ['Compression', ['archive', 'compress']],
  ['Data', ['collections', 'sql', 'uuid']],
  ['Network', ['net']],
  ['Security', ['crypto', 'random']],
  ['Math and checksums', ['math', 'hash']],
  ['Pictures and sound', ['image', 'gpu', 'window', 'sound']],
];

const builtIn = ['bool', 'int', 'f64', 'char', 'string', 'bytes', 'list', 'map', 'set', 'operators', 'effects'];

export const groups = topics.map(([title, first]) => {
  const order = (m: Module) => {
    const [a = '', b = ''] = m.name.split('::');
    return first.indexOf(a) * 100 + (a === 'builtin' ? builtIn.indexOf(b) : 0);
  };
  const within = modules.filter((m) => first.includes(m.name.split('::')[0] ?? ''));
  return { title, modules: within.sort((a, b) => order(a) - order(b)) };
});

const missing = modules.filter((m) => !groups.some((g) => g.modules.includes(m)));
if (missing.length > 0) throw new Error(`src/shared/library.ts has no topic for ${missing.map((m) => m.name).join(', ')}`);

export const repository = 'https://github.com/saru-lang/saru';

/** The commit that the pages are made from, so that a line number stays right. */
const commit = execFileSync('git', ['rev-parse', 'HEAD'], { encoding: 'utf8' }).trim();

export const sourceOf = (file: string, line?: number) =>
  `${repository}/blob/${commit}/${file}${line ? `#L${line}` : ''}`;
