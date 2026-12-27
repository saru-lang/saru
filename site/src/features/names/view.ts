/** The table of names: which rows a view has, in which order, and how the address says it. */

export interface Row {
  name: string;
  word: string;
  kind: Kind;
  module: string;
  id: string;
  line: number;
  sig: string;
  gives: string;
  /** What it was called before, or "". */
  was: string;
}

export const kinds = {
  function: 'Functions',
  method: 'Methods',
  type: 'Types',
  interface: 'Interfaces',
  constant: 'Constants',
  case: 'Cases',
  field: 'Fields',
  idea: 'Only in promises',
  law: 'Laws',
} as const;
export type Kind = keyof typeof kinds;

/** What programs can use. */
const usual: Kind[] = ['function', 'method', 'type', 'interface', 'constant', 'case', 'field'];

export const columns = ['name', 'kind', 'module', 'sig', 'gives', 'word', 'was'] as const;
export type Column = (typeof columns)[number];

export interface View {
  text: string;
  /** A module and all below it. */
  module: string;
  kinds: Kind[];
  /** First words. If each has "-" ahead of it, the rows are those with any other word. */
  words: string[];
  /** A part of what it gives, or all of it behind "=". */
  gives: string;
  /** Only names that were others before. */
  changed: boolean;
  sort: Column;
  down: boolean;
}

export const plain = (): View => ({ text: '', module: '', kinds: [...usual], words: [], gives: '', changed: false, sort: 'name', down: false });

const list = (s: string | null) => (s ? s.split(',').filter(Boolean) : []);
const isKind = (s: string): s is Kind => s in kinds;

/** Reads the address. What makes no sense there is left out. */
export function parse(query: string): View {
  const q = new URLSearchParams(query);
  const view = plain();
  view.text = q.get('text') ?? '';
  view.module = q.get('module') ?? '';
  view.gives = q.get('gives') ?? '';
  view.words = list(q.get('word'));
  view.changed = q.get('changed') === 'yes';
  const chosen = list(q.get('kind')).filter(isKind);
  if (chosen.length > 0) view.kinds = chosen;
  const sort = q.get('sort') ?? '';
  const column = columns.find((c) => c === sort.replace(/^-/, ''));
  if (column) [view.sort, view.down] = [column, sort.startsWith('-')];
  return view;
}

/** Writes the address, without what is as usual. */
export function query(view: View): string {
  const q = new URLSearchParams();
  if (view.text) q.set('text', view.text);
  if (view.module) q.set('module', view.module);
  if (view.kinds.join() !== usual.join()) q.set('kind', view.kinds.join());
  if (view.words.length > 0) q.set('word', view.words.join());
  if (view.gives) q.set('gives', view.gives);
  if (view.changed) q.set('changed', 'yes');
  if (view.sort !== 'name' || view.down) q.set('sort', (view.down ? '-' : '') + view.sort);
  const s = q.toString().replaceAll('%2C', ',').replaceAll('%3A', ':');
  return s && `?${s}`;
}

/** The rows of a view. `without` leaves a filter out, to count what it would find. */
export function rowsOf(all: Row[], view: View, without?: 'words' | 'kinds' | 'changed'): Row[] {
  const terms = view.text.toLowerCase().split(/\s+/).filter(Boolean);
  const module = view.module.replace(/^std::/, '');
  const wanted = new Set(view.words.filter((w) => !w.startsWith('-')));
  const unwanted = new Set(view.words.filter((w) => w.startsWith('-')).map((w) => w.slice(1)));
  const gives = view.gives.toLowerCase();
  return all.filter(
    (r) =>
      (without === 'kinds' || view.kinds.includes(r.kind)) &&
      (without === 'words' || ((wanted.size === 0 || wanted.has(r.word)) && !unwanted.has(r.word))) &&
      (without === 'changed' || !view.changed || r.was !== '') &&
      (!module || r.module === module || r.module.startsWith(`${module}::`)) &&
      (!gives || givesIt(r, gives)) &&
      terms.every((t) => `${r.name} ${r.was} ${r.sig} ${r.module}`.toLowerCase().includes(t)),
  );
}

function givesIt(r: Row, gives: string): boolean {
  if (gives === 'nothing') return isAct(r) && !r.gives;
  const has = r.gives.toLowerCase();
  return gives.startsWith('=') ? has === gives.slice(1) : has.includes(gives);
}

export function sorted(rows: Row[], view: View): Row[] {
  const by = view.sort;
  const order = new Intl.Collator('en', { numeric: true });
  const last = (r: Row) => r.name.slice(r.name.lastIndexOf('.') + 1);
  return [...rows].sort((a, b) => {
    const first = order.compare(by === 'name' ? last(a) : a[by], by === 'name' ? last(b) : b[by]);
    return (view.down ? -first : first) || order.compare(last(a), last(b)) || order.compare(a.module, b.module);
  });
}

/** Says that a name is that of something to call, whose first word says what it does. */
export const isAct = (r: Row) => r.kind === 'function' || r.kind === 'method';

export function countWords(rows: Row[]): Map<string, number> {
  const out = new Map<string, number>();
  for (const r of rows) if (isAct(r)) out.set(r.word, (out.get(r.word) ?? 0) + 1);
  return new Map([...out].sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0])));
}
