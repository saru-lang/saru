import assert from 'node:assert/strict';
import { test } from 'node:test';
import { countWords, parse, plain, query, type Row, rowsOf, sorted } from './view.ts';

const row = (name: string, more: Partial<Row> = {}): Row => ({
  name,
  word: name.match(/([a-z0-9]+)[A-Z]?\w*$/)?.[1] ?? name,
  kind: 'function',
  module: 'time',
  id: name,
  line: 1,
  sig: `fn ${name}()`,
  gives: 'int',
  was: '',
  ...more,
});
const all = [
  row('formatDate', { gives: 'string', was: 'shown' }),
  row('Map.remove', { kind: 'method', module: 'map', gives: 'bool' }),
  row('isLeap', { gives: 'bool' }),
  row('sleep', { gives: '' }),
  row('parse', { module: 'net::url' }),
  row('dateIsPlain', { kind: 'law', gives: '' }),
];
const names = (rows: Row[]) => rows.map((r) => r.name);

test('an address gives back the view that it was made from', () => {
  const view = { ...plain(), text: 'a b', module: 'net::url', kinds: ['law' as const], words: ['-is', '-has'], gives: 'Option[int]', changed: true, sort: 'gives' as const, down: true };
  assert.deepEqual(parse(query(view)), view);
  assert.equal(query(plain()), '');
});

test('what an address says without sense is left out', () => {
  assert.deepEqual(parse('?kind=nonsense&sort=-nonsense'), plain());
});

test('the usual view has what programs can use', () => {
  assert.deepEqual(names(rowsOf(all, plain())), ['formatDate', 'Map.remove', 'isLeap', 'sleep', 'parse']);
});

test('each filter narrows the rows', () => {
  for (const [q, want] of [
    ['?text=date+time', ['formatDate']],
    ['?module=std::net', ['parse']],
    ['?word=format,remove', ['formatDate', 'Map.remove']],
    ['?gives=bool&word=-is', ['Map.remove']],
    ['?gives==bool', ['Map.remove', 'isLeap']],
    ['?gives==boo', []],
    ['?gives=nothing', ['sleep']],
    ['?kind=law', ['dateIsPlain']],
    ['?changed=yes', ['formatDate']],
    ['?text=shown', ['formatDate']],
  ] as const) assert.deepEqual(names(rowsOf(all, parse(q))), want, q);
});

test('names are sorted by what follows the type', () => {
  assert.deepEqual(names(sorted(rowsOf(all, plain()), parse('?sort=-name'))), ['sleep', 'Map.remove', 'parse', 'isLeap', 'formatDate']);
});

test('laws have no word for an act', () => {
  assert.equal(countWords(all).has('date'), false);
  assert.equal(countWords(all).get('format'), 1);
});
