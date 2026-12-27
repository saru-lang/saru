import acts from './acts.json';
import { type Column, columns, countWords, kinds, type Kind, parse, plain, query, type Row, rowsOf, sorted, type View } from './view';

/** How many rows are made at once. The others follow when somebody comes near them. */
const portion = 150;

/** How much of a declaration a row has. Its page has all of it. */
const long = 160;

class NamesTable extends HTMLElement {
  private all: Row[] = [];
  private rows: Row[] = [];
  private shown = 0;
  private view: View = parse(location.search);

  connectedCallback() {
    void this.start();
  }

  private one<T extends Element>(selector: string): T {
    const e = this.querySelector<T>(selector);
    if (!e) throw new Error(`the page has no ${selector}`);
    return e;
  }

  private async start() {
    try {
      const answer = await fetch('/names.json');
      if (!answer.ok) throw new Error(answer.statusText);
      this.all = await answer.json();
    } catch {
      this.one('[data-status]').textContent = 'The names could not be loaded. Reload the page to try again.';
      return;
    }
    const results = new Map<string, number>();
    for (const r of this.all) if (r.gives) results.set(r.gives, (results.get(r.gives) ?? 0) + 1);
    const often = [...results].sort((a, b) => b[1] - a[1]).slice(0, 40);
    this.one('#results').append(...often.map(([value]) => Object.assign(document.createElement('option'), { value })));

    const form = this.one<HTMLFormElement>('form');
    form.addEventListener('submit', (e) => e.preventDefault());
    form.addEventListener('input', () => this.change({ ...this.view, ...this.filled(form) }));
    this.addEventListener('click', (e) => this.clicked(e.target as Element));
    this.one<HTMLSelectElement>('[data-sort]').addEventListener('change', (e) => {
      const sort = columns.find((c) => c === (e.target as HTMLSelectElement).value);
      if (sort) this.change({ ...this.view, sort, down: false });
    });
    addEventListener('popstate', () => {
      this.view = parse(location.search);
      this.fill();
      this.draw();
    });
    new IntersectionObserver((seen) => seen.some((s) => s.isIntersecting) && this.more(portion), { rootMargin: '600px' }).observe(
      this.one('[data-more]'),
    );
    // Where the acts stand above the table and not beside it, the table comes first.
    if (matchMedia('(max-width: 60rem)').matches) this.one<HTMLDetailsElement>('.groups').open = false;
    this.fill();
    this.draw();
  }

  private filled(form: HTMLFormElement): Partial<View> {
    const f = new FormData(form);
    const text = (name: string) => String(f.get(name) ?? '').trim();
    return {
      text: String(f.get('text') ?? ''),
      module: text('module'),
      gives: text('gives'),
      words: text('word').split(/[\s,]+/).filter(Boolean),
      kinds: f.getAll('kind') as Kind[],
      changed: f.has('changed'),
    };
  }

  /** Puts the view into the form. */
  private fill() {
    const v = this.view;
    for (const [name, value] of Object.entries({ text: v.text, module: v.module, gives: v.gives, word: v.words.join(',') }))
      this.one<HTMLInputElement>(`input[name=${name}]`).value = value;
    for (const box of this.querySelectorAll<HTMLInputElement>('input[name=kind]')) box.checked = v.kinds.includes(box.value as Kind);
    this.one<HTMLInputElement>('input[name=changed]').checked = v.changed;
  }

  private clicked(at: Element) {
    const chip = at.closest<HTMLElement>('.chip')?.dataset.word;
    const column = at.closest<HTMLElement>('th')?.dataset.column as Column | undefined;
    const v = this.view;
    if (chip) {
      const words = v.words.includes(chip) ? v.words.filter((w) => w !== chip) : [...v.words.filter((w) => !w.startsWith('-')), chip];
      this.change({ ...v, words }, true);
    } else if (column) {
      this.change({ ...v, sort: column, down: v.sort === column && !v.down }, true);
    } else if (at.closest('[data-reset]')) {
      this.change(plain(), true);
      this.one<HTMLInputElement>('input[name=text]').focus();
    } else if (at.closest('[data-more]')) {
      this.more(this.rows.length);
    }
  }

  /** Shows another view. A step that was chosen can be taken back in the browser. */
  private change(view: View, step = false) {
    this.view = view;
    history[step ? 'pushState' : 'replaceState'](null, '', location.pathname + query(view));
    if (step) this.fill();
    this.draw();
  }

  private draw() {
    const v = this.view;
    this.rows = sorted(rowsOf(this.all, v), v);
    this.shown = 0;
    this.one('tbody').replaceChildren();
    this.more(portion);

    const modules = new Set(this.rows.map((r) => r.module)).size;
    const count = (n: number, one: string) => `${n.toLocaleString('en')} ${one}${n === 1 ? '' : 's'}`;
    this.one('[data-status]').textContent = this.rows.length ? `${count(this.rows.length, 'name')} in ${count(modules, 'module')}` : 'No name fits. Leave out a filter.';
    this.one<HTMLElement>('[data-reset]').hidden = query(v) === '';
    this.one<HTMLSelectElement>('[data-sort]').value = v.sort;
    for (const th of this.querySelectorAll<HTMLElement>('th')) {
      if (th.dataset.column === v.sort) th.setAttribute('aria-sort', v.down ? 'descending' : 'ascending');
      else th.removeAttribute('aria-sort');
    }
    const ofKind = Object.groupBy(rowsOf(this.all, v, 'kinds'), (r) => r.kind);
    for (const kind of Object.keys(kinds) as Kind[]) this.one(`[data-count=${kind}]`).textContent = String(ofKind[kind]?.length ?? 0);
    this.one('[data-changed]').textContent = String(rowsOf(this.all, v, 'changed').filter((r) => r.was).length);
    this.group(countWords(rowsOf(this.all, v, 'words')));
  }

  private group(words: Map<string, number>) {
    const focused = document.activeElement?.closest<HTMLElement>('.chip');
    const [word, place] = [focused?.dataset.word, focused?.closest('[data-acts], [data-words]')];
    const chip = (w: string) => {
      const b = make('button', 'chip', w);
      b.type = 'button';
      b.dataset.word = w;
      b.setAttribute('aria-pressed', String(this.view.words.includes(w)));
      b.append(' ', make('span', '', String(words.get(w) ?? 0)));
      return b;
    };
    const there = (w: string) => words.has(w) || this.view.words.includes(w);
    const lines = acts.flatMap(({ act, words: of }) => {
      const used = of.filter(there).sort((a, b) => (words.get(b) ?? 0) - (words.get(a) ?? 0));
      if (used.length < 2) return [];
      const [line, dd] = [make('div'), make('dd')];
      dd.append(...used.map(chip));
      line.append(make('dt', '', act), dd);
      return [line];
    });
    this.one('[data-acts]').replaceChildren(...lines);
    this.one('[data-words]').replaceChildren(...[...words.keys()].map(chip));
    this.one('[data-all-words]').textContent = `All ${words.size} first words`;
    if (word) place?.querySelector<HTMLElement>(`[data-word="${word}"]`)?.focus();
  }

  private more(count: number) {
    const next = this.rows.slice(this.shown, this.shown + count);
    this.one('tbody').append(...next.map((r) => this.line(r)));
    this.shown += next.length;
    const more = this.one<HTMLElement>('[data-more]');
    more.hidden = this.shown >= this.rows.length;
    more.textContent = `Show the other ${(this.rows.length - this.shown).toLocaleString('en')} names`;
  }

  private line(r: Row): HTMLElement {
    const tr = make('tr');
    tr.setAttribute('role', 'row');
    const cell = (name: Column, ...content: (string | Node)[]) => {
      const td = make('td', name);
      td.setAttribute('role', 'cell');
      td.append(...content);
      tr.append(td);
    };
    const page = `/library/${r.module.replaceAll('::', '/')}/`;
    const dot = r.name.lastIndexOf('.') + 1;
    const name = make('a');
    name.href = `${page}#${r.id}`;
    if (dot > 0) name.append(make('span', 'of', r.name.slice(0, dot)));
    name.append(r.name.slice(dot));
    const source = make('a', '', r.module);
    source.href = page;
    cell('name', name);
    cell('kind', r.kind === 'idea' ? 'in promises' : r.kind);
    cell('module', source);
    const sig = r.sig.length > long ? `${r.sig.slice(0, long).trimEnd()} …` : r.sig;
    cell('sig', ...sig.split(/(->)/).map((s) => (s === '->' ? make('span', 'arrow', s) : s)));
    cell('gives', r.gives);
    cell('word', r.word);
    cell('was', r.was);
    return tr;
  }
}

function make<K extends keyof HTMLElementTagNameMap>(tag: K, name = '', text = ''): HTMLElementTagNameMap[K] {
  const e = document.createElement(tag);
  if (name) e.className = name;
  if (text) e.textContent = text;
  return e;
}

customElements.define('names-table', NamesTable);
