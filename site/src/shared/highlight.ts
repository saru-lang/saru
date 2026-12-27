import { readFileSync } from 'node:fs';
import { createHighlighterCore, type LanguageRegistration, type ThemeRegistration } from 'shiki/core';
import { createOnigurumaEngine } from 'shiki/engine/oniguruma';

// The grammar of github.com/saru-lang/vscode-saru, brought up to date.
const saru: LanguageRegistration = { ...JSON.parse(readFileSync('grammars/saru.tmLanguage.json', 'utf8')), name: 'saru' };

/** The parts of a program that have a color, which theme.css gives. A scope gets the number of its part. */
const parts: Record<string, string[]> = {
  comment: ['comment', 'string.quoted.docstring'],
  text: ['string'],
  number: ['constant.numeric', 'constant.language'],
  type: ['entity.name.type', 'support.type', 'entity.name.class', 'support.class', 'entity.other.inherited-class'],
  word: ['keyword.control', 'keyword.other', 'keyword.operator.logical', 'keyword.operator.new', 'storage', 'variable.language', 'keyword.function', 'keyword.package', 'keyword.import', 'keyword.type', 'keyword.struct', 'keyword.map', 'keyword.var'],
  none: ['meta.embedded', 'storage.type.function.arrow', 'keyword.operator.assignment'],
};
const names = Object.keys(parts);
const color = (i: number) => `#${String(i + 1).padStart(6, '0')}`;
const theme: ThemeRegistration = {
  name: 'parts',
  type: 'light',
  fg: color(names.length),
  bg: '#ffffff',
  settings: names.map((n, i) => ({ scope: parts[n], settings: { foreground: color(i) } })),
};

const highlighter = await createHighlighterCore({
  themes: [theme],
  langs: [saru, import('shiki/langs/python.mjs'), import('shiki/langs/go.mjs'), import('shiki/langs/rust.mjs'), import('shiki/langs/typescript.mjs')],
  engine: createOnigurumaEngine(import('shiki/wasm')),
});

export type Language = 'saru' | 'python' | 'go' | 'rust' | 'typescript';

/** The lines of a program, each as texts with the class of their color. */
export const highlight = (code: string, language: Language): { text: string; class?: string }[][] =>
  highlighter.codeToTokensBase(code.trimEnd(), { lang: language, theme: 'parts' }).map((line) =>
    line.map((t) => {
      const name = names[Number(t.color?.slice(1)) - 1];
      return { text: t.content, class: name && name !== 'none' ? `c-${name}` : undefined };
    }),
  );
