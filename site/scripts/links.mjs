// Checks each link of the built site that leads to another place in it, and each one
// to a file of this repository. It leaves other sites alone.
//
//	npm run build && npm run links
import { existsSync, globSync, readFileSync, statSync } from 'node:fs';

const repository = /^https:\/\/github\.com\/saru-lang\/saru\/(?:blob|tree)\/[^/]+\/([^#?]+)(?:#L(\d+))?/;
const pages = new Map();
for (const file of globSync('dist/**/*.html')) {
  const html = readFileSync(file, 'utf8');
  pages.set(file.replace(/^dist/, '').replace(/index\.html$/, ''), {
    ids: new Set([...html.matchAll(/\sid="([^"]*)"/g)].map((m) => m[1])),
    links: new Set([...html.matchAll(/<(?:a|link|script|img)\s[^>]*?(?:href|src)="([^"]*)"/g)].map((m) => m[1].replaceAll('&amp;', '&').replaceAll('&#38;', '&'))),
  });
}
const lengths = new Map();
const lines = (file) => {
  if (!lengths.has(file)) lengths.set(file, readFileSync(file, 'utf8').split('\n').length);
  return lengths.get(file);
};

const wrong = [];
let count = 0;
for (const [page, { links }] of pages) {
  for (const link of links) {
    count++;
    const [, path, line] = link.match(repository) ?? [];
    if (path) {
      const file = `../${decodeURIComponent(path)}`;
      if (!existsSync(file) || (line && Number(line) > lines(file))) wrong.push(`${page}: ${link}`);
      continue;
    }
    const url = new URL(link, `http://site${page}`);
    if (url.host !== 'site') continue;
    const at = decodeURIComponent(url.pathname);
    const known = pages.get(at);
    const there = known || (existsSync(`dist${at}`) && statSync(`dist${at}`).isFile());
    const id = decodeURIComponent(url.hash.slice(1));
    if (!there || (id && known && !known.ids.has(id))) wrong.push(`${page}: ${link}`);
  }
}
// The table of names makes its links in the browser.
for (const { module, id } of JSON.parse(readFileSync('dist/names.json', 'utf8'))) {
  count++;
  const page = `/library/${module.replaceAll('::', '/')}/`;
  if (!pages.get(page)?.ids.has(id)) wrong.push(`/names/: ${page}#${id}`);
}
if (wrong.length > 0) {
  console.error(`${wrong.length} links lead nowhere:\n${wrong.join('\n')}`);
  process.exit(1);
}
console.log(`${count} links on ${pages.size} pages lead somewhere`);
