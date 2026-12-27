import type { AstroIntegration } from 'astro';
import { createHash } from 'node:crypto';
import { globSync, readFileSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

/**
 * Writes _headers, which Cloudflare reads, with a policy that runs only scripts of
 * this site. Starlight has some within its pages, which are named by their digests.
 */
export const headers = (): AstroIntegration => ({
  name: 'headers',
  hooks: {
    'astro:build:done': ({ dir }) => {
      const at = fileURLToPath(dir);
      const digests = new Set<string>();
      for (const page of globSync(`${at}**/*.html`)) {
        for (const [, attributes, script] of readFileSync(page, 'utf8').matchAll(/<script([^>]*)>([\s\S]*?)<\/script>/g)) {
          if (script && !/\bsrc=/.test(attributes)) digests.add(`'sha256-${createHash('sha256').update(script).digest('base64')}'`);
        }
      }
      const policy = [
        "default-src 'none'",
        // Pagefind, which searches, is WebAssembly.
        `script-src 'self' 'wasm-unsafe-eval' ${[...digests].sort().join(' ')}`,
        "style-src 'self'",
        "style-src-attr 'unsafe-inline'",
        "img-src 'self' data:",
        "font-src 'self'",
        "connect-src 'self'",
        "form-action 'self'",
        "base-uri 'none'",
        "frame-ancestors 'none'",
      ].join('; ');
      if (policy.length > 1900) throw new Error('Cloudflare takes lines of up to 2,000 characters in _headers');
      writeFileSync(
        `${at}_headers`,
        `/*
  Content-Security-Policy: ${policy}
  X-Content-Type-Options: nosniff
  Referrer-Policy: strict-origin-when-cross-origin

/_astro/*
  Cache-Control: public, max-age=31536000, immutable
`,
      );
    },
  },
});
