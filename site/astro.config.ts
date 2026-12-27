import starlight from '@astrojs/starlight';
import { defineConfig } from 'astro/config';
import { headers } from './src/shared/headers';
import { groups, labelOf, pathOf } from './src/shared/library';

export default defineConfig({
  integrations: [
    starlight({
      title: 'Saru',
      description: 'How the language Saru looks, and why.',
      favicon: '/favicon.svg',
      social: [{ icon: 'github', label: 'GitHub', href: 'https://github.com/saru-lang/saru' }],
      customCss: [
        '@fontsource-variable/source-sans-3/wght.css',
        '@fontsource-variable/source-serif-4/wght.css',
        '@fontsource-variable/source-code-pro/wght.css',
        './src/shared/theme.css',
      ],
      components: { SocialIcons: './src/shared/Links.astro' },
      // Every program is colored by src/shared/Code.astro or by the parser of Saru.
      expressiveCode: false,
      pagination: false,
      sidebar: [
        { label: 'Tour', items: [{ label: 'Failures', link: '/tour/failures/' }] },
        { label: 'Names', link: '/names/' },
        {
          label: 'Library',
          items: [
            { label: 'All modules', link: '/library/' },
            ...groups.map((g) => ({
              label: g.title,
              collapsed: true,
              items: g.modules.map((m) => ({ label: labelOf(m), link: pathOf(m) })),
            })),
          ],
        },
      ],
    }),
    headers(),
  ],
  // Without this, a line break between two words is lost ahead of a link.
  compressHTML: true,
  // The policy in headers.ts lets no style or font stand within a page.
  build: { inlineStylesheets: 'never' },
  vite: { build: { assetsInlineLimit: 0 } },
});
