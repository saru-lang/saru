import { readFileSync } from 'node:fs';

/** The rows of the table, which the page asks for after it is there. */
export const GET = () => new Response(readFileSync('data/names.json', 'utf8'));
