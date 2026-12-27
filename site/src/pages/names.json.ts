import { readFileSync } from 'node:fs';
import { joinParts } from '../shared/library';

/** The rows of the table, which the page asks for after it is there. */
export const GET = () => new Response(joinParts(readFileSync('data/names.json', 'utf8')));
