# png-squeeze

A lossless PNG squeezer for the make.fun `png-squeeze-01` bounty: it rewrites
1280×720 RGBA screenshots as the smallest valid PNG it can, every pixel
(including fully transparent pixels' colours) decoding back exactly.

Run it as `node main.ts` (Node 22). It reads every instance under `/input`
(or `$MAKEFUN_INPUT_DIR`) and writes `/output/<id>/image.png` (or
`$MAKEFUN_OUTPUT_DIR`), creating the output directories itself. Pure Node
built-ins, nothing installed, deterministic: the same input always produces
the same bytes.

How it squeezes, per instance:

- **Colour-type reduction.** Palette (type 3, transparent entries first so
  `tRNS` stays short) when the image holds at most 256 distinct RGBA
  colours, grey (type 0) or grey+alpha (type 4) when every pixel is grey,
  RGB (type 2) when fully opaque, RGBA (type 6) otherwise; a single fully
  transparent colour no opaque pixel uses is keyed by `tRNS` instead of an
  alpha channel. Palette entries are tried both by frequency and by
  luminance.
- **Per-row filter search.** Every row gets its own PNG filter (None, Sub,
  Up, Average, Paeth): fixed filters, the minimum-sum heuristic, a
  fewest-distinct-pairs rule, and brute force (each filter of each row
  compressed on its own with the bytes before it as dictionary). Each plan
  is weighed by zlib at level 6.
- **DEFLATE.** The best few plans are re-compressed at level 9, memLevel 9,
  under several strategies, and the smallest file wins. The top plan also
  gets `deflate.ts`, a from-scratch optimal-parsing DEFLATE (hash-chain LZ77
  with per-length best-distance breakpoints, dynamic programming over exact
  Huffman costs, length-limited Huffman codes); the zlib stream is kept
  whenever it is smaller.

Practice set (make.fun's kit): about 719,000 points, beating the house
baseline (fixed-Paeth RGBA, about 420,000) on every instance, in about
40 seconds for all 8.
