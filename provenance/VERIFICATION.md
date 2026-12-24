# Exact local verification

- Lean 4.36.0-rc2, Mathlib commit `69552756cd8a2d2d48763cf7279fd814d6a1224d`.
- Complete final module build: 7,373 jobs; 397 Lean sources compiled. Eight theorem types and 71 public mathematical definitions and type surfaces matched independently.
- Solution-only transitive local audit across 395 modules: 13,721 declarations and 8,502 theorem axiom closures, no placeholders or nonstandard axioms.
- Exact independently compiled Challenge export SHA-256: `239a9c6cc2bf8f5cfe9a8c63ca3bd47c92a6dd80a4dc48ea90bf08aff6879db2`.
- Exact full Solution export SHA-256: `b042f31c24b7f942580904cbfb26166c6797a3c674aa2e905d0d88516459f81d`.
- Refactored `TheoremP/D9Causal.lean` SHA-256: `227fb9301a99f8cb2076bbf8e171339638544d73da5e4aa66fa39819b0ec8fe2`; internal theorem statement preserved exactly. Earlier narrow export verification and full rebuilt verification are distinct results.
- Default Lean kernel, NanoDa, and con-ron verified replay independently accepted the full export (all exit zero; con-ron 39,570 declarations).

The supported comparator export mode completed its statement/axiom phase and reached isolated kernel launch. The local isolated subprocess launcher could not create its required network namespace; no isolation bypass or relaxed checker configuration was used. The separate stock kernel executable checks above were run on the same exact export. These are local preparation results, not the official Palomar verification or human referee decision. A fresh official Palomar verification is required.
