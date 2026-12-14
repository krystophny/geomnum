# Agent guidance

- The [engineering principles](https://github.com/lazy-fortran/.github/blob/main/PRINCIPLES.md)
  apply. geomnum depends on Mathlib only.
- Work follows [`PLAN.md`](PLAN.md). geomnum holds general theory, paper
  results live in their own repositories.
- No `sorry`, `admit`, project axioms or `native_decide`. Before a pull
  request run `lake build`, `python3 scripts/check_sources.py` and
  `lake env lean --run scripts/CheckAxioms.lean`.
- `Geomnum.lean` imports every module under `Geomnum/`.
