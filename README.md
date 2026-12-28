# Lean 4 Audit and Extensions for Generalized and Extended Riemann Hypotheses

Replication artifact accompanying the comparative empirical audit of two large-scale Lean 4 formalizations targeting the Riemann Hypothesis (RH), Generalized Riemann Hypothesis (GRH), and Extended Riemann Hypothesis (ERH):

- `leanprover-community/riemann-hypothesis` @ `cd181234705059a5719c24808d66945e79a23cab` (Lean `v4.38.0-rc2`, 818 source files, 479,102 LOC, 8/8 headline theorems verified over standard axioms)
- `openai/math` (`ExtendedRiemannHypothesis` closure) @ `25d68c071b4859f800ddbe07a3d51f37830104d2` (Lean `v4.34.1`, 1,082 build-closure files = 1,080 static + 2 `public meta import`, 6/6 headline theorems verified over standard axioms, 48/48 `InfoTree` traces / 4,547 tactics / 0 errors)

## Contents

- `lean/TighterBounds.lean`: Four tightened quantitative bounds reducing the real-variable prime-remainder constant from `128 * φ(q₀) + 32` to `64 * φ(q₀) + 3 + η` (for all `η > 0`) and reducing the Theorem C error multiplier from `3` to `2`.
- `lean/ImprimitiveAndReflection.lean`: Standalone six-theorem pure-Mathlib4 bridge lifting primitive-character right-half-plane nonvanishing to full critical-strip GRH for all (including imprimitive) Dirichlet characters and to Mathlib's `RiemannHypothesis`.
- `scripts/extract_proof_states.lean`: Lean 4 `InfoTree` metaprogramming extractor recovering elaborated tactic goal states.
- `data/Traceability_Matrix.csv`: RFC-4180 traceability matrix linking every theorem, metric, and benchmark row to its source file and kernel axiom log.
- `data/metrics.csv`: Complete static complexity, DAG topology, and tactic automation density table across both repositories.
- `logs/`: Verbatim `#print axioms` and build metrics outputs (`branch_a_axioms.log`, `branch_b_axioms_verified.log`, `branch_b_build_metrics.json`, `original_extensions_axioms.log`, `pure_mathlib_verify.log`).

## Author

Muhammed Miraç Özer — İstanbul Aydın Üniversitesi / Gebze Teknik Üniversitesi, İstanbul, Türkiye.

## License

Apache License 2.0. Upstream repositories remain under their respective licenses.
