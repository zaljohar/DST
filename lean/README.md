# Disguised Set Theory in Lean 4

Lean and Mathlib v4.33.0. Build with:

    lake exe cache get
    lake build

| Paper | Lean |
|---|---|
| Axioms I-III, as first-order sentences | `DST.DST` (`Axioms.lean`), unfolded by `models_DST_iff` |
| Every set is included in a transitive set (a theorem, not an axiom) | `exists_transitive_superset` (`Internal.lean`) |
| Assignment lemma | `assignment` (`Assign.lean`) |
| Representation, descendancy, `E = E₀` | `Hier.rep_ex`, `Hier.rep_inj`, `Hier.desc_iff`, `Hier.dis_iff` (`Model.lean`) |
| DST has a model | `DST_isSatisfiable` (`Hierarchy.lean`) |
| `E` is acyclic; self-membership is not `E`-definable | `dis_acyclic`, `not_edef_self` (`Internal.lean`) |
| Disguised representation lemma for `V_i` | `IsVSeq.basic`, `IsVSeq.representation` (`Internal.lean`) |
| Infinity holds, no least inductive set | `infinity_without_omega` (`Infinity.lean`) |
| Independence of `Inf_E` | `infE_independent` (`Infinity.lean`) |
| Interpretation of simple type theory with types `0..n` | `type_theory` (`Strength.lean`) |
| `DST + Inf_E` and fourth-order arithmetic | `z4`, `arithmetic` (`Strength.lean`) |
| Addition and multiplication from `0, S` and two further types | `TStr.IsPT.exists_add_mul` (`Arith.lean`) |
| `DST + Inf_E^∞` and type theory with Infinity | `all_types`, `inf_all_types` (`Strength.lean`) |

How the two strength theorems are stated. Lean can prove that all the theories involved are
consistent, so a bare "one is consistent iff the other is" would be trivial. The statements are
therefore about every sentence `σ` of type theory and an explicit translation `tauS n σ`: `σ` is
consistent with the arithmetic theory iff its translation is consistent with DST. "Consistent"
is satisfiability in the sense of Mathlib, for theories in the language of set theory, and
existence of a (Henkin) model for the typed theories. `IsPT n` (Peano numbers with `0, S` and
types `0..n`) is defined in `Types.lean`; `IsPT 3` is fourth-order arithmetic.

The files `Types`, `Arith`, `Interp`, `Lower` contain the interpretation in DST; `Transfer`,
`Stage`, `Upper` build models of DST from models of arithmetic.

Not formalized: that the consistency proofs can be carried out in ZF (or that the equiconsistency
proofs can be carried out in a weak theory), the equivalence of type theory with Infinity and
Mac Lane set theory (cited in the paper), and the corollary that DST does not interpret ZF. The
corollary depends on the first of these and on Gödel's second incompleteness theorem.
