import DST.Axioms
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Consequences of Axioms I and II

Acyclicity of `E`, the undefinability of self-membership, and the sequence `V₀, V₁, …` with
the disguised representation lemma; also that there is a universal set, so that every set is
included in a transitive set. These hold in every model of DST.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false

namespace DST
section
variable {X : Type*} {m : X → X → Prop}

theorem desc_of_mem {y x : X} (h : m y x) : Desc m y x := fun _ _ hx => hx _ h

theorem desc_trans {x y z : X} (h : Desc m x y) (h' : Desc m y z) : Desc m x z :=
  fun t ht hz => h t ht fun _ hw => ht _ _ hw (h' t ht hz)

theorem desc_of_reach {x y : X} (h : Relation.TransGen (Dis m) x y) : Desc m x y := by
  induction h with
  | single h => exact desc_of_mem h.1
  | tail _ h ih => exact desc_trans ih (desc_of_mem h.1)

/-- `E` has no finite cycles. -/
theorem dis_acyclic (x : X) : ¬ Relation.TransGen (Dis m) x x := by
  intro h
  obtain ⟨y, h1, h2⟩ := Relation.TransGen.tail'_iff.1 h
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h3 | h3
  · subst h3; exact h2.2 (desc_of_mem h2.1)
  · exact h2.2 (desc_of_reach h3)

/-- `S` is defined by a formula in `=` and `E` with parameters. -/
def EDef (m : X → X → Prop) (S : Set X) : Prop :=
  ∃ (k : ℕ) (φ : Lset.Formula (Fin k ⊕ Unit)) (p : Fin k → X),
    ∀ y, y ∈ S ↔ Sat (Dis m) φ (Sum.elim p fun _ => y)

/-- Disguised comprehension, semantically. -/
def Comp (m : X → X → Prop) : Prop := ∀ S, EDef m S → ∃ x, ∀ y, m y x ↔ y ∈ S

theorem comp_of_models (h : letI := strOf m; X ⊨ DST) : Comp m := by
  rintro S ⟨k, φ, p, hS⟩
  obtain ⟨x, hx⟩ := ((models_DST_iff m).1 h).2.1 k φ p
  exact ⟨x, fun y => (hx y).trans (hS y).symm⟩

theorem EDef.compl {S : Set X} (h : EDef m S) : EDef m Sᶜ := by
  obtain ⟨k, φ, p, hS⟩ := h
  refine ⟨k, ∼φ, p, fun y => ?_⟩
  letI := strOf (Dis m)
  exact (not_congr (hS y)).trans Formula.realize_not.symm

theorem EDef.insert {S : Set X} (h : EDef m S) (a : X) : EDef m {y | y ∈ S ∨ y = a} := by
  obtain ⟨k, φ, p, hS⟩ := h
  letI := strOf (Dis m)
  refine ⟨k + 1, (φ.relabel (Sum.map Fin.castSucc id)) ⊔
    Term.equal (Term.var (.inr ())) (Term.var (.inl (Fin.last k))), Fin.snoc p a, fun y => ?_⟩
  refine Iff.trans ?_ Formula.realize_sup.symm
  refine or_congr ?_ ?_
  · rw [hS, Formula.realize_relabel]
    refine iff_of_eq (congrArg (fun v => φ.Realize v) ?_)
    funext s; cases s <;> simp
  · simp

theorem edef_univ : EDef m Set.univ :=
  ⟨0, ⊤, Fin.elim0, fun y => by letI := strOf (Dis m); simp [Sat]⟩

/-- Every set is included in a transitive set, namely in the universal set. This is a theorem and
need not be assumed as an axiom. -/
theorem exists_transitive_superset (hC : Comp m) (x : X) :
    ∃ t, Tran m t ∧ ∀ z, m z x → m z t := by
  obtain ⟨v, hv⟩ := hC _ edef_univ
  exact ⟨v, fun u _ _ _ => (hv u).2 trivial, fun z _ => (hv z).2 trivial⟩

theorem edef_dis (a : X) : EDef m {y | Dis m y a} := by
  refine ⟨1, memF (.inr ()) (.inl 0), fun _ => a, fun y => ?_⟩
  exact (realize_memF (Dis m) (.inr ()) (.inl 0) (Sum.elim (fun _ : Fin 1 => a) fun _ => y)).symm

/-- Self-membership is not definable from `=` and `E`: Russell's argument. -/
theorem not_edef_self (hC : Comp m) : ¬ EDef m {y | m y y} := by
  intro h
  obtain ⟨r, hr⟩ := hC _ h.compl
  have : m r r ↔ ¬ m r r := hr r
  tauto

/-- `V 0` is universal and `V (i+1)` is the set of `E`-members of `V i`. -/
structure IsVSeq (m : X → X → Prop) (V : ℕ → X) : Prop where
  zero : ∀ y, m y (V 0)
  succ : ∀ i y, m y (V (i + 1)) ↔ Dis m y (V i)

theorem exists_vseq (hC : Comp m) : ∃ V, IsVSeq m V := by
  obtain ⟨v, hv⟩ := hC _ edef_univ
  choose s hs using fun a => hC _ (edef_dis (m := m) a)
  exact ⟨fun n => Nat.rec v (fun _ a => s a) n, fun y => (hv y).2 trivial, fun i y => hs _ y⟩

namespace IsVSeq
variable {V : ℕ → X} (hV : IsVSeq m V)
include hV

theorem basic : ∀ i, Tran m (V i) ∧ m (V i) (V i) ∧
    (∀ y, m y (V (i + 1)) ↔ ¬ Desc m (V i) y) ∧ (∀ y, m y (V (i + 1)) → m y (V i)) := by
  have next : ∀ i, Tran m (V i) → m (V i) (V i) → (∀ y, ¬ Desc m (V i) y → m y (V i)) →
      Tran m (V (i + 1)) ∧ m (V (i + 1)) (V (i + 1)) ∧
      (∀ y, m y (V (i + 1)) ↔ ¬ Desc m (V i) y) := by
    intro i ht hs hsub
    have hiff : ∀ y, m y (V (i + 1)) ↔ ¬ Desc m (V i) y := fun y =>
      (hV.succ i y).trans ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩
    have ht' : Tran m (V (i + 1)) := fun u v huv hv =>
      (hiff u).2 fun h => (hiff v).1 hv (desc_trans h (desc_of_mem huv))
    refine ⟨ht', (hiff _).2 fun h => ?_, hiff⟩
    exact (hiff _).1 (h _ ht' fun _ hz => hz) (desc_of_mem hs)
  have all : ∀ i, Tran m (V i) ∧ m (V i) (V i) ∧ ∀ y, ¬ Desc m (V i) y → m y (V i) := by
    intro i
    induction i with
    | zero => exact ⟨fun u _ _ _ => hV.zero u, hV.zero _, fun y _ => hV.zero y⟩
    | succ i ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨h4, h5, h6⟩ := next i h1 h2 h3
      refine ⟨h4, h5, fun y hy => ?_⟩
      rw [h6]
      exact fun h => hy (desc_trans (desc_of_mem (h3 _ ((h6 _).1 h5))) h)
  intro i
  obtain ⟨h1, h2, h3⟩ := all i
  exact ⟨h1, h2, (next i h1 h2 h3).2.2, fun y hy => ((hV.succ i y).1 hy).1⟩

/-- **Disguised representation.** Every `E`-definable subset of `V (i+1)` is the exact
collection of `E`-members of some element of `V i`. -/
theorem representation (hC : Comp m) (i : ℕ) (S : Set X) (hS : EDef m S)
    (hSV : ∀ y ∈ S, m y (V (i + 1))) :
    ∃ s, m s (V i) ∧ ∀ y, Dis m y s ↔ y ∈ S := by
  obtain ⟨s, hs⟩ := hC _ (hS.insert (V i))
  have hsV : m s (V i) := by
    cases i with
    | zero => exact hV.zero s
    | succ j =>
      obtain ⟨h1, h2, -, -⟩ := hV.basic (j + 1)
      obtain ⟨-, hj, h3, -⟩ := hV.basic j
      rw [h3]
      intro h
      have : m (V j) (V (j + 1)) := h _ h1 fun z hz => by
        rcases (hs z).1 hz with hz | rfl
        · exact (hV.basic (j + 1)).2.2.2 z (hSV z hz)
        · exact h2
      exact (h3 _).1 this (desc_of_mem hj)
  refine ⟨s, hsV, fun y => ⟨?_, fun hy => ⟨(hs y).2 (.inl hy), fun h => ?_⟩⟩⟩
  · rintro ⟨h1, h2⟩
    rcases (hs y).1 h1 with h | rfl
    · exact h
    · exact absurd (desc_of_mem hsV) h2
  · have h1 : Desc m (V i) s := desc_of_mem ((hs _).2 (.inr rfl))
    exact ((hV.basic i).2.2.1 y).1 (hSV y hy) (desc_trans h1 h)

/-- An `E`-member of an element of `V i` is in `V (i+1)`. -/
theorem dis_mem {i : ℕ} {x y : X} (h : Dis m x y) (hy : m y (V i)) : m x (V (i + 1)) :=
  ((hV.basic i).2.2.1 x).2 fun h' => h.2 (desc_trans (desc_of_mem hy) h')

end IsVSeq
end
end DST
