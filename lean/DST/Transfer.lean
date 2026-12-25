import DST.Hierarchy

/-!
# Transfer from general approximations

`PreH M r` says that `M` is a hierarchy with at least `r` levels and more than `r` labels, for
internal sets. An ultraproduct of such structures with `r → ∞` gives a countable `Hier`.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace DST

/-- An approximation to a hierarchy. -/
structure PreH (M : Type) [Lh.Structure M] (r : ℕ) : Prop where
  refl : ∀ x : M, Le x x
  trans : ∀ x y z : M, Le x y → Le y z → Le x z
  total : ∀ x y : M, Le x y ∨ Le y x
  e_lt : ∀ y x : M, E0 y x → Lt y x
  max : ∀ S : Set M, PS S → S.Nonempty → ∃ m ∈ S, ∀ z ∈ S, Le z m
  min : ∀ S : Set M, PS S → S.Nonempty → ∃ m ∈ S, ∀ z ∈ S, Le m z
  fib : ∀ S : Set M, PS S → ∀ i, (∀ y ∈ S, Lt y i) → ∀ l : List M, l.length < r →
    ∃ x, (∀ a ∈ l, x ≠ a) ∧ Sim x i ∧ ¬ Zr x ∧ ∀ y, E0 y x ↔ y ∈ S
  zer : ∀ S : Set M, PS S → ∀ i, (∀ y ∈ S, Lt y i) →
    ∃ x, (Sim x i ∧ Zr x ∧ ∀ y, E0 y x ↔ y ∈ S) ∧
      ∀ x', (Sim x' i ∧ Zr x' ∧ ∀ y, E0 y x' ↔ y ∈ S) → x' = x
  deep : ∃ x : M, HasD r x

theorem HasD.mono {M : Type} [Lh.Structure M] : ∀ {n k : ℕ} {x : M}, n ≤ k → HasD k x → HasD n x
  | 0, _, _, _, _ => trivial
  | n + 1, k + 1, _, h, ⟨y, hy, hd⟩ => ⟨y, hy, hd.mono (by omega)⟩

theorem exists_transfer (Y : ℕ → Type) [∀ n, Lh.Structure (Y n)] [∀ n, Nonempty (Y n)] :
    ∃ (X : Type) (_ : Lh.Structure X), Countable X ∧
    ∀ {α : Type} (R : ∀ (M : Type) [Lh.Structure M], (α → M) → Prop), FU R →
      (∃ N, ∀ n ≥ N, ∀ v : α → Y n, R (Y n) v) → ∀ v : α → X, R X v := by
  let U : Type := ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product Y
  have hU : ∃ S : Lh.ElementarySubstructure U, Countable S := by
    by_cases hc : Countable U
    · exact ⟨⊤, inferInstance⟩
    · haveI : ∀ n, Countable (Lh.Functions n) := fun _ => inferInstanceAs (Countable Empty)
      haveI := countable_rel
      have hL : Lh.card ≤ Cardinal.aleph0 := by
        have : Countable Lh.Symbols := inferInstanceAs (Countable (_ ⊕ _))
        exact Cardinal.mk_le_aleph0
      obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq (L := Lh) (M := U) ∅
        Cardinal.aleph0.{0} le_rfl (by simp) (by simpa using hL)
        (by simpa using (not_le.1 fun h => hc (Cardinal.mk_le_aleph0_iff.1 h)).le)
      refine ⟨S, Cardinal.mk_le_aleph0_iff.1 ?_⟩
      simpa using hS.le
  obtain ⟨S, hS⟩ := hU
  refine ⟨S, inferInstance, hS, ?_⟩
  rintro α R ⟨φ, hφ⟩ ⟨N, hN⟩ v
  rw [← hφ, ← S.subtype.map_formula φ v]
  have hrep : ∀ a, ∃ f : ∀ n, Y n, (Quotient.mk _ f : U) = (v a : U) :=
    fun a => Quotient.exists_rep _
  choose f hf using hrep
  have : (S.subtype ∘ v) = fun a => (Quotient.mk _ (f a) : U) := by
    funext a; exact (hf a).symm
  rw [this]
  refine (Ultraproduct.realize_formula_cast φ f).2 ?_
  refine Filter.Eventually.filter_mono
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  exact (hφ _ _).2 (hN n hn _)

theorem ps_ap {X M : Type} [Lh.Structure M] (φ : Lh.Formula (Unit ⊕ X)) (v : X → M) :
    PS {y | Ap φ y v} := by
  refine ⟨φ.relabel (Sum.elim .inl fun x => .inr (v x)), fun w => ?_⟩
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  funext s; cases s <;> rfl

/-- The countable nonstandard hierarchy obtained from a sequence of approximations. -/
theorem exists_hier_of (Y : ℕ → Type) [∀ n, Lh.Structure (Y n)] (hY : ∀ n, PreH (Y n) n) :
    ∃ (X : Type) (_ : Lh.Structure X), Countable X ∧ Hier X ∧
      ∀ R : ∀ (M : Type) [Lh.Structure M], (Empty → M) → Prop, FU R →
        (∃ N, ∀ n ≥ N, ∀ v, R (Y n) v) → ∀ v, R X v := by
  haveI : ∀ n, Nonempty (Y n) := fun n => ⟨(hY n).deep.choose⟩
  obtain ⟨X, inst, hX, tr⟩ := exists_transfer Y
  refine ⟨X, inst, hX, ?_, fun R => tr R⟩
  have form : ∀ {S : Set X}, PS S → ∃ φ : Lh.Formula (Unit ⊕ X), ∀ y, Ap φ y id ↔ y ∈ S :=
    fun ⟨φ, h⟩ => ⟨φ, fun y => h fun _ => y⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact tr (α := Fin 1) (fun M _ v => Le (v 0) (v 0)) (FU.le _ _)
      ⟨0, fun n _ v => (hY n).refl _⟩ ![x]
  · intro x y z
    exact tr (α := Fin 3) (fun M _ v => Le (v 0) (v 1) → Le (v 1) (v 2) → Le (v 0) (v 2))
      ((FU.le _ _).imp ((FU.le _ _).imp (FU.le _ _)))
      ⟨0, fun n _ v => (hY n).trans _ _ _⟩ ![x, y, z]
  · intro x y
    have := tr (α := Fin 2) (fun M _ v => ¬ Le (v 0) (v 1) → Le (v 1) (v 0))
      ((FU.le _ _).not.imp (FU.le _ _))
      ⟨0, fun n _ v => or_iff_not_imp_left.1 ((hY n).total _ _)⟩ ![x, y]
    exact or_iff_not_imp_left.2 this
  · intro y x
    exact tr (α := Fin 2) (fun M _ v => E0 (v 0) (v 1) → Lt (v 0) (v 1))
      ((FU.e _ _).imp (FU.lt _ _)) ⟨0, fun n _ v h => (hY n).e_lt _ _ h⟩ ![y, x]
  · intro S hS hne
    obtain ⟨φ, hφ⟩ := form hS
    have := tr (α := X)
      (fun M _ v => (∃ y, Ap φ y (fun x => v x)) →
        ∃ m, Ap φ m (fun x => v x) ∧ ∀ z, Ap φ z (fun x => v x) → Le z m)
      ((FU.ex (FU.ap φ none some)).imp (FU.ex ((FU.ap φ none some).and
        (FU.all ((FU.ap φ none fun x => some (some x)).imp (FU.le _ _))))))
      ⟨0, fun n _ v hne => (hY n).max _ (ps_ap φ v) hne⟩ id
    obtain ⟨m, hm, h⟩ := this (hne.imp fun y hy => (hφ y).2 hy)
    exact ⟨m, (hφ m).1 hm, fun z hz => h z ((hφ z).2 hz)⟩
  · intro S hS hne
    obtain ⟨φ, hφ⟩ := form hS
    have := tr (α := X)
      (fun M _ v => (∃ y, Ap φ y (fun x => v x)) →
        ∃ m, Ap φ m (fun x => v x) ∧ ∀ z, Ap φ z (fun x => v x) → Le m z)
      ((FU.ex (FU.ap φ none some)).imp (FU.ex ((FU.ap φ none some).and
        (FU.all ((FU.ap φ none fun x => some (some x)).imp (FU.le _ _))))))
      ⟨0, fun n _ v hne => (hY n).min _ (ps_ap φ v) hne⟩ id
    obtain ⟨m, hm, h⟩ := this (hne.imp fun y hy => (hφ y).2 hy)
    exact ⟨m, (hφ m).1 hm, fun z hz => h z ((hφ z).2 hz)⟩
  · intro S hS i hi l
    obtain ⟨φ, hφ⟩ := form hS
    have := tr (α := X)
      (fun M _ v => (∀ y, Ap φ y (fun x => v x) → Lt y (v i)) →
        ∃ x, (∀ a ∈ l, x ≠ v a) ∧ Sim x (v i) ∧ ¬ Zr x ∧ ∀ y, E0 y x ↔ Ap φ y (fun x => v x))
      ((FU.all ((FU.ap φ none some).imp (FU.lt _ _))).imp
        (FU.ex ((FU.list l some none).and ((FU.sim _ _).and ((FU.z _).not.and
          (FU.all ((FU.e _ _).iff (FU.ap φ none fun x => some (some x)))))))))
      ⟨l.length + 1, fun n hn v hlt => by
        obtain ⟨x, h1, h2⟩ := (hY n).fib _ (ps_ap φ v) (v i) hlt (l.map v) (by simpa using hn)
        exact ⟨x, fun a ha => h1 _ (List.mem_map_of_mem ha), h2⟩⟩ id
    obtain ⟨x, h1, h2, h3, h4⟩ := this fun y hy => hi y ((hφ y).1 hy)
    exact ⟨x, h1, h2, h3, fun y => (h4 y).trans (hφ y)⟩
  · intro S hS i hi
    obtain ⟨φ, hφ⟩ := form hS
    have := tr (α := X)
      (fun M _ v => (∀ y, Ap φ y (fun x => v x) → Lt y (v i)) →
        ∃ x, (Sim x (v i) ∧ Zr x ∧ ∀ y, E0 y x ↔ Ap φ y (fun x => v x)) ∧
          ∀ x', (Sim x' (v i) ∧ Zr x' ∧ ∀ y, E0 y x' ↔ Ap φ y (fun x => v x)) → x' = x)
      ((FU.all ((FU.ap φ none some).imp (FU.lt _ _))).imp
        (FU.ex (((FU.sim _ _).and ((FU.z _).and
          (FU.all ((FU.e _ _).iff (FU.ap φ none fun x => some (some x)))))).and
          (FU.all (((FU.sim _ _).and ((FU.z _).and
            (FU.all ((FU.e _ _).iff (FU.ap φ none fun x => some (some (some x))))))).imp
              (FU.eq _ _))))))
      ⟨0, fun n _ v hlt => (hY n).zer _ (ps_ap φ v) (v i) hlt⟩ id
    obtain ⟨x, ⟨h2, h3, h4⟩, h5⟩ := this fun y hy => hi y ((hφ y).1 hy)
    exact ⟨x, ⟨h2, h3, fun y => (h4 y).trans (hφ y)⟩, fun x' ⟨h2', h3', h4'⟩ =>
      h5 x' ⟨h2', h3', fun y => (h4' y).trans (hφ y).symm⟩⟩
  · intro n
    exact tr (α := Empty) (fun M _ v => ∃ x, HasD n x) (FU.ex (FU.hasD n none))
      ⟨n, fun k hk v => (hY k).deep.imp fun x hx => hx.mono hk⟩ Empty.elim

end DST
