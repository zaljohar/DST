import DST.Model
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.Skolem

/-!
# A countable nonstandard hierarchy, and the consistency of DST

`HL K n` is the hierarchy with levels `0,…,n-1`, whose elements at level `i` are pairs `(A, k)`
of a set `A` of elements of lower level and a label `k ∈ K`. We take an ultraproduct of the
`HL (K n) (n+1)` and a countable elementary substructure of it. With `K n = {k | k ≤ n}` each
factor is finite; with `K n = ℕ` each factor contains a Dedekind infinite set.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace DST

/-- The hierarchy with `n` levels and labels in `K`. -/
def HL (K : Set ℕ) : ℕ → Type
  | 0 => Empty
  | n + 1 => HL K n ⊕ (Set (HL K n) × K)

namespace HL
variable {K : Set ℕ}
/-- Level. -/
def lev : ∀ {n}, HL K n → ℕ
  | 0, x => x.elim
  | _ + 1, .inl x => lev x
  | n + 1, .inr _ => n
/-- Lower-level coordinate. -/
def ext : ∀ {n}, HL K n → Set (HL K n)
  | 0, x => x.elim
  | _ + 1, .inl x => Sum.inl '' ext x
  | _ + 1, .inr p => Sum.inl '' p.1
/-- Label. -/
def lab : ∀ {n}, HL K n → ℕ
  | 0, x => x.elim
  | _ + 1, .inl x => lab x
  | _ + 1, .inr p => p.2.1

theorem lev_lt : ∀ {n} (x : HL K n), lev x < n
  | 0, x => x.elim
  | _ + 1, .inl x => Nat.lt_succ_of_lt (lev_lt x)
  | n + 1, .inr _ => Nat.lt_succ_self n

theorem ext_lev : ∀ {n} (x y : HL K n), y ∈ ext x → lev y < lev x
  | 0, x, _, _ => x.elim
  | _ + 1, .inl x, _, ⟨y, hy, rfl⟩ => ext_lev x y hy
  | _ + 1, .inr _, _, ⟨y, _, rfl⟩ => lev_lt y

/-- Each triple (level, set of lower-level elements, label) occurs exactly once. -/
theorem exists_unique : ∀ {n} (i : ℕ) (_ : i < n) (S : Set (HL K n)) (_ : ∀ y ∈ S, lev y < i)
    (k : ℕ) (_ : k ∈ K), ∃ x, (lev x = i ∧ ext x = S ∧ lab x = k) ∧
      ∀ x', lev x' = i ∧ ext x' = S ∧ lab x' = k → x' = x
  | 0, i, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, hi, S, hS, k, hk => by
    have hSi : (Sum.inl '' (Sum.inl ⁻¹' S : Set (HL K n)) : Set (HL K (n + 1))) = S := by
      apply Set.image_preimage_eq_of_subset
      intro y hy
      cases y with
      | inl y => exact ⟨y, rfl⟩
      | inr p =>
        have h1 : n < i := hS _ hy
        omega
    have inj : Function.Injective (Set.image (Sum.inl : HL K n → HL K n ⊕ (Set (HL K n) × K))) :=
      Set.image_injective.2 Sum.inl_injective
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · obtain ⟨x, ⟨h1, h2, h3⟩, h4⟩ := exists_unique i h (Sum.inl ⁻¹' S)
        (fun y hy => hS (Sum.inl y) hy) k hk
      refine ⟨.inl x, ⟨h1, ?_, h3⟩, ?_⟩
      · exact (congrArg (Set.image Sum.inl) h2).trans hSi
      · rintro (x' | p) ⟨h1', h2', h3'⟩
        · refine congrArg _ (h4 x' ⟨h1', ?_, h3'⟩)
          exact inj ((show Sum.inl '' ext x' = S from h2').trans hSi.symm)
        · have : n = i := h1'
          omega
    · refine ⟨.inr (Sum.inl ⁻¹' S, ⟨k, hk⟩), ⟨rfl, hSi, rfl⟩, ?_⟩
      rintro (x' | ⟨A, k'⟩) ⟨h1', h2', h3'⟩
      · have := lev_lt x'
        have h1' : lev x' = i := h1'
        omega
      · have h3' : k' = ⟨k, hk⟩ := Subtype.ext h3'
        have h2' : A = Sum.inl ⁻¹' S := inj ((show Sum.inl '' A = S from h2').trans hSi.symm)
        rw [h2', h3']

theorem finite [Finite K] : ∀ n, Finite (HL K n)
  | 0 => inferInstanceAs (Finite Empty)
  | n + 1 => by
    haveI := finite n
    exact inferInstanceAs (Finite (HL K n ⊕ (Set (HL K n) × K)))
end HL

instance (K : Set ℕ) (n : ℕ) : Lh.Structure (HL K n) where
  funMap := fun f _ => f.elim
  RelMap := fun r v => match r, v with
    | HRel.e, v => v 0 ∈ HL.ext (v 1)
    | HRel.le, v => HL.lev (v 0) ≤ HL.lev (v 1)
    | HRel.z, v => HL.lab (v 0) = 0

theorem hl_e {K : Set ℕ} {n} (y x : HL K n) : E0 y x ↔ y ∈ HL.ext x := Iff.rfl
theorem hl_le {K : Set ℕ} {n} (y x : HL K n) : Le y x ↔ HL.lev y ≤ HL.lev x := Iff.rfl
theorem hl_z {K : Set ℕ} {n} (x : HL K n) : Zr x ↔ HL.lab x = 0 := Iff.rfl
theorem hl_lt {K : Set ℕ} {n} (y x : HL K n) : Lt y x ↔ HL.lev y < HL.lev x := by
  unfold Lt; rw [hl_le, not_le]
theorem hl_sim {K : Set ℕ} {n} (y x : HL K n) : Sim y x ↔ HL.lev y = HL.lev x := by
  unfold Sim; rw [hl_le, hl_le]; omega

/-! ### Transfer -/

/-- The ultraproduct. -/
abbrev Ult (K : ℕ → Set ℕ) : Type :=
  ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product fun n => HL (K n) (n + 1)

/-- A countable structure in which every uniformly first-order statement true in almost all
finite-length hierarchies holds. -/
theorem exists_countable_transfer (K : ℕ → Set ℕ) (hK : ∀ n, 0 ∈ K n) : ∃ (X : Type) (_ : Lh.Structure X), Countable X ∧
    ∀ {α : Type} (R : ∀ (M : Type) [Lh.Structure M], (α → M) → Prop), FU R →
      (∃ N, ∀ n ≥ N, ∀ v : α → HL (K n) (n + 1), R (HL (K n) (n + 1)) v) → ∀ v : α → X, R X v := by
  haveI : ∀ n, Nonempty (HL (K n) (n + 1)) := fun n => ⟨.inr (∅, ⟨0, hK n⟩)⟩
  have hU : ∃ S : Lh.ElementarySubstructure (Ult K), Countable S := by
    by_cases hc : Countable (Ult K)
    · exact ⟨⊤, inferInstance⟩
    · haveI : ∀ n, Countable (Lh.Functions n) := fun _ => inferInstanceAs (Countable Empty)
      haveI := countable_rel
      have hL : Lh.card ≤ Cardinal.aleph0 := by
        have : Countable Lh.Symbols := inferInstanceAs (Countable (_ ⊕ _))
        exact Cardinal.mk_le_aleph0
      obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq (L := Lh) (M := Ult K) ∅
        Cardinal.aleph0.{0} le_rfl (by simp) (by simpa using hL)
        (by simpa using (not_le.1 fun h => hc (Cardinal.mk_le_aleph0_iff.1 h)).le)
      refine ⟨S, Cardinal.mk_le_aleph0_iff.1 ?_⟩
      simpa using hS.le
  obtain ⟨S, hS⟩ := hU
  refine ⟨S, inferInstance, hS, ?_⟩
  rintro α R ⟨φ, hφ⟩ ⟨N, hN⟩ v
  rw [← hφ, ← S.subtype.map_formula φ v]
  have hrep : ∀ a, ∃ f : ∀ n, HL (K n) (n + 1), (Quotient.mk _ f : Ult K) = (v a : Ult K) :=
    fun a => Quotient.exists_rep _
  choose f hf using hrep
  have : (S.subtype ∘ v) = fun a => (Quotient.mk _ (f a) : Ult K) := by
    funext a; exact (hf a).symm
  rw [this]
  refine (Ultraproduct.realize_formula_cast φ f).2 ?_
  refine Filter.Eventually.filter_mono
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  exact (hφ _ _).2 (hN n hn _)

/-! ### The first-order schemas -/

section Schemas
variable {X : Type}

/-- Membership in the set defined by `φ` with parameters `v`. -/
def Ap (φ : Lh.Formula (Unit ⊕ X)) {M : Type} [Lh.Structure M] (y : M) (v : X → M) : Prop :=
  φ.Realize (Sum.elim (fun _ => y) v)

theorem FU.ap (φ : Lh.Formula (Unit ⊕ X)) {α : Type} (a : α) (g : X → α) :
    FU fun M _ w => Ap φ (w a) (fun x => w (g x)) := by
  refine ⟨φ.relabel (Sum.elim (fun _ => a) g), fun M _ v => ?_⟩
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  funext s; cases s <;> rfl

theorem FU.lt {α : Type} (a b : α) : FU fun M _ v => Lt (v a) (v b) := (FU.le b a).not
theorem FU.sim {α : Type} (a b : α) : FU fun M _ v => Sim (v a) (v b) :=
  (FU.le a b).and (FU.le b a)

theorem FU.list {α β : Type} (l : List β) (g : β → α) (b : α) :
    FU fun M _ v => ∀ a ∈ l, v b ≠ v (g a) := by
  induction l with
  | nil => obtain ⟨φ, h⟩ := FU.tru (α := α); exact ⟨φ, fun M _ v => (h M v).trans (by simp)⟩
  | cons c l ih =>
    obtain ⟨φ, h⟩ := (FU.eq b (g c)).not.and ih
    exact ⟨φ, fun M _ v => (h M v).trans (by simp)⟩

theorem FU.hasD : ∀ (n : ℕ) {α : Type} (a : α), FU fun M _ v => HasD n (v a)
  | 0, _, _ => FU.tru
  | n + 1, _, a => FU.ex (Q := fun M _ v y => Lt y (v a) ∧ HasD n y)
      ((FU.lt _ _).and (FU.hasD n none))

theorem hasD_hl {K : Set ℕ} (hK : 0 ∈ K) {n : ℕ} : ∀ (k : ℕ) (x : HL K n), k ≤ HL.lev x → HasD k x
  | 0, _, _ => trivial
  | k + 1, x, h => by
    obtain ⟨y, ⟨hy, -⟩, -⟩ := HL.exists_unique k (lt_trans h (HL.lev_lt x)) ∅ (by simp) 0 hK
    exact ⟨y, (hl_lt _ _).2 (by omega), hasD_hl hK k y hy.ge⟩
end Schemas

/-- There is a countable nonstandard hierarchy, and it satisfies every sentence about `E₀`
that is true in all but finitely many of the given hierarchies. -/
theorem exists_hier (K : ℕ → Set ℕ) (hK : ∀ n, ∀ k ≤ n, k ∈ K n) :
    ∃ (X : Type) (_ : Lh.Structure X), Countable X ∧ Hier X ∧
      ∀ R : ∀ (M : Type) [Lh.Structure M], (Empty → M) → Prop, FU R →
        (∃ N, ∀ n ≥ N, ∀ v, R (HL (K n) (n + 1)) v) → ∀ v, R X v := by
  have hK0 : ∀ n, 0 ∈ K n := fun n => hK n 0 (Nat.zero_le _)
  obtain ⟨X, inst, hX, tr⟩ := exists_countable_transfer K hK0
  refine ⟨X, inst, hX, ?_, fun R => tr R⟩
  have form : ∀ {S : Set X}, PS S → ∃ φ : Lh.Formula (Unit ⊕ X), ∀ y, Ap φ y id ↔ y ∈ S :=
    fun ⟨φ, h⟩ => ⟨φ, fun y => h fun _ => y⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact tr (α := Fin 1) (fun M _ v => Le (v 0) (v 0)) (FU.le _ _)
      ⟨0, fun n _ v => (hl_le _ _).2 le_rfl⟩ ![x]
  · intro x y z
    exact tr (α := Fin 3) (fun M _ v => Le (v 0) (v 1) → Le (v 1) (v 2) → Le (v 0) (v 2))
      ((FU.le _ _).imp ((FU.le _ _).imp (FU.le _ _)))
      ⟨0, fun n _ v => by simp only [hl_le]; omega⟩ ![x, y, z]
  · intro x y
    have := tr (α := Fin 2) (fun M _ v => ¬ Le (v 0) (v 1) → Le (v 1) (v 0))
      ((FU.le _ _).not.imp (FU.le _ _)) ⟨0, fun n _ v => by simp only [hl_le]; omega⟩ ![x, y]
    exact or_iff_not_imp_left.2 this
  · intro y x
    exact tr (α := Fin 2) (fun M _ v => E0 (v 0) (v 1) → Lt (v 0) (v 1))
      ((FU.e _ _).imp (FU.lt _ _))
      ⟨0, fun n _ v h => (hl_lt _ _).2 (HL.ext_lev _ _ h)⟩ ![y, x]
  · intro S hS hne
    obtain ⟨φ, hφ⟩ := form hS
    have := tr (α := X)
      (fun M _ v => (∃ y, Ap φ y (fun x => v x)) →
        ∃ m, Ap φ m (fun x => v x) ∧ ∀ z, Ap φ z (fun x => v x) → Le z m)
      ((FU.ex (FU.ap φ none some)).imp (FU.ex ((FU.ap φ none some).and
        (FU.all ((FU.ap φ none fun x => some (some x)).imp (FU.le _ _))))))
      ⟨0, fun n _ v hne => by
        obtain ⟨m, hm, hmax⟩ := WellFounded.has_min
          (measure fun y : HL (K n) (n + 1) => n + 1 - HL.lev y).wf {y | Ap φ y fun x => v x} hne
        refine ⟨m, hm, fun z hz => (hl_le _ _).2 ?_⟩
        have h1 : ¬ (n + 1 - HL.lev z < n + 1 - HL.lev m) := hmax z hz
        have h2 := HL.lev_lt z
        omega⟩ id
    obtain ⟨m, hm, h⟩ := this (hne.imp fun y hy => (hφ y).2 hy)
    exact ⟨m, (hφ m).1 hm, fun z hz => h z ((hφ z).2 hz)⟩
  · intro S hS hne
    obtain ⟨φ, hφ⟩ := form hS
    have := tr (α := X)
      (fun M _ v => (∃ y, Ap φ y (fun x => v x)) →
        ∃ m, Ap φ m (fun x => v x) ∧ ∀ z, Ap φ z (fun x => v x) → Le m z)
      ((FU.ex (FU.ap φ none some)).imp (FU.ex ((FU.ap φ none some).and
        (FU.all ((FU.ap φ none fun x => some (some x)).imp (FU.le _ _))))))
      ⟨0, fun n _ v hne => by
        obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (measure (HL.lev (K := K n) (n := n + 1))).wf
          {y | Ap φ y fun x => v x} hne
        exact ⟨m, hm, fun z hz => (hl_le _ _).2 (not_lt.1 (hmin z hz))⟩⟩ id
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
        have hlt' : ∀ y ∈ {y | Ap φ y fun x => v x}, HL.lev y < HL.lev (v i) :=
          fun y hy => (hl_lt _ _).1 (hlt y hy)
        obtain ⟨k, hkn, hk, hkl⟩ : ∃ k, k ≤ n ∧ k ≠ 0 ∧ ∀ a ∈ l, HL.lab (v a) ≠ k := by
          have hcard : (insert 0 (l.map fun a => HL.lab (v a)).toFinset).card <
              (Finset.range (n + 1)).card := by
            have h1 := Finset.card_insert_le 0 (l.map fun a => HL.lab (v a)).toFinset
            have h2 := List.toFinset_card_le (l.map fun a => HL.lab (v a))
            rw [List.length_map] at h2
            rw [Finset.card_range]
            omega
          obtain ⟨k, hk1, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, not_or, not_exists,
            not_and] at hk
          exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1), hk.1, hk.2⟩
        obtain ⟨x, ⟨h1, h2, h3⟩, -⟩ := HL.exists_unique _ (HL.lev_lt (v i)) _ hlt' k (hK n k hkn)
        refine ⟨x, fun a ha h => hkl a ha (h ▸ h3), (hl_sim _ _).2 h1, ?_, fun y => ?_⟩
        · rw [hl_z, h3]; exact hk
        · rw [hl_e, h2]; rfl⟩ id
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
      ⟨0, fun n _ v hlt => by
        have hlt' : ∀ y ∈ {y | Ap φ y fun x => v x}, HL.lev y < HL.lev (v i) :=
          fun y hy => (hl_lt _ _).1 (hlt y hy)
        obtain ⟨x, ⟨h1, h2, h3⟩, h4⟩ := HL.exists_unique _ (HL.lev_lt (v i)) _ hlt' 0 (hK0 n)
        refine ⟨x, ⟨(hl_sim _ _).2 h1, h3, fun y => ?_⟩, fun x' ⟨h1', h2', h3'⟩ => ?_⟩
        · rw [hl_e, h2]; rfl
        · exact h4 x' ⟨(hl_sim _ _).1 h1', Set.ext h3', h2'⟩⟩ id
    obtain ⟨x, ⟨h2, h3, h4⟩, h5⟩ := this fun y hy => hi y ((hφ y).1 hy)
    exact ⟨x, ⟨h2, h3, fun y => (h4 y).trans (hφ y)⟩, fun x' ⟨h2', h3', h4'⟩ =>
      h5 x' ⟨h2', h3', fun y => (h4' y).trans (hφ y).symm⟩⟩
  · intro n
    exact tr (α := Empty) (fun M _ v => ∃ x, HasD n x) (FU.ex (FU.hasD n none))
      ⟨n, fun k hk v => by
        obtain ⟨x, ⟨hx, -⟩, -⟩ := HL.exists_unique (K := K k) (n := k + 1) k (Nat.lt_succ_self k) ∅
          (by simp) 0 (hK0 k)
        exact ⟨x, hasD_hl (hK0 k) n x (by omega)⟩⟩ Empty.elim

/-- **Consistency of Disguised Set Theory.** -/
theorem DST_isSatisfiable : DST.IsSatisfiable := by
  obtain ⟨X, inst, hX, H, -⟩ := exists_hier (fun n => {k | k ≤ n}) fun n k hk => hk
  obtain ⟨m, hm, -⟩ := H.models
  letI := strOf m
  haveI : Nonempty X := let ⟨x, _⟩ := H.deep 0; ⟨x⟩
  exact Theory.Model.isSatisfiable X

/-- No contradiction follows from the axioms. -/
theorem DST_consistent : ¬ DST ⊨ᵇ (⊥ : Lset.Sentence) := by
  intro h
  obtain ⟨M⟩ := DST_isSatisfiable
  have := Theory.models_sentence_iff.1 h M
  simp [Sentence.Realize] at this

end DST
