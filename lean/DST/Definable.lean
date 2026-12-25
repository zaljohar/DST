import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Encoding
import Mathlib.Tactic

/-!
# The language of hierarchies, and definability with parameters

The background structures have three relations: `y E₀ x`, `level x ≤ level y`, and a
predicate `Z` picking one element of every fibre. "Internal" sets are the sets definable
with parameters.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace DST

inductive HRel : ℕ → Type
  | e : HRel 2
  | le : HRel 2
  | z : HRel 1

/-- The language of hierarchies. -/
def Lh : Language := ⟨fun _ => Empty, HRel⟩

section Rels
variable {M : Type*} [Lh.Structure M]
/-- `y E₀ x`. -/
def E0 (y x : M) : Prop := Structure.RelMap (L := Lh) HRel.e ![y, x]
/-- `level x ≤ level y`. -/
def Le (x y : M) : Prop := Structure.RelMap (L := Lh) HRel.le ![x, y]
/-- `x` is the distinguished element of its fibre. -/
def Zr (x : M) : Prop := Structure.RelMap (L := Lh) HRel.z ![x]
/-- Same level. -/
def Sim (x y : M) : Prop := Le x y ∧ Le y x
/-- Strictly lower level. -/
def Lt (x y : M) : Prop := ¬ Le y x
end Rels

/-! ### Quantifying out one variable -/

section Syn
variable {α : Type}

noncomputable def exF (φ : Lh.Formula (Option α)) : Lh.Formula α :=
  Formula.iExs Unit (Formula.relabel (fun o => o.elim (.inr ()) .inl) φ)

theorem realize_exF {M : Type*} [Lh.Structure M] (φ : Lh.Formula (Option α)) (v : α → M) :
    (exF φ).Realize v ↔ ∃ x, φ.Realize (fun o => o.elim x v) := by
  simp only [exF, Formula.realize_iExs, Formula.realize_relabel]
  have : ∀ i : Unit → M, (Sum.elim v i ∘ fun o : Option α => o.elim (.inr ()) .inl) =
      fun o => o.elim (i ()) v := by
    intro i; funext o; cases o <;> rfl
  simp only [this]
  exact ⟨fun ⟨i, h⟩ => ⟨i (), h⟩, fun ⟨x, h⟩ => ⟨fun _ => x, h⟩⟩
end Syn

/-! ### Uniformly first-order relations -/

/-- `R` is expressed by one formula in all structures. -/
def FU {α : Type} (R : ∀ (M : Type) [Lh.Structure M], (α → M) → Prop) : Prop :=
  ∃ φ : Lh.Formula α, ∀ (M : Type) [Lh.Structure M] (v : α → M), φ.Realize v ↔ R M v

namespace FU
variable {α : Type} {R S : ∀ (M : Type) [Lh.Structure M], (α → M) → Prop}

theorem not (h : FU R) : FU fun M _ v => ¬ R M v := by
  obtain ⟨φ, h⟩ := h; exact ⟨∼φ, fun M _ v => by rw [Formula.realize_not, h]⟩
theorem and (h : FU R) (h' : FU S) : FU fun M _ v => R M v ∧ S M v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ ⊓ ψ, fun M _ v => by rw [Formula.realize_inf, h, h']⟩
theorem imp (h : FU R) (h' : FU S) : FU fun M _ v => R M v → S M v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ.imp ψ, fun M _ v => by rw [Formula.realize_imp, h, h']⟩
theorem iff (h : FU R) (h' : FU S) : FU fun M _ v => R M v ↔ S M v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ.iff ψ, fun M _ v => by rw [Formula.realize_iff, h, h']⟩
theorem ex {Q : ∀ (M : Type) [Lh.Structure M], (α → M) → M → Prop}
    (h : FU (α := Option α) fun M _ w => Q M (fun a => w (some a)) (w none)) :
    FU fun M _ v => ∃ x, Q M v x := by
  obtain ⟨φ, h⟩ := h
  exact ⟨exF φ, fun M _ v => by rw [realize_exF]; exact exists_congr fun x => h M _⟩
theorem all {Q : ∀ (M : Type) [Lh.Structure M], (α → M) → M → Prop}
    (h : FU (α := Option α) fun M _ w => Q M (fun a => w (some a)) (w none)) :
    FU fun M _ v => ∀ x, Q M v x := by
  obtain ⟨φ, h⟩ := (h.not.ex (Q := fun M _ v x => ¬ Q M v x)).not
  exact ⟨φ, fun M _ v => (h M v).trans not_exists_not⟩
theorem tru : FU (α := α) fun _ _ _ => True := ⟨⊤, fun _ _ _ => by simp⟩
theorem e (a b : α) : FU fun M _ v => E0 (v a) (v b) :=
  ⟨Relations.formula₂ (L := Lh) HRel.e (Term.var a) (Term.var b),
    fun _ _ _ => Formula.realize_rel₂⟩
theorem le (a b : α) : FU fun M _ v => Le (v a) (v b) :=
  ⟨Relations.formula₂ (L := Lh) HRel.le (Term.var a) (Term.var b),
    fun _ _ _ => Formula.realize_rel₂⟩
theorem z (a : α) : FU fun M _ v => Zr (v a) :=
  ⟨Relations.formula₁ (L := Lh) HRel.z (Term.var a), fun _ _ _ => Formula.realize_rel₁⟩
theorem eq (a b : α) : FU fun M _ v => v a = v b :=
  ⟨Term.equal (Term.var a) (Term.var b), fun _ _ _ => by simp⟩
end FU

/-! ### Sets definable with parameters in one structure -/

section PD
variable {X : Type} [Lh.Structure X]

/-- `R` is definable in `X` with parameters. -/
def PD {α : Type} (R : (α → X) → Prop) : Prop :=
  ∃ φ : Lh.Formula (α ⊕ X), ∀ v, φ.Realize (Sum.elim v id) ↔ R v

/-- `f` is a variable or a parameter. -/
def PT {α : Type} (f : (α → X) → X) : Prop := ∃ s : α ⊕ X, ∀ v, f v = Sum.elim v id s

/-- An internal set: definable with parameters. -/
def PS (S : Set X) : Prop := PD (α := Unit) fun v => v () ∈ S

theorem PT.var {α : Type} (a : α) : PT (X := X) fun v => v a := ⟨.inl a, fun _ => rfl⟩
theorem PT.const {α : Type} (x : X) : PT (α := α) fun _ => x := ⟨.inr x, fun _ => rfl⟩

namespace PD
variable {α : Type} {R S : (α → X) → Prop}

theorem congr (h : PD R) (h' : ∀ v, R v ↔ S v) : PD S := by
  obtain ⟨φ, h⟩ := h; exact ⟨φ, fun v => (h v).trans (h' v)⟩
theorem not (h : PD R) : PD fun v => ¬ R v := by
  obtain ⟨φ, h⟩ := h; exact ⟨∼φ, fun v => by rw [Formula.realize_not, h]⟩
theorem and (h : PD R) (h' : PD S) : PD fun v => R v ∧ S v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ ⊓ ψ, fun v => by rw [Formula.realize_inf, h, h']⟩
theorem or (h : PD R) (h' : PD S) : PD fun v => R v ∨ S v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ ⊔ ψ, fun v => by rw [Formula.realize_sup, h, h']⟩
theorem imp (h : PD R) (h' : PD S) : PD fun v => R v → S v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ.imp ψ, fun v => by rw [Formula.realize_imp, h, h']⟩
theorem ex {Q : (α → X) → X → Prop}
    (h : PD (α := Option α) fun w => Q (fun a => w (some a)) (w none)) :
    PD fun v => ∃ x, Q v x := by
  obtain ⟨φ, h⟩ := h
  refine ⟨exF (φ.relabel (Sum.elim (fun o => o.elim none fun a => some (.inl a))
    fun x => some (.inr x))), fun v => ?_⟩
  rw [realize_exF]
  refine exists_congr fun x => ?_
  rw [Formula.realize_relabel]
  refine Iff.trans (iff_of_eq (congrArg _ ?_)) (h fun o => o.elim x v)
  funext s; rcases s with (_ | a) | x <;> rfl
theorem all {Q : (α → X) → X → Prop}
    (h : PD (α := Option α) fun w => Q (fun a => w (some a)) (w none)) :
    PD fun v => ∀ x, Q v x :=
  ((h.not.ex (Q := fun v x => ¬ Q v x)).not).congr fun v => not_exists_not
theorem e {f g : (α → X) → X} (hf : PT f) (hg : PT g) : PD fun v => E0 (f v) (g v) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨Relations.formula₂ (L := Lh) HRel.e (Term.var a) (Term.var b),
    fun v => by
      change _ ↔ E0 (f v) (g v)
      rw [ha, hb]; exact Formula.realize_rel₂⟩
theorem le {f g : (α → X) → X} (hf : PT f) (hg : PT g) : PD fun v => Le (f v) (g v) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨Relations.formula₂ (L := Lh) HRel.le (Term.var a) (Term.var b),
    fun v => by
      change _ ↔ Le (f v) (g v)
      rw [ha, hb]; exact Formula.realize_rel₂⟩
theorem z {f : (α → X) → X} (hf : PT f) : PD fun v => Zr (f v) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨Relations.formula₁ (L := Lh) HRel.z (Term.var a), fun v => by
    change _ ↔ Zr (f v)
    rw [ha]; exact Formula.realize_rel₁⟩
theorem eq {f g : (α → X) → X} (hf : PT f) (hg : PT g) : PD fun v => f v = g v := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨Term.equal (Term.var a) (Term.var b), fun v => by
    change _ ↔ f v = g v
    rw [ha, hb]; simp⟩
theorem fls : PD fun _ : α → X => False := ⟨⊥, fun _ => by simp⟩

/-- Substituting variables or parameters. -/
theorem subst {β : Type} {R : (β → X) → Prop} (h : PD R) {f : β → (α → X) → X}
    (hf : ∀ b, PT (f b)) : PD fun v => R fun b => f b v := by
  obtain ⟨φ, h⟩ := h
  choose s hs using hf
  refine ⟨φ.relabel (Sum.elim s .inr), fun v => ?_⟩
  rw [Formula.realize_relabel]
  refine Iff.trans (iff_of_eq (congrArg _ ?_)) (h fun b => f b v)
  funext t; rcases t with b | x
  · exact (hs b v).symm
  · rfl
end PD

theorem PS.mem {S : Set X} (h : PS S) {α : Type} {f : (α → X) → X} (hf : PT f) :
    PD fun v => f v ∈ S := PD.subst h (f := fun _ => f) fun _ => hf

/-- A definable binary relation. -/
def PR (R : X → X → Prop) : Prop := PD (α := Bool) fun v => R (v false) (v true)

theorem PR.app {R : X → X → Prop} (h : PR R) {α : Type} {f g : (α → X) → X} (hf : PT f)
    (hg : PT g) : PD fun v => R (f v) (g v) :=
  PD.subst h (f := fun b => bif b then g else f) fun b => by cases b <;> assumption

theorem countable_rel (n : ℕ) : Countable (Lh.Relations n) := by
  refine ⟨⟨fun r : HRel n => match r with | .e => 0 | .le => 1 | .z => 2, ?_⟩⟩
  intro a b h; cases a <;> cases b <;> first | rfl | simp at h

theorem countable_formula {α : Type} [Countable α] : Countable (Lh.Formula α) := by
  haveI : ∀ n, Countable (Lh.Functions n) := fun _ => inferInstanceAs (Countable Empty)
  haveI := countable_rel
  have hL : Lh.card ≤ Cardinal.aleph0 := by
    have : Countable Lh.Symbols := inferInstanceAs (Countable (_ ⊕ _))
    exact Cardinal.mk_le_aleph0
  have h := BoundedFormula.card_le (L := Lh) (α := α)
  have h2 : Cardinal.mk (Σ n, Lh.BoundedFormula α n) ≤ Cardinal.aleph0 := by
    refine h.trans (max_le le_rfl ?_)
    refine (Cardinal.add_le_aleph0).2 ⟨?_, ?_⟩
    · exact Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0
    · exact Cardinal.lift_le_aleph0.2 hL
  haveI : Countable (Σ n, Lh.BoundedFormula α n) := Cardinal.mk_le_aleph0_iff.1 h2
  exact Function.Injective.countable
    (f := fun φ : Lh.Formula α => (⟨0, φ⟩ : Σ n, Lh.BoundedFormula α n))
    fun a b h => by simpa using h

theorem countable_PS [Countable X] : {S : Set X | PS S}.Countable := by
  classical
  haveI := countable_formula (α := Unit ⊕ X)
  refine (Set.countable_range fun φ : Lh.Formula (Unit ⊕ X) =>
    {x : X | φ.Realize (Sum.elim (fun _ => x) id)}).mono ?_
  rintro S ⟨φ, h⟩
  exact ⟨φ, by ext x; exact h fun _ => x⟩
end PD
end DST
