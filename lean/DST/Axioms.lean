import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Satisfiability

/-!
# Disguised Set Theory: language and axioms

The axioms are given as genuine first-order sentences in the language with one
binary relation symbol.  `models_DST_iff` unfolds what it means to satisfy them.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace DST

/-- The only relation symbol: binary membership. -/
inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The first-order language of set theory. -/
def Lset : Language := ⟨fun _ => Empty, MemRel⟩

/-- The structure on `X` with membership `m`, where `m y x` reads `y ∈ x`. -/
@[reducible] def strOf {X : Type*} (m : X → X → Prop) : Lset.Structure X where
  funMap := fun f _ => f.elim
  RelMap := fun r v => match r, v with
    | MemRel.mem, v => m (v 0) (v 1)

/-! ### Semantic versions of the defined notions -/

section Semantic
variable {X : Type*} (m : X → X → Prop)

/-- `t` is transitive. -/
def Tran (t : X) : Prop := ∀ u v, m u v → m v t → m u t

/-- `y D x`: `y` belongs to every transitive set including `x`. -/
def Desc (y x : X) : Prop := ∀ t, Tran m t → (∀ z, m z x → m z t) → m y t

/-- `y E x`: disguised membership, `y ∈ x ∧ ¬ x D y`. -/
def Dis (y x : X) : Prop := m y x ∧ ¬ Desc m x y
end Semantic

/-! ### Formulas -/

/-- The atomic formula `a ∈ b`, for variables `a b`. -/
def memF {α : Type} (a b : α) : Lset.Formula α :=
  Relations.formula₂ (L := Lset) MemRel.mem (Term.var a) (Term.var b)

/-- `Tran(t)`: `∀ u v, u ∈ v → v ∈ t → u ∈ t`. -/
noncomputable def tranF {α : Type} (t : α) : Lset.Formula α :=
  Formula.iAlls (Fin 2)
    (memF (.inr 0) (.inr 1) ⟹ (memF (.inr 1) (.inl t) ⟹ memF (.inr 0) (.inl t)))

/-- `x ⊆ t`. -/
noncomputable def subF {α : Type} (x t : α) : Lset.Formula α :=
  Formula.iAlls Unit (memF (.inr ()) (.inl x) ⟹ memF (.inr ()) (.inl t))

/-- `y D x`. -/
noncomputable def descF {α : Type} (y x : α) : Lset.Formula α :=
  Formula.iAlls Unit
    (tranF (.inr ()) ⟹ (subF (.inl x) (.inr ()) ⟹ memF (.inl y) (.inr ())))

/-- `y E x`. -/
noncomputable def disF {α : Type} (y x : α) : Lset.Formula α :=
  memF y x ⊓ ∼(descF x y)

/-- Replace each atomic formula `s ∈ t` by `s E t`. The formulas built from `=` and `E`
only are exactly the formulas `disguise φ`. -/
noncomputable def disguise {α : Type} : ∀ {n : ℕ}, Lset.BoundedFormula α n → Lset.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal s t => .equal s t
  | n, .rel (l := _) MemRel.mem ts =>
      BoundedFormula.relabel (n := n) (k := 0) (id : α ⊕ Fin n → α ⊕ Fin n)
        ((disF (0 : Fin 2) 1).subst ts)
  | _, .imp φ ψ => .imp (disguise φ) (disguise ψ)
  | _, .all φ => .all (disguise φ)

/-- Axiom I. -/
noncomputable def extA : Lset.Sentence :=
  Formula.iAlls (Fin 2)
    ((Formula.iAlls Unit (memF (.inr ()) (.inl (.inr 0)) ⇔ memF (.inr ()) (.inl (.inr 1))))
      ⟹ Term.equal (Term.var (.inr 0)) (Term.var (.inr 1)))

/-- Axiom II. -/
noncomputable def covA : Lset.Sentence :=
  Formula.iAlls Unit (Formula.iExs Unit (tranF (.inr ()) ⊓ subF (.inl (.inr ())) (.inr ())))

/-- Axiom III for the disguised form of `φ(p₀,…,p_{k-1}, y)`:
`∀ p, ∃ x, ∀ y, y ∈ x ↔ φᴱ(p, y)`. The variable `x` does not occur in `φ`. -/
noncomputable def comprA {k : ℕ} (φ : Lset.Formula (Fin k ⊕ Unit)) : Lset.Sentence :=
  Formula.iAlls (Fin k) (Formula.iExs Unit (Formula.iAlls Unit
    (memF (.inr ()) (.inl (.inr ())) ⇔
      Formula.relabel (Sum.elim (fun i => .inl (.inl (.inr i))) (fun _ => .inr ()))
        (disguise φ : Lset.Formula (Fin k ⊕ Unit)))))

/-- Axiom IV for an arbitrary formula `φ(p₀,…,p_{k-1}, v)`. -/
noncomputable def indA {k : ℕ} (φ : Lset.Formula (Fin k ⊕ Unit)) : Lset.Sentence :=
  Formula.iAlls (Fin k) (Formula.iAlls Unit (
    (Formula.relabel (Sum.elim (fun i => .inl (.inr i)) (fun _ => .inr ())) φ
      ⊓ Formula.iAlls (Fin 2)
        ((Formula.relabel (Sum.elim (fun i => .inl (.inl (.inr i))) (fun _ => .inr 0)) φ
            ⊓ memF (.inr 1) (.inr 0))
          ⟹ Formula.relabel (Sum.elim (fun i => .inl (.inl (.inr i))) (fun _ => .inr 1)) φ))
    ⟹ Formula.iAlls Unit (descF (.inr ()) (.inl (.inr ()))
        ⟹ Formula.relabel (Sum.elim (fun i => .inl (.inl (.inr i))) (fun _ => .inr ())) φ)))

/-- Disguised Set Theory. -/
def DST : Lset.Theory :=
  {extA, covA}
    ∪ {σ | ∃ (k : ℕ) (φ : Lset.Formula (Fin k ⊕ Unit)), σ = comprA φ}
    ∪ {σ | ∃ (k : ℕ) (φ : Lset.Formula (Fin k ⊕ Unit)), σ = indA φ}

/-! ### Semantics of the formulas -/

section Realize
variable {X : Type*} (m : X → X → Prop)

/-- Truth of `φ` in `(X, m)`. -/
def Sat {α : Type} (φ : Lset.Formula α) (v : α → X) : Prop :=
  letI := strOf m; φ.Realize v

theorem realize_memF {α : Type} (a b : α) (v : α → X) :
    (letI := strOf m; (memF a b).Realize v) ↔ m (v a) (v b) := by
  letI := strOf m
  simp only [memF]
  rfl

theorem realize_tranF {α : Type} (t : α) (v : α → X) :
    (letI := strOf m; (tranF t).Realize v) ↔ Tran m (v t) := by
  letI := strOf m
  simp only [tranF, Formula.realize_iAlls, Formula.realize_imp, realize_memF, Tran,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h u w => by simpa using h ![u, w], fun h i => h _ _⟩

theorem realize_subF {α : Type} (x t : α) (v : α → X) :
    (letI := strOf m; (subF x t).Realize v) ↔ ∀ z, m z (v x) → m z (v t) := by
  letI := strOf m
  simp only [subF, Formula.realize_iAlls, Formula.realize_imp, realize_memF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h z => h fun _ => z, fun h i => h _⟩

theorem realize_descF {α : Type} (y x : α) (v : α → X) :
    (letI := strOf m; (descF y x).Realize v) ↔ Desc m (v y) (v x) := by
  letI := strOf m
  simp only [descF, Formula.realize_iAlls, Formula.realize_imp, realize_memF, realize_tranF,
    realize_subF, Sum.elim_inl, Sum.elim_inr, Desc]
  exact ⟨fun h z => h fun _ => z, fun h i => h _⟩

theorem realize_disF {α : Type} (y x : α) (v : α → X) :
    (letI := strOf m; (disF y x).Realize v) ↔ Dis m (v y) (v x) := by
  letI := strOf m
  simp only [disF, Formula.realize_inf, Formula.realize_not, realize_memF, realize_descF, Dis]

/-- Terms of `Lset` are variables, so their value does not depend on membership. -/
theorem term_realize_eq (m' : X → X → Prop) {α : Type} (t : Lset.Term α) (v : α → X) :
    (letI := strOf m; t.realize v) = (letI := strOf m'; t.realize v) := by
  cases t with
  | var => rfl
  | func f => exact f.elim

/-- `disguise φ` holds in `(X, ∈)` iff `φ` holds in `(X, E)`. -/
theorem realize_disguise {α : Type} {n : ℕ} (φ : Lset.BoundedFormula α n) (v : α → X)
    (w : Fin n → X) :
    (letI := strOf m; (disguise φ).Realize v w) ↔
      (letI := strOf (Dis m); φ.Realize v w) := by
  induction φ with
  | falsum => rfl
  | equal s t =>
    simp only [disguise, BoundedFormula.Realize]
    rw [term_realize_eq m (Dis m) s, term_realize_eq m (Dis m) t]
  | rel r ts =>
    cases r
    letI := strOf m
    simp only [disguise]
    rw [BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
    have := realize_disF m (0 : Fin 2) 1 (fun a => (ts a).realize (Sum.elim v w))
    simp only [BoundedFormula.Realize]
    refine Iff.trans ?_ (this.trans ?_)
    · unfold Formula.Realize
      refine iff_of_eq ?_
      have h1 : ∀ (f g : Fin 2 → X) (a b : Fin 0 → X), f = g →
          BoundedFormula.Realize (disF (0 : Fin 2) 1) f a =
            BoundedFormula.Realize (disF (0 : Fin 2) 1) g b := by
        intro f g a b h
        rw [h, Subsingleton.elim a b]
      refine h1 _ _ _ _ (funext fun a => congrArg (fun s => (ts a).realize s) ?_)
      funext s; cases s <;> simp
    · change Dis m _ _ ↔ Dis m _ _
      rw [term_realize_eq m (Dis m) (ts 0), term_realize_eq m (Dis m) (ts 1)]
  | imp _ _ ih1 ih2 => simp only [disguise, BoundedFormula.Realize, ih1, ih2]
  | all _ ih => simp only [disguise, BoundedFormula.Realize, ih]

/-- What it means for `(X, m)` to satisfy `DST`. -/
theorem models_DST_iff :
    (letI := strOf m; X ⊨ DST) ↔
      (∀ x y, (∀ z, m z x ↔ m z y) → x = y) ∧
      (∀ x, ∃ t, Tran m t ∧ ∀ z, m z x → m z t) ∧
      (∀ (k : ℕ) (φ : Lset.Formula (Fin k ⊕ Unit)) (p : Fin k → X),
        ∃ x, ∀ y, m y x ↔ Sat (Dis m) φ (Sum.elim p fun _ => y)) ∧
      (∀ (k : ℕ) (φ : Lset.Formula (Fin k ⊕ Unit)) (p : Fin k → X) (x : X),
        Sat m φ (Sum.elim p fun _ => x) →
        (∀ u v, Sat m φ (Sum.elim p fun _ => u) → m v u → Sat m φ (Sum.elim p fun _ => v)) →
        ∀ z, Desc m z x → Sat m φ (Sum.elim p fun _ => z)) := by
  letI := strOf m
  have hext : (X ⊨ extA) ↔ ∀ x y, (∀ z, m z x ↔ m z y) → x = y := by
    simp only [extA, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_iff, realize_memF, Formula.realize_equal, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h x y hz => by simpa using h ![x, y] fun i => by simpa using hz (i ()),
      fun h i hz => h _ _ fun z => hz fun _ => z⟩
  have hcov : (X ⊨ covA) ↔ ∀ x, ∃ t, Tran m t ∧ ∀ z, m z x → m z t := by
    simp only [covA, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
      Formula.realize_inf, realize_tranF, realize_subF, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h x => let ⟨t, ht⟩ := h fun _ => x; ⟨t (), ht⟩,
      fun h i => let ⟨t, ht⟩ := h (i ()); ⟨fun _ => t, ht⟩⟩
  have hcompr : ∀ (k : ℕ) (φ : Lset.Formula (Fin k ⊕ Unit)), (X ⊨ comprA φ) ↔
      ∀ p : Fin k → X, ∃ x, ∀ y, m y x ↔ Sat (Dis m) φ (Sum.elim p fun _ => y) := by
    intro k φ
    simp only [comprA, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
      Formula.realize_iff, realize_memF, Formula.realize_relabel, Sum.elim_inl, Sum.elim_inr]
    have key : ∀ (p : Fin k → X) (a b : Unit → X),
        (Formula.Realize (disguise φ : Lset.Formula (Fin k ⊕ Unit))
          (Sum.elim (Sum.elim (Sum.elim (default : Empty → X) p) a) b ∘
            Sum.elim (fun i => .inl (.inl (.inr i))) (fun _ => .inr ()))) ↔
        Sat (Dis m) φ (Sum.elim p fun _ => b ()) := by
      intro p a b
      have := realize_disguise m φ (Sum.elim p fun _ => b ()) default
      refine Iff.trans (iff_of_eq ?_) this
      unfold Formula.Realize
      congr 1
      funext s; rcases s with i | u <;> rfl
    simp only [key]
    exact ⟨fun h p => let ⟨x, hx⟩ := h p; ⟨x (), fun y => hx fun _ => y⟩,
      fun h p => let ⟨x, hx⟩ := h p; ⟨fun _ => x, fun y => hx _⟩⟩
  have hind : ∀ (k : ℕ) (φ : Lset.Formula (Fin k ⊕ Unit)), (X ⊨ indA φ) ↔
      ∀ (p : Fin k → X) (x : X), Sat m φ (Sum.elim p fun _ => x) →
        (∀ u v, Sat m φ (Sum.elim p fun _ => u) → m v u → Sat m φ (Sum.elim p fun _ => v)) →
        ∀ z, Desc m z x → Sat m φ (Sum.elim p fun _ => z) := by
    intro k φ
    simp only [indA, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_inf, realize_memF, realize_descF, Formula.realize_relabel,
      Sum.elim_inl, Sum.elim_inr]
    have k1 : ∀ (p : Fin k → X) (a : Unit → X),
        (Sum.elim (Sum.elim (default : Empty → X) p) a ∘
          Sum.elim (fun i => .inl (.inr i)) (fun _ : Unit => .inr ())) =
          Sum.elim p fun _ : Unit => a () := by
      intro p a; funext s; rcases s with i | u <;> rfl
    have k2 : ∀ (β : Type) (j : β) (p : Fin k → X) (a : Unit → X) (b : β → X),
        (Sum.elim (Sum.elim (Sum.elim (default : Empty → X) p) a) b ∘
          Sum.elim (fun i => .inl (.inl (.inr i))) (fun _ : Unit => .inr j)) =
          Sum.elim p fun _ : Unit => b j := by
      intro β j p a b; funext s; rcases s with i | u <;> rfl
    simp only [k1, k2]
    constructor
    · intro h p x hx hs z hz
      exact h p (fun _ => x) ⟨hx, fun i hi => hs _ _ hi.1 hi.2⟩ (fun _ => z) hz
    · intro h p x hx z hz
      exact h p (x ()) hx.1 (fun u v hu hv => hx.2 ![u, v] ⟨hu, hv⟩) _ hz
  rw [Theory.model_iff]
  constructor
  · intro h
    refine ⟨hext.1 (h _ ?_), hcov.1 (h _ ?_), fun k φ => (hcompr k φ).1 (h _ ?_),
      fun k φ => (hind k φ).1 (h _ ?_)⟩
    · exact .inl (.inl (.inl rfl))
    · exact .inl (.inl (.inr rfl))
    · exact .inl (.inr ⟨k, φ, rfl⟩)
    · exact .inr ⟨k, φ, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩ σ (((rfl | rfl) | ⟨k, φ, rfl⟩) | ⟨k, φ, rfl⟩)
    · exact hext.2 h1
    · exact hcov.2 h2
    · exact (hcompr k φ).2 (h3 k φ)
    · exact (hind k φ).2 (h4 k φ)

end Realize
end DST
