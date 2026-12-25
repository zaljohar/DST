import DST.Interp
import DST.Internal

/-!
# Type theory inside models of DST

In every model of DST the interpretation of `Interp.lean` gives a model of type theory; with a
Dedekind infinite set (in the sense of `E`) type `0` can be taken to be the numbers.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace DST

section
variable {X : Type} {E : X → X → Prop}

/-- `S` is first-order definable from `E` with parameters. -/
def FDef (E : X → X → Prop) (S : Set X) : Prop :=
  ∃ (β : Type) (φ : Lset.Formula (Option β)) (p : β → X),
    ∀ y, y ∈ S ↔ Sat E φ fun o => o.elim y p

theorem FS.fdef {β : Type} {R : ∀ X : Type, (X → X → Prop) → (Option β → X) → Prop} (h : FS R)
    (p : β → X) : FDef E {y | R X E fun o => o.elim y p} :=
  let ⟨φ, h⟩ := h; ⟨β, φ, p, fun y => (h X E _).symm⟩

/-- The property of `E` used for the interpretation: disguised representation. -/
def Rp (E : X → X → Prop) : Prop := ∀ i (S : Set X), FDef E S → (∀ y ∈ S, W E (i + 1) y) →
  ∃ s, W E i s ∧ ∀ y, E y s ↔ y ∈ S

theorem w_mono : ∀ (i : ℕ) (y : X), W E (i + 1) y → W E i y
  | 0, _, _ => trivial
  | i + 1, _, ⟨z, h, h'⟩ => ⟨z, w_mono i z h, h'⟩
theorem w_anti {i j : ℕ} (h : i ≤ j) (y : X) : W E j y → W E i y := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun h => ih (w_mono _ _ h)

/-- Models of DST have the disguised representation property for their `E`. -/
theorem rp_of_models {m : X → X → Prop} (h : letI := strOf m; X ⊨ DST) : Rp (Dis m) := by
  classical
  have hC := comp_of_models h
  obtain ⟨V, hV⟩ := exists_vseq hC
  have hW : ∀ i y, W (Dis m) i y ↔ m y (V i) := by
    intro i
    induction i with
    | zero => exact fun y => ⟨fun _ => hV.zero y, fun _ => trivial⟩
    | succ i ih =>
      intro y
      constructor
      · rintro ⟨z, hz, hy⟩; exact hV.dis_mem hy ((ih z).1 hz)
      · intro hy; exact ⟨V i, (ih _).2 (hV.basic i).2.1, (hV.succ i y).1 hy⟩
  intro i S hS hSW
  have hE : EDef m S := by
    obtain ⟨β, φ, p, hφ⟩ := hS
    let F := φ.freeVarFinset
    let e := F.equivFin
    let g : F → Fin F.card ⊕ Unit := fun a => match a.1 with
      | none => .inr ()
      | some _ => .inl (e a)
    refine ⟨F.card, φ.restrictFreeVar g, fun i => ((e.symm i).1).elim (V 0) p, fun y => ?_⟩
    rw [hφ]
    letI := strOf (Dis m)
    refine (BoundedFormula.realize_restrictFreeVar (fun o : Option β => o.elim y p) ?_).symm
    rintro ⟨a, ha⟩
    cases a with
    | none => rfl
    | some b => simp [g]
  obtain ⟨s, h1, h2⟩ := hV.representation hC i S hE fun y hy => (hW _ y).1 (hSW y hy)
  exact ⟨s, (hW i s).2 h1, h2⟩

/-! ### The typed structure -/

variable (E) in
/-- `x` represents the set `s` of objects of the previous type. -/
def RepS (n j : ℕ) {T : Type} (r : X → T → Prop) (x : X) (s : Set T) : Prop :=
  W E (n - 1 - j) x ∧ (∀ y, E y x → ∃ t ∈ s, r y t) ∧ ∀ t ∈ s, ∀ y, r y t → E y x

variable (E) in
/-- The types, together with the representation relation. -/
def Lay (w : X) (n : ℕ) : ℕ → Σ T : Type, X → T → Prop
  | 0 => ⟨{x // E x w}, fun x t => x = t.1⟩
  | j + 1 => ⟨{s : Set (Lay w n j).1 // ∃ x, RepS E n j (Lay w n j).2 x s},
      fun x s => RepS E n j (Lay w n j).2 x s.1⟩

variable (E) in
/-- The typed structure defined in `(X, E)` from the parameters. -/
def NStr (w o f : X) (n : ℕ) : TStr where
  T := fun i => (Lay E w n i).1
  mem := fun {i} (t : (Lay E w n i).1) (s : (Lay E w n (i + 1)).1) => t ∈ s.1
  zero := fun t : {x // E x w} => t.1 = o
  succ := fun t u : {x // E x w} => App E f t.1 u.1

variable (w o f : X) (n : ℕ)

theorem lay_tot : ∀ i (t : (Lay E w n i).1), ∃ x, (Lay E w n i).2 x t
  | 0, t => ⟨t.1, rfl⟩
  | _ + 1, t => t.2

theorem lay_eq : ∀ i x x' t t', (Lay E w n i).2 x t → (Lay E w n i).2 x' t' →
    (t = t' ↔ Eqv E i x x')
  | 0, x, x', t, t', h, h' => by
    have h : x = t.1 := h
    have h' : x' = t'.1 := h'
    subst h; subst h'; exact Subtype.ext_iff
  | i + 1, x, x', s, s', h, h' => by
    have key : ∀ {x x' : X} {s s' : Set (Lay E w n i).1}, RepS E n i (Lay E w n i).2 x s →
        RepS E n i (Lay E w n i).2 x' s' → (∀ z, E z x → E z x') → s ⊆ s' := by
      intro x x' s s' h h' hz t ht
      obtain ⟨y, hy⟩ := lay_tot w n i t
      obtain ⟨t', ht', hy'⟩ := h'.2.1 y (hz y (h.2.2 t ht y hy))
      have : t = t' := (lay_eq i y y t t' hy hy').2 (by
        cases i with
        | zero => rfl
        | succ i => exact fun _ => Iff.rfl)
      exact this ▸ ht'
    constructor
    · rintro rfl z
      constructor
      · intro hz; obtain ⟨t, ht, hr⟩ := h.2.1 z hz; exact h'.2.2 t ht z hr
      · intro hz; obtain ⟨t, ht, hr⟩ := h'.2.1 z hz; exact h.2.2 t ht z hr
    · intro hz
      exact Subtype.ext (Set.Subset.antisymm (key h h' fun z => (hz z).1)
        (key h' h fun z => (hz z).2))

theorem lay_dom : ∀ i x, Ty E w n i x ↔ ∃ t, (Lay E w n i).2 x t
  | 0, x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨t, h⟩ => by
      have h : x = t.1 := h
      rw [h]; exact t.2⟩
  | i + 1, x => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have : RepS E n i (Lay E w n i).2 x {t | ∃ y, E y x ∧ (Lay E w n i).2 y t} := by
        refine ⟨h1, fun y hy => ?_, ?_⟩
        · obtain ⟨t, ht⟩ := (lay_dom i y).1 (h2 y hy)
          exact ⟨t, ⟨y, hy, ht⟩, ht⟩
        · rintro t ⟨y, hy, ht⟩ y' ht'
          exact h3 y y' ((lay_dom i y).2 ⟨t, ht⟩) ((lay_dom i y').2 ⟨t, ht'⟩)
            ((lay_eq w n i y y' t t ht ht').1 rfl) hy
      exact ⟨⟨_, x, this⟩, this⟩
    · rintro ⟨s, h1, h2, h3⟩
      refine ⟨h1, fun y hy => ?_, fun y y' hy hy' he hyx => ?_⟩
      · obtain ⟨t, -, ht⟩ := h2 y hy
        exact (lay_dom i y).2 ⟨t, ht⟩
      · obtain ⟨t, hts, ht⟩ := h2 y hyx
        obtain ⟨t', ht'⟩ := (lay_dom i y').1 hy'
        have : t = t' := (lay_eq w n i y y' t t' ht ht').2 he
        exact h3 t hts y' (this ▸ ht')

theorem nstr_corr : Corr E w o f n (NStr E w o f n) fun i => (Lay E w n i).2 where
  dom := fun i _ => lay_dom w n i
  tot := fun i _ => lay_tot w n i
  eq := fun i _ => lay_eq w n i
  mem := by
    rintro i - x y t (s : (Lay E w n (i + 1)).1) hx ⟨h1, h2, h3⟩
    refine ⟨fun h => h3 t h x hx, fun h => ?_⟩
    obtain ⟨t', ht', hx'⟩ := h2 x h
    have : t = t' := (lay_eq w n i x x t t' hx hx').2 (by
      cases i with
      | zero => rfl
      | succ i => exact fun _ => Iff.rfl)
    change t ∈ s.1
    exact this ▸ ht'
  zero := by
    rintro x (t : {x // E x w}) h
    have h : x = t.1 := h
    rw [h]; exact Iff.rfl
  succ := by
    rintro x y (t : {x // E x w}) (u : {x // E x w}) h h'
    have h : x = t.1 := h
    have h' : y = u.1 := h'
    rw [h, h']; exact Iff.rfl

theorem ty_w (hw : ∀ x, E x w → W E n x) : ∀ i ≤ n, ∀ x, Ty E w n i x → W E (n - i) x
  | 0, _, x, h => hw x h
  | i + 1, _, x, h => by
    have : n - (i + 1) = n - 1 - i := by omega
    rw [this]; exact h.1

theorem w_ty (hw : ∀ x, E x w → W E n x) : ∀ i ≤ n, ∀ x, Ty E w n i x → W E (n - i) x :=
  ty_w w n hw

/-- The interpretation gives a model of simple type theory. -/
theorem nstr_tst (hR : Rp E) (hw : ∀ x, E x w → W E n x) (hne : ∃ x, E x w) :
    (NStr E w o f n).IsTST n := by
  classical
  have R := nstr_corr (E := E) w o f n
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero => obtain ⟨x, hx⟩ := hne; exact ⟨(⟨x, hx⟩ : {x // E x w})⟩
    | succ i =>
      obtain ⟨s, h1, h2⟩ := hR (n - 1 - i) ∅
        ⟨Empty, ⊥, Empty.elim, fun y => by letI := strOf E; simp [Sat]⟩ (by simp)
      have : RepS E n i (Lay E w n i).2 s ∅ :=
        ⟨h1, fun y hy => absurd ((h2 y).1 hy) (by simp), by simp⟩
      exact ⟨(⟨∅, s, this⟩ : (Lay E w n (i + 1)).1)⟩
  · intro i _ a b h
    exact Subtype.ext (Set.ext h)
  · intro i hi φ hφ v
    choose rp hrp using lay_tot (E := E) w n
    let c : ∀ i, (NStr E w o f n).T i → X := fun i a => rp i a
    let v' : ℕ → ℕ → X := fun i k => rp i (v i k)
    have hsat : ∀ x t, (Lay E w n i).2 x t →
        (SatR E w o f n c φ (push (T := fun _ => X) i x v') ↔
          (NStr E w o f n).SatP φ (push i t v)) := by
      intro x t hx
      refine R.sat c _ (fun j _ a => hrp j a) φ hφ _ _ fun j hj k => ?_
      cases k with
      | zero =>
        by_cases e : i = j
        · subst e
          refine (congrArg₂ (Lay E w n i).2 (push_zero (T := fun _ => X) i x v')
            (push_zero (T := (NStr E w o f n).T) i t v)).mpr hx
        · simpa [push, e] using hrp j (v j 0)
      | succ k => exact hrp j (v j k)
    -- the set of representatives
    let S : Set X := {y | Ty E w n i y ∧ SatR E w o f n c φ (push (T := fun _ => X) i y v')}
    have hS : FDef E S := by
      let g : TV (NStr E w o f n).T → Option (TV (NStr E w o f n).T) := fun s => match s with
        | .inl (j, 0) => if i = j then none else some (.inl (j, 0))
        | .inl (j, k + 1) => some (.inl (j, k))
        | .inr s => some (.inr s)
      let p : TV (NStr E w o f n).T → X := fun s => match s with
        | .inl (j, k) => v' j k
        | .inr (.inl ⟨j, a⟩) => c j a
        | .inr (.inr 0) => w
        | .inr (.inr 1) => o
        | .inr (.inr 2) => f
      have h := ((FS.ty n i none (some (.inr (.inr 0)))).and ((fs_SatV n φ).sub g)).fdef
        (E := E) p
      obtain ⟨β, ψ, q, hψ⟩ := h
      refine ⟨β, ψ, q, fun y => Iff.trans ?_ (hψ y)⟩
      refine and_congr_right fun _ => ?_
      simp only [SatV]
      refine iff_of_eq ?_
      change SatR E w o f n c φ _ = SatR E w o f n c φ _
      congr 1
      funext j k
      cases k with
      | zero => by_cases h : i = j <;> simp [g, p, push, h]
      | succ k => rfl
    obtain ⟨s, h1, h2⟩ := hR (n - 1 - i) S hS fun y hy => by
      have := ty_w w n hw i (by omega) y hy.1
      have e : n - i = n - 1 - i + 1 := by omega
      rwa [e] at this
    let A : Set (Lay E w n i).1 := {t | (NStr E w o f n).SatP φ (push i t v)}
    have hA : RepS E n i (Lay E w n i).2 s A := by
      refine ⟨h1, fun y hy => ?_, fun t ht y hy => ?_⟩
      · obtain ⟨h3, h4⟩ := (h2 y).1 hy
        obtain ⟨t, ht⟩ := (lay_dom w n i y).1 h3
        exact ⟨t, (hsat y t ht).1 h4, ht⟩
      · exact (h2 y).2 ⟨(lay_dom w n i y).2 ⟨t, hy⟩, (hsat y t hy).2 ht⟩
    exact ⟨(⟨A, s, hA⟩ : (Lay E w n (i + 1)).1), fun x => Iff.rfl⟩

/-- With good parameters the numbers satisfy the Peano axioms. -/
theorem nstr_pt (hR : Rp E) (hn : 1 ≤ n) (hG : GoodP E n w o f) : (NStr E w o f n).IsPT n := by
  obtain ⟨hw, -, -, hdom, htot, hfun, hinj, ⟨ho, hno⟩, hind⟩ := hG
  refine ⟨nstr_tst w o f n hR hw ⟨o, ho⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(⟨o, ho⟩ : {x // E x w}), fun (x : {x // E x w}) =>
      (Subtype.ext_iff (a1 := x) (a2 := ⟨o, ho⟩)).symm⟩
  · rintro (x : {x // E x w})
    obtain ⟨y, hy⟩ := htot x.1 x.2
    refine ⟨(⟨y, (hdom _ _ hy).2⟩ : {x // E x w}), fun (z : {x // E x w}) => ⟨fun h => ?_, ?_⟩⟩
    · exact Subtype.ext (hfun _ _ _ h hy)
    · rintro rfl; exact hy
  · intro (x : {x // E x w}) (x' : {x // E x w}) (y : {x // E x w}) h h'
    exact Subtype.ext (hinj _ _ _ h h')
  · intro (x : {x // E x w}) (y : {x // E x w}) h h'
    have h : y.1 = o := h
    have h' : App E f x.1 y.1 := h'
    exact hno x.1 (h ▸ h')
  · intro (a : (Lay E w n 1).1) h0 hs (x : {x // E x w})
    obtain ⟨s, h1, h2, h3⟩ := a.2
    have hin : ∀ y : {x // E x w}, y ∈ a.1 ↔ E y.1 s := by
      intro y
      refine ⟨fun h => h3 y h y.1 rfl, fun h => ?_⟩
      obtain ⟨t, ht, he⟩ := h2 y.1 h
      have : y = t := Subtype.ext he
      exact this ▸ ht
    refine (hin x).2 (hind s ((hin ⟨o, ho⟩).1 (h0 (⟨o, ho⟩ : {x // E x w}) rfl)) ?_ x.1 x.2)
    intro u v hu huv
    obtain ⟨hu', hv'⟩ := hdom u v huv
    exact (hin ⟨v, hv'⟩).1 (hs (⟨u, hu'⟩ : {x // E x w}) (⟨v, hv'⟩ : {x // E x w})
      ((hin ⟨u, hu'⟩).2 hu) huv)

/-! ### Good parameters from a Dedekind infinite set -/

theorem exists_good_params (hR : Rp E) (k : ℕ) : InfAt E k ↔ ∃ w o f, GoodP E (k + 3) w o f := by
  constructor
  · rintro ⟨a, f, ⟨ha, hf⟩, hcode, hdom, htot, hfun, hinj, o, ho, hno⟩
    let Num : X → Prop := fun x => E x a ∧
      ∀ s, E o s → (∀ u v, E u s → App E f u v → E v s) → E x s
    have num_o : Num o := ⟨ho, fun s h _ => h⟩
    have num_s : ∀ {u v}, Num u → App E f u v → Num v := fun {u v} hu huv =>
      ⟨(hdom u v huv).2, fun s h h' => h' u v (hu.2 s h h') huv⟩
    have hW : ∀ x, E x a → W E (k + 3) x := by
      intro x hx
      obtain ⟨y, p, hp, ⟨u, hu, hu'⟩, -⟩ := htot x hx
      exact ⟨u, ⟨p, ⟨f, hf, hp⟩, hu⟩, (hu' x).2 (.inl rfl)⟩
    obtain ⟨w, hw, hw'⟩ := hR (k + 2) {x | Num x} (by
      have : FS (α := Option (Fin 3)) fun X m v => m (v none) (v (some 0)) ∧
          ∀ s, m (v (some 1)) s → (∀ x y, m x s → App m (v (some 2)) x y → m y s) →
            m (v none) s := by fs'
      exact this.fdef ![a, o, f]) fun y hy => hW y hy.1
    obtain ⟨f', hf', hf''⟩ := hR k {p | E p f ∧ ∃ x y, Codes E p x y ∧ E x w} (by
      have : FS (α := Option (Fin 2)) fun X m v => m (v none) (v (some 0)) ∧
          ∃ x y, Codes m (v none) x y ∧ m x (v (some 1)) := by fs'
      exact this.fdef ![f, w]) fun y hy => ⟨f, hf, hy.1⟩
    have happ : ∀ x y, App E f' x y ↔ App E f x y ∧ Num x := by
      intro x y
      constructor
      · rintro ⟨p, hp, hc⟩
        obtain ⟨h1, x', y', h2, h3⟩ := (hf'' p).1 hp
        obtain ⟨rfl, rfl⟩ := codes_unique hc h2
        exact ⟨⟨p, h1, hc⟩, (hw' _).1 h3⟩
      · rintro ⟨⟨p, hp, hc⟩, hx⟩
        exact ⟨p, (hf'' p).2 ⟨hp, x, y, hc, (hw' x).2 hx⟩, hc⟩
    refine ⟨w, o, f', fun x hx => hW x ((hw' x).1 hx).1, ⟨w_anti (by omega) w hw, hf'⟩,
      fun p hp => hcode p ((hf'' p).1 hp).1, fun x y h => ?_, fun x hx => ?_, fun x y y' h h' => ?_,
      fun x x' y h h' => ?_, ⟨(hw' o).2 num_o, fun x h => hno x ((happ _ _).1 h).1⟩,
      fun s hs hcl x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := (happ x y).1 h
      exact ⟨(hw' x).2 h2, (hw' y).2 (num_s h2 h1)⟩
    · have hx := (hw' x).1 hx
      obtain ⟨y, hy⟩ := htot x hx.1
      exact ⟨y, (happ x y).2 ⟨hy, hx⟩⟩
    · exact hfun x y y' ((happ _ _).1 h).1 ((happ _ _).1 h').1
    · exact hinj x x' y ((happ _ _).1 h).1 ((happ _ _).1 h').1
    · -- induction: intersect with the numbers
      obtain ⟨s', -, hs'⟩ := hR (k + 2) {y | E y w ∧ E y s} (by
        have : FS (α := Option (Fin 2)) fun X m v => m (v none) (v (some 0)) ∧
            m (v none) (v (some 1)) := by fs'
        exact this.fdef ![w, s]) fun y hy => hW y ((hw' y).1 hy.1).1
      have := ((hw' x).1 hx).2 s' ((hs' o).2 ⟨(hw' o).2 num_o, hs⟩) fun u v hu huv => by
        obtain ⟨h1, h2⟩ := (hs' u).1 hu
        have h3 := (hw' u).1 h1
        exact (hs' v).2 ⟨(hw' v).2 (num_s h3 huv), hcl u v h2 ((happ u v).2 ⟨huv, h3⟩)⟩
      exact ((hs' x).1 this).2
  · rintro ⟨w, o, f, -, h1, h2, h3, h4, h5, h6, h7, -⟩
    exact ⟨w, f, h1, h2, h3, h4, h5, h6, o, h7⟩

/-- **Soundness of the interpretation.** If `(X, E)` satisfies the translation of `σ`, then `σ`
holds in some model of type theory with Peano numbers and `n` further types. -/
theorem tau_sound (hR : Rp E) (hn : 1 ≤ n) (σ : TF fun _ => Empty) (hσ : σ.Bd n)
    (h : Tau E n σ) : ∃ M : TStr, M.IsPT n ∧
      ∃ d : ∀ i, M.T i, M.Sat (fun _ e => e.elim) σ fun i _ => d i := by
  obtain ⟨w, o, f, hG, hd⟩ := h
  have hP := nstr_pt w o f n hR hn hG
  exact ⟨_, hP, ((nstr_corr w o f n).tau hP.ne σ hσ).1 hd⟩
end
end DST
