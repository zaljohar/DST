import DST.Stage
import DST.Lower

/-!
# Models of DST from models of higher-order arithmetic

From any model `M` of `IsPT n`, `n ≥ 3`, we obtain a model of DST in which the interpretation
satisfies the same sentences as `M`. Together with `Lower.lean` this says that DST with a
Dedekind infinite set is, sentence by sentence, as strong as fourth-order arithmetic.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace DST
open TStr

section Approx
variable {M : TStr} {n r : ℕ} {A : Pre} {c : A.Y → M.T n} {num : M.T 0 → A.Y}

/-- `y E x` in the raw hierarchy. -/
abbrev Pre.E (A : Pre) (y x : A.Y) : Prop := y ∈ A.ext x

/-- The data produced by `exists_stage` for `j = n`. -/
structure Top (H : M.IsPT n) (r : ℕ) (A : Pre) (c : A.Y → M.T n) (num : M.T 0 → A.Y) : Prop where
  cod : Cod n A c
  ok : A.OK r (r + n + 1) (DS n c)
  d : DF n fun t => c (num t)
  inj : Function.Injective num
  lev : ∀ t, A.lev (num t) = r

namespace Top
variable {H : M.IsPT n} (K : Top H r A c num)
include K

theorem ex {S : Set A.Y} (hS : DS n c S) (i : ℕ) (hi : i ≤ r + n) (h : ∀ y ∈ S, A.lev y < i) :
    ∃ x, A.lev x = i ∧ ∀ y, A.E y x ↔ y ∈ S := by
  obtain ⟨x, ⟨h1, -, h2⟩, -⟩ := K.ok.zer i (by omega) S hS h
  exact ⟨x, h1, fun y => by unfold Pre.E; rw [h2]⟩

theorem ds_pair (a b : A.Y) : DS n c {y | y = a ∨ y = b} := by
  intro f hf
  refine ((TD.eq le_rfl hf (Tt.const (c a))).or (TD.eq le_rfl hf (Tt.const (c b)))).congr
    fun v => ?_
  constructor
  · rintro (h | h)
    · exact ⟨a, .inl rfl, h.symm⟩
    · exact ⟨b, .inr rfl, h.symm⟩
  · rintro ⟨_, rfl | rfl, h⟩
    · exact .inl h.symm
    · exact .inr h.symm

theorem w_iff : ∀ d ≤ n, ∀ x, W A.E d x ↔ A.lev x + d ≤ r + n
  | 0, _, x => ⟨fun _ => Nat.lt_succ_iff.1 (K.ok.lev_lt x), fun _ => trivial⟩
  | d + 1, hd, x => by
    constructor
    · rintro ⟨z, hz, hx⟩
      have h1 := (w_iff d (by omega) z).1 hz
      have h2 := K.ok.ext_lt z x hx
      omega
    · intro h
      obtain ⟨z, h1, h2⟩ := K.ex (K.ds_pair x x) (A.lev x + 1) (by omega)
        (by rintro y (rfl | rfl) <;> omega)
      exact ⟨z, (w_iff d (by omega) z).2 (by omega), (h2 x).2 (.inl rfl)⟩

theorem dW (d : ℕ) : D1 n fun t => ∃ x, W A.E d x ∧ c x = t := by
  induction d with
  | zero =>
    intro f hf
    exact (K.cod.rng f hf).congr fun v => ⟨fun ⟨x, h⟩ => ⟨x, trivial, h⟩, fun ⟨x, _, h⟩ => ⟨x, h⟩⟩
  | succ d ih =>
    intro f hf
    refine (TD.ex le_rfl (Q := fun v u => (∃ z, W A.E d z ∧ c z = u) ∧ Re A c (f v) u)
      ((ih _ (Tt.var _ _)).and (K.cod.e _ _ hf.sh (Tt.var _ _)))).congr fun v => ?_
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, y, x, h1, h2, h3⟩
      exact ⟨y, ⟨z, hz, K.cod.inj h2 ▸ h3⟩, h1⟩
    · rintro ⟨y, ⟨z, hz, h⟩, h1⟩
      exact ⟨c z, ⟨z, hz, rfl⟩, y, z, h1, rfl, h⟩

variable (A num) in
omit K in
/-- `x` represents the object `t` of type `j` in the interpretation of depth `k`. -/
def rho (k : ℕ) : ∀ j, A.Y → M.T j → Prop
  | 0, x, t => x = num t
  | j + 1, x, a => W A.E (k - 1 - j) x ∧ ∀ y, A.E y x ↔ ∃ t, M.mem t a ∧ rho k j y t

theorem re_iff (y x : A.Y) : Re A c (c y) (c x) ↔ A.E y x :=
  ⟨fun ⟨_, _, h1, h2, h3⟩ => K.cod.inj h1 ▸ K.cod.inj h2 ▸ h3, fun h => ⟨_, _, rfl, rfl, h⟩⟩

theorem drho (k : ℕ) (hk : k ≤ n) : ∀ j ≤ k, D2 n fun u t => ∃ x, c x = u ∧ rho A num k j x t
  | 0, _ => fun f g hf hg => (K.d g f hg hf).congr fun v =>
      ⟨fun h => ⟨_, h, rfl⟩, fun ⟨x, h, h'⟩ => by rw [← h, h']⟩
  | j + 1, hj => by
    intro f g hf hg
    refine ((K.dW (k - 1 - j) f hf).and (TD.all le_rfl (Q := fun v u' => Re A c u' (f v) ↔
      ∃ t, M.mem t (g v) ∧ ∃ y, c y = u' ∧ rho A num k j y t)
      ((K.cod.e _ _ (Tt.var _ _) hf.sh).iff (TD.ex (i := j) (by omega)
        (Q := fun v t => M.mem t (g fun j k => v j (k + 1)) ∧ ∃ y, c y = v n 0 ∧ rho A num k j y t)
        ((TD.mem (by omega) (Tt.var _ _) hg.sh.sh).and
          (drho k hk j (by omega) _ _ (Tt.var n 0).sh (Tt.var _ _))))))).congr fun v => ?_
    constructor
    · rintro ⟨⟨x, hx, h⟩, h'⟩
      refine ⟨x, h, hx, fun y => ?_⟩
      rw [← K.re_iff, h, h']
      exact exists_congr fun t => and_congr_right fun _ =>
        ⟨fun ⟨y', h1, h2⟩ => K.cod.inj h1 ▸ h2, fun h => ⟨y, rfl, h⟩⟩
    · rintro ⟨x, h, hx, h'⟩
      refine ⟨⟨x, hx, h⟩, fun u' => ?_⟩
      rw [← h]
      constructor
      · rintro ⟨y, x', h1, h2, h3⟩
        obtain ⟨t, ht, ht'⟩ := (h' y).1 (K.cod.inj h2 ▸ h3)
        exact ⟨t, ht, y, h1, ht'⟩
      · rintro ⟨t, ht, y, rfl, h1⟩
        exact (K.re_iff _ _).2 ((h' y).2 ⟨t, ht, h1⟩)

theorem rho_w (k : ℕ) (hk : k ≤ n) : ∀ j ≤ k, ∀ x (t : M.T j), rho A num k j x t →
    W A.E (k - j) x
  | 0, _, x, t, h => by
    have h : x = num t := h
    rw [h, K.w_iff _ (by omega), K.lev]; omega
  | j + 1, hj, x, t, h => by
    have : k - (j + 1) = k - 1 - j := by omega
    rw [this]; exact h.1

theorem rho_tot (k : ℕ) (hk : k ≤ n) : ∀ j ≤ k, ∀ t, ∃ x, rho A num k j x t
  | 0, _, t => ⟨num t, rfl⟩
  | j + 1, hj, a => by
    have hS : DS n c {y | ∃ t, M.mem t a ∧ rho A num k j y t} := by
      intro f hf
      refine (TD.ex (i := j) (by omega)
        (Q := fun v t => M.mem t a ∧ ∃ y, c y = f v ∧ rho A num k j y t)
        ((TD.mem (by omega) (Tt.var _ _) (Tt.const a)).and
          (K.drho k hk j (by omega) _ _ hf.sh (Tt.var _ _)))).congr fun v => ?_
      constructor
      · rintro ⟨t, h1, y, h2, h3⟩; exact ⟨y, ⟨t, h1, h3⟩, h2⟩
      · rintro ⟨y, ⟨t, h1, h3⟩, h2⟩; exact ⟨t, h1, y, h2, h3⟩
    obtain ⟨x, h1, h2⟩ := K.ex hS (r + n - (k - 1 - j)) (by omega) (by
      rintro y ⟨t, -, h⟩
      have := (K.w_iff _ (by omega) y).1 (K.rho_w k hk j (by omega) y t h)
      omega)
    exact ⟨x, (K.w_iff _ (by omega) x).2 (by omega), h2⟩

theorem rho_eq (k : ℕ) (hk : k ≤ n) : ∀ j ≤ k, ∀ x x' (t t' : M.T j), rho A num k j x t →
    rho A num k j x' t' → (t = t' ↔ Eqv A.E j x x')
  | 0, _, x, x', t, t', h, h' => by
    have h : x = num t := h
    have h' : x' = num t' := h'
    subst h; subst h'
    exact K.inj.eq_iff.symm
  | j + 1, hj, x, x', a, a', h, h' => by
    have key : ∀ {x x' : A.Y} {a a' : M.T (j + 1)}, rho A num k (j + 1) x a →
        rho A num k (j + 1) x' a' → (∀ z, A.E z x → A.E z x') → ∀ t, M.mem t a → M.mem t a' := by
      intro x x' a a' h h' hz t ht
      obtain ⟨y, hy⟩ := K.rho_tot k hk j (by omega) t
      obtain ⟨t', ht', hy'⟩ := (h'.2 y).1 (hz y ((h.2 y).2 ⟨t, ht, hy⟩))
      have : t = t' := (rho_eq k hk j (by omega) y y t t' hy hy').2 (by
        cases j with
        | zero => rfl
        | succ j => exact fun _ => Iff.rfl)
      exact this ▸ ht'
    constructor
    · rintro rfl z
      exact (h.2 z).trans (h'.2 z).symm
    · intro hz
      exact H.ext j (by omega) _ _ fun t =>
        ⟨key h h' (fun z => (hz z).1) t, key h' h (fun z => (hz z).2) t⟩

/-! #### The parameters -/

omit K in
theorem isPr_iff (hc : Cod n A c) (u a b : A.Y) :
    IsPr (Re A c) (c u) (c a) (c b) ↔ IsPr A.E u a b := by
  constructor
  · intro h z
    have := h (c z)
    rw [hc.inj.eq_iff, hc.inj.eq_iff] at this
    refine Iff.trans ?_ this
    exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨_, _, h1, h2, h3⟩ => hc.inj h1 ▸ hc.inj h2 ▸ h3⟩
  · intro h z
    constructor
    · rintro ⟨y, x, rfl, h2, h3⟩
      rcases (h y).1 (hc.inj h2 ▸ h3) with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨_, _, rfl, rfl, (h a).2 (.inl rfl)⟩
      · exact ⟨_, _, rfl, rfl, (h b).2 (.inr rfl)⟩

theorem codes_iff (p a b : A.Y) : Codes (Re A c) (c p) (c a) (c b) ↔ Codes A.E p a b := by
  have h1 : ∀ x y, (∃ u, Re A c u (c p) ∧ IsPr (Re A c) u (c x) (c y)) ↔
      ∃ u, A.E u p ∧ IsPr A.E u x y := by
    intro x y
    constructor
    · rintro ⟨_, ⟨u, p', rfl, h, h'⟩, h2⟩
      exact ⟨u, K.cod.inj h ▸ h', (isPr_iff K.cod _ _ _).1 h2⟩
    · rintro ⟨u, h, h2⟩
      exact ⟨c u, (K.re_iff _ _).2 h, (isPr_iff K.cod _ _ _).2 h2⟩
  unfold Codes
  rw [h1, h1]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h u hu
    simpa only [isPr_iff K.cod] using h (c u) ((K.re_iff _ _).2 hu)
  · rintro h _ ⟨u, p', rfl, h', h2⟩
    simpa only [isPr_iff K.cod] using h u (K.cod.inj h' ▸ h2)

theorem dcodes {f g h : M.Val → M.T n} (hf : Tt f) (hg : Tt g) (hh : Tt h) :
    TD n fun v => Codes (Re A c) (f v) (g v) (h v) := by
  have dR : ∀ {f g}, Tt f → Tt g → TD (M := M) n fun v => Re A c (f v) (g v) :=
    fun hf hg => K.cod.e _ _ hf hg
  unfold Codes IsPr
  repeat' first
    | assumption
    | tt
    | apply dR | apply TD.eq
    | apply TD.and | apply TD.or | apply TD.iff | apply TD.imp
    | apply TD.ex | apply TD.all | exact le_rfl

theorem ex_pr (a b : A.Y) (i : ℕ) (hi : i ≤ r + n) (ha : A.lev a < i) (hb : A.lev b < i) :
    ∃ u, A.lev u = i ∧ IsPr A.E u a b :=
  K.ex (K.ds_pair a b) i hi (by rintro y (rfl | rfl) <;> assumption)

/-- The parameters for the interpretation. -/
theorem good (hn : 3 ≤ n) (k : ℕ) (hk : k ≤ n) (h3 : 3 ≤ k) : ∃ w f,
    GoodP A.E k w (num H.z) f ∧ (∀ x, A.E x w ↔ ∃ t, x = num t) ∧
      ∀ t u, App A.E f (num t) (num u) ↔ M.succ t u := by
  obtain ⟨w, hw, hw'⟩ := K.ex (S := {x | ∃ t, x = num t}) (by
    intro f hf
    refine (TD.ex (i := 0) (by omega) (Q := fun v t => c (num t) = f v)
      (K.d _ _ (Tt.var _ _) hf.sh)).congr fun v => ?_
    exact ⟨fun ⟨t, h⟩ => ⟨_, ⟨t, rfl⟩, h⟩, fun ⟨_, ⟨t, rfl⟩, h⟩ => ⟨t, h⟩⟩) (r + 1) (by omega)
    (by rintro _ ⟨t, rfl⟩; rw [K.lev]; omega)
  obtain ⟨f, hf, hf'⟩ := K.ex
    (S := {p | W A.E (n - 2) p ∧ ∃ t u, M.succ t u ∧ Codes A.E p (num t) (num u)}) (by
    intro f hf
    refine ((K.dW (n - 2) f hf).and (TD.ex (i := 0) (by omega) (Q := fun v t => ∃ u, M.succ t u ∧
      ∃ a, c (num t) = a ∧ ∃ b, c (num u) = b ∧ Codes (Re A c) (f v) a b)
      (TD.ex (i := 0) (by omega) (Q := fun v u => M.succ (v 0 0) u ∧
      ∃ a, c (num (v 0 0)) = a ∧ ∃ b, c (num u) = b ∧
        Codes (Re A c) (f fun j k => v j (k + 1)) a b)
      ((TD.succ (Tt.var 0 1) (Tt.var _ _)).and
      (TD.ex (i := n) le_rfl (Q := fun v a => c (num (v 0 1)) = a ∧ ∃ b, c (num (v 0 0)) = b ∧
        Codes (Re A c) (f fun j k => v j (k + 2)) a b)
      ((K.d _ _ (Tt.var 0 2) (Tt.var _ _)).and
      (TD.ex (i := n) le_rfl (Q := fun v b => c (num (v 0 1)) = b ∧
        Codes (Re A c) (f fun j k => v j (k + 3)) (v n 0) b)
      ((K.d _ _ (Tt.var 0 2) (Tt.var _ _)).and
        (K.dcodes hf.sh4 (Tt.var n 1) (Tt.var n 0)))))))))).congr fun v => ?_
    constructor
    · rintro ⟨⟨p, hp, h⟩, t, u, h1, _, rfl, _, rfl, h2⟩
      rw [← h, K.codes_iff] at h2
      exact ⟨p, ⟨hp, t, u, h1, h2⟩, h⟩
    · rintro ⟨p, ⟨hp, t, u, h1, h2⟩, h⟩
      refine ⟨⟨p, hp, h⟩, t, u, h1, _, rfl, _, rfl, ?_⟩
      rw [← h, K.codes_iff]; exact h2) (r + 3) (by omega)
    (by
      rintro p ⟨hp, -⟩
      have := (K.w_iff _ (by omega) p).1 hp
      omega)
  have happ : ∀ x y, App A.E f x y ↔ ∃ t u, x = num t ∧ y = num u ∧ M.succ t u := by
    intro x y
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨-, t, u, h1, h2⟩ := (hf' p).1 hp
      obtain ⟨rfl, rfl⟩ := codes_unique h h2
      exact ⟨t, u, rfl, rfl, h1⟩
    · rintro ⟨t, u, rfl, rfl, h⟩
      obtain ⟨a, ha, ha'⟩ := K.ex_pr (num t) (num t) (r + 1) (by omega)
        (by rw [K.lev]; omega) (by rw [K.lev]; omega)
      obtain ⟨b, hb, hb'⟩ := K.ex_pr (num t) (num u) (r + 1) (by omega)
        (by rw [K.lev]; omega) (by rw [K.lev]; omega)
      obtain ⟨p, hp, hp'⟩ := K.ex_pr a b (r + 2) (by omega) (by omega) (by omega)
      have hcode : Codes A.E p (num t) (num u) :=
        ⟨⟨a, (hp' a).2 (.inl rfl), ha'⟩, ⟨b, (hp' b).2 (.inr rfl), hb'⟩, fun z hz => by
          rcases (hp' z).1 hz with rfl | rfl
          · exact .inl ha'
          · exact .inr hb'⟩
      exact ⟨p, (hf' p).2 ⟨(K.w_iff _ (by omega) p).2 (by omega), t, u, h, hcode⟩, hcode⟩
  refine ⟨w, f, ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, hw', fun t u => ?_⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := (hw' x).1 hx
    exact (K.w_iff _ hk _).2 (by rw [K.lev]; omega)
  · exact (K.w_iff _ (by omega) _).2 (by omega)
  · exact (K.w_iff _ (by omega) _).2 (by omega)
  · intro p hp
    obtain ⟨-, t, u, -, h⟩ := (hf' p).1 hp
    exact ⟨_, _, h⟩
  · intro x y h
    obtain ⟨t, u, rfl, rfl, -⟩ := (happ x y).1 h
    exact ⟨(hw' _).2 ⟨t, rfl⟩, (hw' _).2 ⟨u, rfl⟩⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := (hw' x).1 hx
    exact ⟨num (H.s t), (happ _ _).2 ⟨t, _, rfl, rfl, (H.succ_iff _ _).2 rfl⟩⟩
  · intro x y y' h h'
    obtain ⟨t, u, rfl, rfl, h1⟩ := (happ _ _).1 h
    obtain ⟨t', u', e, rfl, h2⟩ := (happ _ _).1 h'
    rw [H.succ_iff] at h1 h2
    rw [h1, h2, K.inj e]
  · intro x x' y h h'
    obtain ⟨t, u, rfl, rfl, h1⟩ := (happ _ _).1 h
    obtain ⟨t', u', rfl, e, h2⟩ := (happ _ _).1 h'
    rw [H.succ_inj t t' u h1 (K.inj e ▸ h2)]
  · exact (hw' _).2 ⟨_, rfl⟩
  · intro x h
    obtain ⟨t, u, -, e, h1⟩ := (happ _ _).1 h
    exact H.succ_ne t u ((H.zero_iff _).2 (K.inj e).symm) h1
  · intro s h0 hs x hx
    obtain ⟨t, rfl⟩ := (hw' x).1 hx
    refine H.induct (by omega) (R := fun t => A.E (num t) s) ?_ h0
      (fun t ht => hs _ _ ht ((happ _ _).2 ⟨t, _, rfl, rfl, (H.succ_iff _ _).2 rfl⟩)) t
    intro f hf
    refine (TD.ex (i := n) le_rfl (Q := fun v a => c (num (f v)) = a ∧ Re A c a (c s))
      ((K.d _ _ hf.sh (Tt.var _ _)).and (K.cod.e _ _ (Tt.var _ _) (Tt.const _)))).congr fun v => ?_
    exact ⟨fun ⟨_, h1, h2⟩ => (K.re_iff _ _).1 (h1 ▸ h2), fun h => ⟨_, rfl, (K.re_iff _ _).2 h⟩⟩
  · rw [happ]
    exact ⟨fun ⟨t', u', e, e', h⟩ => K.inj e ▸ K.inj e' ▸ h, fun h => ⟨t, u, rfl, rfl, h⟩⟩

/-- The interpretation inside the raw hierarchy gives back the types of `M`. -/
theorem corr (k : ℕ) (hk : k ≤ n) {w f : A.Y} (hw : ∀ x, A.E x w ↔ ∃ t, x = num t)
    (hf : ∀ t u, App A.E f (num t) (num u) ↔ M.succ t u) :
    Corr A.E w (num H.z) f k M (rho A num k) where
  dom := by
    intro j
    induction j with
    | zero => exact fun _ x => hw x
    | succ j ih =>
      intro hj x
      have ih := ih (by omega)
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨a, ha⟩ := H.sep (i := j) (by omega)
          (R := fun t => ∃ u, Re A c u (c x) ∧ ∃ y, c y = u ∧ rho A num k j y t) (fun f hf =>
          TD.ex (i := n) le_rfl (Q := fun v u => Re A c u (c x) ∧ ∃ y, c y = u ∧ rho A num k j y (f v))
            ((K.cod.e _ _ (Tt.var _ _) (Tt.const _)).and
              (K.drho k hk j (by omega) _ _ (Tt.var _ _) hf.sh)))
        have ha' : ∀ t, M.mem t a ↔ ∃ y, A.E y x ∧ rho A num k j y t := fun t => (ha t).trans
          ⟨fun ⟨u, h, y, e, h'⟩ => ⟨y, (K.re_iff _ _).1 (e ▸ h), h'⟩,
            fun ⟨y, h, h'⟩ => ⟨c y, (K.re_iff _ _).2 h, y, rfl, h'⟩⟩
        refine ⟨a, h1, fun y => ⟨fun hy => ?_, ?_⟩⟩
        · obtain ⟨t, ht⟩ := (ih y).1 (h2 y hy)
          exact ⟨t, (ha' t).2 ⟨y, hy, ht⟩, ht⟩
        · rintro ⟨t, ht, hy⟩
          obtain ⟨y', hy', ht'⟩ := (ha' t).1 ht
          exact h3 y' y ((ih y').2 ⟨t, ht'⟩) ((ih y).2 ⟨t, hy⟩)
            ((K.rho_eq k hk j (by omega) y' y t t ht' hy).1 rfl) hy'
      · rintro ⟨a, h1, h2⟩
        refine ⟨h1, fun y hy => ?_, fun y y' hy hy' he hyx => ?_⟩
        · obtain ⟨t, -, ht⟩ := (h2 y).1 hy
          exact (ih y).2 ⟨t, ht⟩
        · obtain ⟨t, hta, ht⟩ := (h2 y).1 hyx
          obtain ⟨t', ht'⟩ := (ih y').1 hy'
          have : t = t' := (K.rho_eq k hk j (by omega) y y' t t' ht ht').2 he
          exact (h2 y').2 ⟨t, hta, this ▸ ht'⟩
  tot := K.rho_tot k hk
  eq := K.rho_eq k hk
  mem := by
    intro i hi x y t a hx hy
    refine ⟨fun h => (hy.2 x).2 ⟨t, h, hx⟩, fun h => ?_⟩
    obtain ⟨t', h1, h2⟩ := (hy.2 x).1 h
    have : t = t' := (K.rho_eq k hk i (by omega) x x t t' hx h2).2 (by
      cases i with
      | zero => rfl
      | succ i => exact fun _ => Iff.rfl)
    exact this ▸ h1
  zero := by
    intro x t h
    have h : x = num t := h
    rw [h, K.inj.eq_iff, H.zero_iff]
  succ := by
    intro x y t u h h'
    have h : x = num t := h
    have h' : y = num u := h'
    rw [h, h', hf]

theorem tau (hn : 3 ≤ n) (σ : TF fun _ => Empty)
    (hσ : ∃ d : ∀ i, M.T i, M.Sat (fun _ e => e.elim) σ fun i _ => d i)
    (k : ℕ) (hk : k ≤ n) (h3 : 3 ≤ k) (hb : σ.Bd k) : Tau A.E k σ := by
  obtain ⟨w, f, hG, h1, h2⟩ := K.good hn k hk h3
  exact ⟨w, _, f, hG, ((K.corr k hk h1 h2).tau H.ne σ hb).2 hσ⟩
end Top
end Approx

/-! ### Transfer -/

theorem FS.fu {α : Type} {R : ∀ X : Type, (X → X → Prop) → (α → X) → Prop} (h : FS R) :
    FU fun M _ v => R M (E0 (M := M)) v := by
  have term : ∀ {β : Type} (t : Lset.Term β), ∃ t' : Lh.Term β, ∀ (M : Type) [Lh.Structure M]
      (v : β → M), t'.realize v = (letI := strOf (E0 (M := M)); t.realize v) := by
    intro β t
    cases t with
    | var a => exact ⟨Term.var a, fun M _ v => rfl⟩
    | func f _ => exact Empty.elim f
  have key : ∀ {k : ℕ} (ψ : Lset.BoundedFormula α k), ∃ ψ' : Lh.BoundedFormula α k,
      ∀ (M : Type) [Lh.Structure M] (v : α → M) (xs : Fin k → M),
        ψ'.Realize v xs ↔ (letI := strOf (E0 (M := M)); ψ.Realize v xs) := by
    intro k ψ
    induction ψ with
    | falsum => exact ⟨⊥, fun _ _ _ _ => Iff.rfl⟩
    | equal t s =>
      obtain ⟨t', ht⟩ := term t
      obtain ⟨s', hs⟩ := term s
      refine ⟨t'.bdEqual s', fun M _ v xs => ?_⟩
      rw [BoundedFormula.realize_bdEqual, ht, hs]
      exact Iff.rfl
    | rel R ts =>
      choose f hf using fun i => term (ts i)
      cases R with
      | mem =>
        refine ⟨Relations.boundedFormula₂ (L := Lh) HRel.e (f 0) (f 1), fun M _ v xs => ?_⟩
        refine BoundedFormula.realize_rel₂.trans ?_
        rw [hf, hf]
        exact Iff.rfl
    | imp φ ψ ih1 ih2 =>
      obtain ⟨φ', h1⟩ := ih1
      obtain ⟨ψ', h2⟩ := ih2
      exact ⟨φ'.imp ψ', fun M _ v xs => imp_congr (h1 M v xs) (h2 M v xs)⟩
    | all φ ih =>
      obtain ⟨φ', h⟩ := ih
      exact ⟨φ'.all, fun M _ v xs => forall_congr' fun x => h M v _⟩
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', h⟩ := key φ
  exact ⟨φ', fun M _ v => (h M v default).trans (hφ M _ v)⟩

/-- **From typed structures to DST.** If `M` is a model of type theory with Peano numbers and
`n ≥ 3` further types, there is a model of DST in which the translation `Tau k σ` holds for all
`σ` true in `M` and all `k` with `3 ≤ k ≤ n` that bound the types of `σ`. -/
theorem exists_dst_model {M : TStr} {n : ℕ} (H : M.IsPT n) (hn : 3 ≤ n) :
    ∃ (X : Type) (m : X → X → Prop), Nonempty X ∧ (letI := strOf m; X ⊨ DST) ∧
      ∀ (σ : TF fun _ => Empty) (k : ℕ), 3 ≤ k → k ≤ n → σ.Bd k →
        (∃ d : ∀ i, M.T i, M.Sat (fun _ e => e.elim) σ fun i _ => d i) → Tau (Dis m) k σ := by
  have := fun r => exists_stage H (by omega) r n le_rfl
  choose A c num hc hO hd hi hl he using this
  have K : ∀ r, Top H r (A r) (c r) (num r) := fun r => ⟨hc r, hO r, hd r, hi r, hl r⟩
  obtain ⟨X, inst, hX, HX, tr⟩ := exists_hier_of (fun r => (A r).Y)
    fun r => pre_hier (hc r) (by omega) (hO r)
  obtain ⟨m, hm, hE, -⟩ := HX.models
  refine ⟨X, m, let ⟨x, _⟩ := HX.deep 0; ⟨x⟩, hm, fun σ k h3 hk hb hσ => ?_⟩
  rw [hE]
  exact tr _ (fs_tau k σ).fu ⟨0, fun r _ _ => (K r).tau hn σ hσ k hk h3 hb⟩ Empty.elim

end DST
