import DST.Arith
import DST.Transfer

/-!
# Hierarchies over a model of higher-order arithmetic

Over a model `M` of `IsPT n` we build, for every `r`, a hierarchy with `r` finite levels
followed by `n+1` levels whose labels are the numbers of `M`; the elements at level `r + j` are
coded by objects of type `j`, and the sets used are those which are definable in `M`.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace DST
open TStr

/-- Raw hierarchies: level, lower-level coordinate, and the distinguished label. -/
structure Pre where
  Y : Type
  lev : Y → ℕ
  ext : Y → Set Y
  zr : Y → Prop

/-- `L` levels, and at each level all sets in `D`, with at least `r` further labels. -/
structure Pre.OK (A : Pre) (r L : ℕ) (D : Set A.Y → Prop) : Prop where
  lev_lt : ∀ x, A.lev x < L
  ext_lt : ∀ x, ∀ y ∈ A.ext x, A.lev y < A.lev x
  zer : ∀ i < L, ∀ S, D S → (∀ y ∈ S, A.lev y < i) →
    ∃ x, (A.lev x = i ∧ A.zr x ∧ A.ext x = S) ∧
      ∀ x', (A.lev x' = i ∧ A.zr x' ∧ A.ext x' = S) → x' = x
  fib : ∀ i < L, ∀ S, D S → (∀ y ∈ S, A.lev y < i) → ∀ l : List A.Y, l.length < r →
    ∃ x, (∀ a ∈ l, x ≠ a) ∧ A.lev x = i ∧ ¬ A.zr x ∧ A.ext x = S

/-- Add one level, with sets in `I` and labels in `T`. -/
def Pre.next (A : Pre) (L : ℕ) (I : Set A.Y → Prop) (T : Type) (z : T) : Pre where
  Y := A.Y ⊕ ({S // I S} × T)
  lev := Sum.elim A.lev fun _ => L
  ext := fun x => Sum.inl '' (Sum.elim A.ext (fun p => p.1.1) x)
  zr := Sum.elim A.zr fun p => p.2 = z

theorem next_ok {A : Pre} {r L : ℕ} {D : Set A.Y → Prop} (h : A.OK r L D) {I : Set A.Y → Prop}
    {T : Type} [Infinite T] {z : T} {D' : Set (A.next L I T z).Y → Prop}
    (hD : ∀ S', D' S' → D (Sum.inl ⁻¹' S')) (hI : ∀ S, D S → I S) :
    (A.next L I T z).OK r (L + 1) D' := by
  have img : ∀ S' : Set (A.Y ⊕ ({S // I S} × T)), ∀ i ≤ L,
      (∀ y ∈ S', (A.next L I T z).lev y < i) → Sum.inl '' (Sum.inl ⁻¹' S' : Set A.Y) = S' := by
    intro S' i hi hS
    apply Set.image_preimage_eq_of_subset
    rintro (y | p) hy
    · exact ⟨y, rfl⟩
    · exact absurd (hS _ hy) (not_lt.2 hi)
  have inj : Function.Injective (Set.image (Sum.inl : A.Y → A.Y ⊕ ({S // I S} × T))) :=
    Set.image_injective.2 Sum.inl_injective
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x | p)
    · exact Nat.lt_succ_of_lt (h.lev_lt x)
    · exact Nat.lt_succ_self L
  · rintro (x | p) _ ⟨y, hy, rfl⟩
    · exact h.ext_lt x y hy
    · exact h.lev_lt y
  · intro i hi S' hS hlt
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · obtain ⟨x, ⟨h1, h2, h3⟩, h4⟩ := h.zer i hi _ (hD S' hS) fun y hy => hlt (.inl y) hy
      refine ⟨.inl x, ⟨h1, h2, (congrArg (Set.image Sum.inl) h3).trans (img S' i hi.le hlt)⟩, ?_⟩
      rintro (x' | p) ⟨h1', h2', h3'⟩
      · refine congrArg _ (h4 x' ⟨h1', h2', inj ?_⟩)
        exact Eq.trans h3' (img S' i hi.le hlt).symm
      · exact absurd h1' hi.ne'
    · refine ⟨.inr (⟨_, hI _ (hD S' hS)⟩, z), ⟨rfl, rfl, img S' i le_rfl hlt⟩, ?_⟩
      rintro (x' | ⟨⟨A', hA⟩, k⟩) ⟨h1', h2', h3'⟩
      · exact absurd h1' (h.lev_lt x').ne
      · have h2' : k = z := h2'
        have h3' : A' = Sum.inl ⁻¹' S' := inj (Eq.trans h3' (img S' i le_rfl hlt).symm)
        subst h2'; subst h3'; rfl
  · intro i hi S' hS hlt l hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · classical
      let l' : List A.Y := l.filterMap (Sum.elim some fun _ => none)
      have hl' : l'.length < r := lt_of_le_of_lt (List.length_filterMap_le _ _) hl
      obtain ⟨x, h1, h2, h3, h4⟩ := h.fib i hi _ (hD S' hS) (fun y hy => hlt (.inl y) hy) l' hl'
      refine ⟨.inl x, fun a ha e => h1 x ?_ rfl, h2, h3,
        (congrArg (Set.image Sum.inl) h4).trans (img S' i hi.le hlt)⟩
      exact List.mem_filterMap.2 ⟨a, ha, by rw [← e]; rfl⟩
    · let g : T → (A.next i I T z).Y := fun t => .inr (⟨_, hI _ (hD S' hS)⟩, t)
      have hg : Function.Injective g := fun a b e =>
        congrArg Prod.snd (Sum.inr_injective e)
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (Set.infinite_range_of_injective hg).exists_notMem_finite
        ((List.finite_toSet l).union (Set.finite_singleton (g z)))
      refine ⟨g t, fun a ha e => ht (.inl (show g t ∈ l from e ▸ ha)), rfl, ?_,
        img S' i le_rfl hlt⟩
      intro e
      exact ht (.inr (congrArg g (show t = z from e)))

/-- The finite hierarchy with `r` levels and labels `0,…,r`. -/
def PF (r : ℕ) : Pre where
  Y := HL {k | k ≤ r} r
  lev := HL.lev
  ext := HL.ext
  zr := fun x => HL.lab x = 0

theorem pf_ok (r : ℕ) : (PF r).OK r r fun _ => True := by
  refine ⟨HL.lev_lt, HL.ext_lev, ?_, ?_⟩
  · intro i hi S _ hS
    obtain ⟨x, ⟨h1, h2, h3⟩, h4⟩ := HL.exists_unique (K := {k | k ≤ r}) i hi S hS 0 (Nat.zero_le r)
    exact ⟨x, ⟨h1, h3, h2⟩, fun x' ⟨h1, h2, h3⟩ => h4 x' ⟨h1, h3, h2⟩⟩
  · intro i hi S _ hS (l : List (HL {k | k ≤ r} r)) hl
    have hl : l.length < r := hl
    have hcard : (insert 0 (l.map fun a => HL.lab a).toFinset).card <
        (Finset.range (r + 1)).card := by
      have h1 := Finset.card_insert_le 0 (l.map fun a => HL.lab a).toFinset
      have h2 := List.toFinset_card_le (l.map fun a => HL.lab a)
      rw [List.length_map] at h2
      rw [Finset.card_range]
      omega
    obtain ⟨k, hk1, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, not_or, not_exists,
      not_and] at hk
    obtain ⟨x, ⟨h1, h2, h3⟩, -⟩ := HL.exists_unique (K := {k | k ≤ r}) i hi S hS k
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1))
    exact ⟨x, fun a ha e => hk.2 a ha ((congrArg HL.lab e).symm.trans h3), h1, fun h => hk.1 (h3.symm.trans h), h2⟩

/-! ### Definable codings between types -/

section Lift
variable {M : TStr} {n : ℕ}

theorem DF.comp {i j k : ℕ} (hj : j ≤ n) {g : M.T j → M.T k} {h : M.T i → M.T j}
    (hg : DF n g) (hh : DF n h) : DF n fun x => g (h x) := fun f f' hf hf' =>
  (TD.ex hj (Q := fun v w => h (f v) = w ∧ g w = f' v)
    ((hh _ _ hf.sh (Tt.var _ _)).and (hg _ _ (Tt.var _ _) hf'.sh))).congr fun v => by simp

theorem exists_fun (H : M.IsTST n) {i j : ℕ} (hj : j + 1 ≤ n) {R : M.T i → M.T j → Prop}
    (hR : D2 n R) : ∃ F : M.T i → M.T (j + 1), (∀ a u, M.mem u (F a) ↔ R a u) ∧ DF n F := by
  have := fun a => H.sep hj (R := R a) fun f hf => hR _ _ (Tt.const a) hf
  choose F hF using this
  refine ⟨F, hF, fun f g hf hg => ?_⟩
  refine (TD.all (i := j) (by omega) (Q := fun v u => R (f v) u ↔ M.mem u (g v))
    ((hR _ _ hf.sh (Tt.var _ _)).iff (TD.mem hj (Tt.var _ _) hg.sh))).congr fun v => ?_
  exact ⟨fun h => H.ext _ hj _ _ fun u => (hF _ u).trans (h u),
    fun h u => by rw [← h]; exact (hF _ u).symm⟩

theorem exists_lift (H : M.IsPT n) (hn : 2 ≤ n) : ∀ j ≤ n,
    ∃ (q₀ q₁ : M.T j → M.T j) (s : M.T 0 → M.T j), DF n q₀ ∧ DF n q₁ ∧ DF n s ∧
      Function.Injective q₀ ∧ Function.Injective q₁ ∧ Function.Injective s ∧
        ∀ x y, q₀ x ≠ q₁ y
  | 0, _ => by
    obtain ⟨q₀, q₁, h1, h2, h3, h4, h5⟩ := H.exists_split hn
    exact ⟨q₀, q₁, id, h1, h2, fun f g hf hg => TD.eq (by omega) hf hg, h3, h4,
      Function.injective_id, h5⟩
  | j + 1, hj => by
    obtain ⟨q₀, q₁, s, h0, h1, hs, i0, i1, is, hd⟩ := exists_lift H hn j (by omega)
    obtain ⟨Q₀, hQ₀, d0⟩ := exists_fun H.toIsTST (i := j + 1) hj
      (R := fun a u => ∃ t, M.mem t a ∧ q₀ t = u) (fun f g hf hg =>
        TD.ex (by omega) (Q := fun v t => M.mem t (f v) ∧ q₀ t = g v)
          ((TD.mem hj (Tt.var _ _) hf.sh).and (h0 _ _ (Tt.var _ _) hg.sh)))
    obtain ⟨Q₁, hQ₁, d1⟩ := exists_fun H.toIsTST (i := j + 1) hj
      (R := fun a u => (∃ t, M.mem t a ∧ q₀ t = u) ∨ u = q₁ (s H.z)) (fun f g hf hg =>
        (TD.ex (by omega) (Q := fun v t => M.mem t (f v) ∧ q₀ t = g v)
          ((TD.mem hj (Tt.var _ _) hf.sh).and (h0 _ _ (Tt.var _ _) hg.sh))).or
            (TD.eq (by omega) hg (Tt.const _)))
    obtain ⟨s', hs', ds⟩ := exists_fun H.toIsTST hj (R := fun k u => s k = u) hs
    refine ⟨Q₀, Q₁, s', d0, d1, ds, ?_, ?_, ?_, ?_⟩
    · have : ∀ a b, Q₀ a = Q₀ b → ∀ t, M.mem t a → M.mem t b := by
        intro a b h t ht
        obtain ⟨t', h1, h2⟩ := (hQ₀ b (q₀ t)).1 (h ▸ (hQ₀ a _).2 ⟨t, ht, rfl⟩)
        exact i0 h2 ▸ h1
      exact fun a b h => H.ext _ hj _ _ fun t => ⟨this a b h t, this b a h.symm t⟩
    · have : ∀ a b, Q₁ a = Q₁ b → ∀ t, M.mem t a → M.mem t b := by
        intro a b h t ht
        rcases (hQ₁ b (q₀ t)).1 (h ▸ (hQ₁ a _).2 (.inl ⟨t, ht, rfl⟩)) with ⟨t', h1, h2⟩ | h'
        · exact i0 h2 ▸ h1
        · exact absurd h' (hd _ _)
      exact fun a b h => H.ext _ hj _ _ fun t => ⟨this a b h t, this b a h.symm t⟩
    · intro a b h
      have := (hs' b (s a)).1 (h ▸ (hs' a _).2 rfl)
      exact (is this).symm
    · intro a b h
      obtain ⟨t, -, h'⟩ := (hQ₀ a (q₁ (s H.z))).1 (h ▸ (hQ₁ b _).2 (.inr rfl))
      exact hd _ _ h'

/-- Codings of the elements of the previous levels, and of pairs of a label and a set. -/
theorem exists_codings (H : M.IsPT n) (hn : 2 ≤ n) {j : ℕ} (hj : j + 1 ≤ n) :
    ∃ (g₀ : M.T j → M.T (j + 1)) (g₁ : M.T 0 → M.T (j + 1) → M.T (j + 1)), DF n g₀ ∧
      (∀ f f' f'', Tt f → Tt f' → Tt f'' → TD (M := M) n fun v => g₁ (f v) (f' v) = f'' v) ∧
      Function.Injective g₀ ∧ (∀ k a k' a', g₁ k a = g₁ k' a' → k = k' ∧ a = a') ∧
      ∀ t k a, g₀ t ≠ g₁ k a := by
  obtain ⟨q₀, q₁, s, h0, h1, hs, i0, i1, is, hd⟩ := exists_lift H hn j (by omega)
  obtain ⟨g₀, hg₀, d0⟩ := exists_fun H.toIsTST hj (R := fun k u => q₀ k = u) h0
  have hR : ∀ f f' f'', Tt f → Tt f' → Tt f'' → TD (M := M) n fun v =>
      (∃ t, M.mem t (f' v) ∧ q₀ t = f'' v) ∨ q₁ (s (f v)) = f'' v := fun f f' f'' hf hf' hf'' =>
    (TD.ex (by omega) (Q := fun v t => M.mem t (f' v) ∧ q₀ t = f'' v)
      ((TD.mem hj (Tt.var _ _) hf'.sh).and (h0 _ _ (Tt.var _ _) hf''.sh))).or
        (DF.comp (by omega) h1 hs f f'' hf hf'')
  have := fun k a => H.sep hj (R := fun u => (∃ t, M.mem t a ∧ q₀ t = u) ∨ q₁ (s k) = u)
    fun f hf => hR _ _ _ (Tt.const k) (Tt.const a) hf
  choose g₁ hg₁ using this
  refine ⟨g₀, g₁, d0, ?_, ?_, ?_, ?_⟩
  · intro f f' f'' hf hf' hf''
    refine (TD.all (i := j) (by omega) (Q := fun v u =>
      ((∃ t, M.mem t (f' v) ∧ q₀ t = u) ∨ q₁ (s (f v)) = u) ↔ M.mem u (f'' v))
      ((hR _ _ _ hf.sh hf'.sh (Tt.var j 0)).iff (TD.mem hj (Tt.var _ _) hf''.sh))).congr
        fun v => ?_
    exact ⟨fun h => H.ext _ hj _ _ fun u => (hg₁ _ _ u).trans (h u),
      fun h u => by rw [← h]; exact (hg₁ _ _ u).symm⟩
  · intro a b h
    have := (hg₀ b (q₀ a)).1 (h ▸ (hg₀ a _).2 rfl)
    exact (i0 this).symm
  · intro k a k' a' h
    constructor
    · rcases (hg₁ k' a' (q₁ (s k))).1 (h ▸ (hg₁ k a _).2 (.inr rfl)) with ⟨t, -, h'⟩ | h'
      · exact absurd h' (hd _ _)
      · exact (is (i1 h')).symm
    · have : ∀ {k a k' a'}, g₁ k a = g₁ k' a' → ∀ t, M.mem t a → M.mem t a' := by
        intro k a k' a' h t ht
        rcases (hg₁ k' a' (q₀ t)).1 (h ▸ (hg₁ k a _).2 (.inl ⟨t, ht, rfl⟩)) with ⟨t', h1, h2⟩ | h'
        · exact i0 h2 ▸ h1
        · exact absurd h'.symm (hd _ _)
      exact H.ext _ hj _ _ fun t => ⟨this h t, this h.symm t⟩
  · intro t k a h
    have := (hg₀ t (q₁ (s k))).1 (h ▸ (hg₁ k a _).2 (.inr rfl))
    exact hd _ _ this

theorem exists_family (H : M.IsPT n) (hn : 2 ≤ n) (G : Type) [Finite G] :
    ∃ h : G → M.T 0 → M.T 0, (∀ g, DF n (h g)) ∧
      ∀ g g' x y, h g x = h g' y → g = g' ∧ x = y := by
  obtain ⟨q₀, q₁, h0, h1, i0, i1, hd⟩ := H.exists_split hn
  let k : ℕ → M.T 0 → M.T 0 := fun i => Nat.rec q₁ (fun _ f x => q₀ (f x)) i
  have hk : ∀ i, DF n (k i) := by
    intro i
    induction i with
    | zero => exact h1
    | succ i ih => exact DF.comp (by omega) h0 ih
  have inj : ∀ i i' x y, k i x = k i' y → i = i' ∧ x = y := by
    intro i
    induction i with
    | zero =>
      intro i' x y h
      cases i' with
      | zero => exact ⟨rfl, i1 h⟩
      | succ i' => exact absurd (Eq.symm h) (hd _ _)
    | succ i ih =>
      intro i' x y h
      cases i' with
      | zero => exact absurd h (hd _ _)
      | succ i' =>
        obtain ⟨h1, h2⟩ := ih i' x y (i0 h)
        exact ⟨congrArg _ h1, h2⟩
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  refine ⟨fun g => k (e g).1, fun g => hk _, fun g g' x y h => ?_⟩
  obtain ⟨h1, h2⟩ := inj _ _ _ _ h
  exact ⟨e.injective (Fin.ext h1), h2⟩
end Lift

/-! ### Coded hierarchies -/

section Coded
variable {M : TStr} {n : ℕ}

/-- The range of a coding. -/
def Rng {Y : Type} {j : ℕ} (c : Y → M.T j) (t : M.T j) : Prop := ∃ y, c y = t
/-- The relations of a hierarchy, transported along a coding. -/
def Re (A : Pre) {j : ℕ} (c : A.Y → M.T j) (t u : M.T j) : Prop :=
  ∃ y x, c y = t ∧ c x = u ∧ y ∈ A.ext x
def Rle (A : Pre) {j : ℕ} (c : A.Y → M.T j) (t u : M.T j) : Prop :=
  ∃ y x, c y = t ∧ c x = u ∧ A.lev y ≤ A.lev x
def Rz (A : Pre) {j : ℕ} (c : A.Y → M.T j) (t : M.T j) : Prop := ∃ x, c x = t ∧ A.zr x

variable (n) in
/-- Sets of elements which are definable in `M` through the coding. -/
def DS {Y : Type} {j : ℕ} (c : Y → M.T j) (S : Set Y) : Prop :=
  D1 n fun t => ∃ y ∈ S, c y = t

variable (n) in
/-- The coding is injective and all relations are definable. -/
structure Cod (A : Pre) {j : ℕ} (c : A.Y → M.T j) : Prop where
  inj : Function.Injective c
  rng : D1 n (Rng c)
  e : D2 n (Re A c)
  le : D2 n (Rle A c)
  z : D1 n (Rz A c)

theorem cod_next (H : M.IsPT n) (hn : 2 ≤ n) {j : ℕ} (hj : j + 1 ≤ n) (A : Pre)
    (c : A.Y → M.T j) (hc : Cod n A c) (L : ℕ) (hL : ∀ y, A.lev y < L) :
    ∃ c' : (A.next L (DS n c) (M.T 0) H.z).Y → M.T (j + 1), Cod n _ c' ∧
      ∃ g₀ : M.T j → M.T (j + 1), DF n g₀ ∧ ∀ y, c' (.inl y) = g₀ (c y) := by
  obtain ⟨g₀, g₁, d0, d1, i0, i1, hd⟩ := exists_codings H hn hj
  have hset : ∀ S : {S // DS n c S}, ∃ a : M.T (j + 1), ∀ t, M.mem t a ↔ ∃ y ∈ S.1, c y = t :=
    fun S => H.sep hj S.2
  choose cs hcs using hset
  let Sub : M.T (j + 1) → Prop := fun a => ∀ t, M.mem t a → Rng c t
  have dSub : D1 n Sub := fun f hf =>
    TD.all (by omega) (Q := fun v t => M.mem t (f v) → Rng c t)
      ((TD.mem hj (Tt.var _ _) hf.sh).imp (hc.rng _ (Tt.var _ _)))
  have cs_sub : ∀ S, Sub (cs S) := fun S t ht => by
    obtain ⟨y, -, h⟩ := (hcs S t).1 ht
    exact ⟨y, h⟩
  have cs_mem : ∀ S y, M.mem (c y) (cs S) ↔ y ∈ S.1 := fun S y => (hcs S _).trans
    ⟨fun ⟨y', h, e⟩ => hc.inj e ▸ h, fun h => ⟨y, h, rfl⟩⟩
  have cs_surj : ∀ a, Sub a → ∃ S, cs S = a := by
    intro a ha
    have h1 : ∀ t, (∃ y ∈ {y | M.mem (c y) a}, c y = t) ↔ M.mem t a := by
      intro t
      constructor
      · rintro ⟨y, h, rfl⟩; exact h
      · intro h; obtain ⟨y, rfl⟩ := ha t h; exact ⟨y, h, rfl⟩
    refine ⟨⟨{y | M.mem (c y) a}, fun f hf => ?_⟩, H.ext _ hj _ _ fun t => (hcs _ t).trans (h1 t)⟩
    exact (TD.mem hj hf (Tt.const a)).congr fun v => (h1 _).symm
  have cs_inj : ∀ S S', cs S = cs S' → S = S' := fun S S' h =>
    Subtype.ext (Set.ext fun y => by rw [← cs_mem, h, cs_mem])
  let c' : (A.next L (DS n c) (M.T 0) H.z).Y → M.T (j + 1) :=
    fun x => match x with
      | .inl y => g₀ (c y)
      | .inr p => g₁ p.2 (cs p.1)
  let New : M.T 0 → M.T (j + 1) → M.T (j + 1) → Prop := fun k a t => Sub a ∧ g₁ k a = t
  have dNew : ∀ f f' f'', Tt f → Tt f' → Tt f'' →
      TD (M := M) n fun v => New (f v) (f' v) (f'' v) := fun f f' f'' h h' h'' =>
    (dSub _ h').and (d1 _ _ _ h h' h'')
  refine ⟨c', ⟨?_, ?_, ?_, ?_, ?_⟩, g₀, d0, fun y => rfl⟩
  · rintro (y | ⟨S, k⟩) (y' | ⟨S', k'⟩) h
    · exact congrArg _ (hc.inj (i0 h))
    · exact absurd h (hd _ _ _)
    · exact absurd (Eq.symm h) (hd _ _ _)
    · obtain ⟨h1, h2⟩ := i1 _ _ _ _ h
      have h1 : k = k' := h1
      replace h2 : S = S' := cs_inj _ _ h2
      subst h1; subst h2; rfl
  · intro f hf
    refine ((TD.ex (i := j) (by omega) (Q := fun v t => Rng c t ∧ g₀ t = f v)
      ((hc.rng _ (Tt.var _ _)).and (d0 _ _ (Tt.var _ _) hf.sh))).or
      (TD.ex (i := 0) (by omega) (Q := fun v k => ∃ a, New k a (f v))
        (TD.ex (i := j + 1) (by omega) (Q := fun v a => New (v 0 0) a (f fun j k => v j (k + 1)))
          (dNew _ _ _ (Tt.var 0 1) (Tt.var _ _) hf.sh.sh)))).congr fun v => ?_
    constructor
    · rintro (⟨t, ⟨y, rfl⟩, h⟩ | ⟨k, a, ha, h⟩)
      · exact ⟨.inl y, h⟩
      · obtain ⟨S, rfl⟩ := cs_surj a ha
        exact ⟨.inr (S, k), h⟩
    · rintro ⟨y | ⟨S, k⟩, h⟩
      · exact .inl ⟨_, ⟨y, rfl⟩, h⟩
      · exact .inr ⟨k, _, cs_sub S, h⟩
  · intro f g hf hg
    refine (TD.ex (i := j) (by omega) (Q := fun v t => (Rng c t ∧ g₀ t = f v) ∧
        ((∃ u, Re A c t u ∧ g₀ u = g v) ∨ ∃ k a, New k a (g v) ∧ M.mem t a))
      (((hc.rng _ (Tt.var _ _)).and (d0 _ _ (Tt.var _ _) hf.sh)).and
        ((TD.ex (i := j) (by omega)
            (Q := fun v u => Re A c (v j 0) u ∧ g₀ u = g fun j k => v j (k + 1))
          ((hc.e _ _ (Tt.var j 1) (Tt.var _ _)).and (d0 _ _ (Tt.var _ _) hg.sh.sh))).or
        (TD.ex (i := 0) (by omega)
            (Q := fun v k => ∃ a, New k a (g fun j k => v j (k + 1)) ∧ M.mem (v j 0) a)
          (TD.ex (i := j + 1) (by omega) (Q := fun v a =>
              New (v 0 0) a (g fun j k => v j (k + 2)) ∧ M.mem (v j 1) a)
            ((dNew _ _ _ (Tt.var 0 1) (Tt.var _ _) hg.sh3).and
              (TD.mem hj (Tt.var j 2) (Tt.var _ _)))))))).congr fun v => ?_
    constructor
    · rintro ⟨_, ⟨⟨y, rfl⟩, h1⟩, ⟨u, ⟨y', x, h2, rfl, h3⟩, h4⟩ | ⟨k, a, ⟨ha, h2⟩, h3⟩⟩
      · exact ⟨.inl y, .inl x, h1, h4, y, hc.inj h2 ▸ h3, rfl⟩
      · obtain ⟨S, rfl⟩ := cs_surj a ha
        exact ⟨.inl y, .inr (S, k), h1, h2, y, (cs_mem S y).1 h3, rfl⟩
    · rintro ⟨_, x | ⟨S, k⟩, h1, h2, y, hy, rfl⟩
      · exact ⟨c y, ⟨⟨y, rfl⟩, h1⟩, .inl ⟨c x, ⟨y, x, rfl, rfl, hy⟩, h2⟩⟩
      · exact ⟨c y, ⟨⟨y, rfl⟩, h1⟩, .inr ⟨k, _, ⟨cs_sub S, h2⟩, (cs_mem S y).2 hy⟩⟩
  · intro f g hf hg
    refine (((TD.ex (i := j) (by omega) (Q := fun v t => g₀ t = f v ∧ ∃ u, g₀ u = g v ∧ Rle A c t u)
      ((d0 _ _ (Tt.var _ _) hf.sh).and (TD.ex (i := j) (by omega)
        (Q := fun v u => g₀ u = (g fun j k => v j (k + 1)) ∧ Rle A c (v j 0) u)
        ((d0 _ _ (Tt.var _ _) hg.sh.sh).and (hc.le _ _ (Tt.var j 1) (Tt.var _ _))))))).or
      (((TD.ex (i := j) (by omega) (Q := fun v t => Rng c t ∧ g₀ t = f v)
      ((hc.rng _ (Tt.var _ _)).and (d0 _ _ (Tt.var _ _) hf.sh))).or
      (TD.ex (i := 0) (by omega) (Q := fun v k => ∃ a, New k a (f v))
        (TD.ex (i := j + 1) (by omega) (Q := fun v a => New (v 0 0) a (f fun j k => v j (k + 1)))
          (dNew _ _ _ (Tt.var 0 1) (Tt.var _ _) hf.sh.sh)))).and
      (TD.ex (i := 0) (by omega) (Q := fun v k => ∃ a, New k a (g v))
        (TD.ex (i := j + 1) (by omega) (Q := fun v a => New (v 0 0) a (g fun j k => v j (k + 1)))
          (dNew _ _ _ (Tt.var 0 1) (Tt.var _ _) hg.sh.sh))))).congr fun v => ?_
    constructor
    · rintro (⟨t, h1, u, h2, y, x, rfl, rfl, h3⟩ | ⟨h1, k, a, ha, h⟩)
      · exact ⟨.inl y, .inl x, h1, h2, h3⟩
      · obtain ⟨S, rfl⟩ := cs_surj a ha
        rcases h1 with ⟨t, ⟨y, rfl⟩, h'⟩ | ⟨k', a, ha', h'⟩
        · exact ⟨.inl y, .inr (S, k), h', h, (hL y).le⟩
        · obtain ⟨S', rfl⟩ := cs_surj a ha'
          exact ⟨.inr (S', k'), .inr (S, k), h', h, le_refl L⟩
    · rintro ⟨y | ⟨S', k'⟩, x | ⟨S, k⟩, h1, h2, h3⟩
      · exact .inl ⟨_, h1, _, h2, y, x, rfl, rfl, h3⟩
      · exact .inr ⟨.inl ⟨_, ⟨y, rfl⟩, h1⟩, k, _, cs_sub S, h2⟩
      · exact absurd h3 (not_le.2 (hL x))
      · exact .inr ⟨.inr ⟨k', _, cs_sub S', h1⟩, k, _, cs_sub S, h2⟩
  · intro f hf
    refine ((TD.ex (i := j) (by omega) (Q := fun v t => Rz A c t ∧ g₀ t = f v)
      ((hc.z _ (Tt.var _ _)).and (d0 _ _ (Tt.var _ _) hf.sh))).or
      (TD.ex (i := j + 1) (by omega) (Q := fun v a => New H.z a (f v))
          (dNew _ _ _ (Tt.const _) (Tt.var _ _) hf.sh))).congr fun v => ?_
    constructor
    · rintro (⟨t, ⟨y, rfl, hy⟩, h⟩ | ⟨a, ha, h⟩)
      · exact ⟨.inl y, h, hy⟩
      · obtain ⟨S, rfl⟩ := cs_surj a ha
        exact ⟨.inr (S, H.z), h, rfl⟩
    · rintro ⟨y | ⟨S, k⟩, h, hz⟩
      · exact .inl ⟨_, ⟨y, rfl, hz⟩, h⟩
      · have hz : k = H.z := hz
        subst hz
        exact .inr ⟨_, cs_sub S, h⟩

theorem infinite_num (H : M.IsPT n) : Infinite (M.T 0) := by
  by_contra h
  haveI := not_infinite_iff_finite.1 h
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 fun a b => H.s_inj) H.z
  exact H.s_ne x hx

/-- **The coded hierarchy.** -/
theorem exists_stage (H : M.IsPT n) (hn : 2 ≤ n) (r : ℕ) : ∀ j ≤ n,
    ∃ (A : Pre) (c : A.Y → M.T j) (num : M.T 0 → A.Y), Cod n A c ∧
      A.OK r (r + j + 1) (DS n c) ∧ DF n (fun t => c (num t)) ∧ Function.Injective num ∧
      (∀ t, A.lev (num t) = r) ∧ ∀ t, A.ext (num t) = ∅
  | 0, _ => by
    haveI := infinite_num H
    haveI : Finite {k | k ≤ r} := Set.finite_le_nat r
    haveI : Finite (PF r).Y := HL.finite r
    haveI : Finite (Set (PF r).Y) := inferInstance
    obtain ⟨h, dh, ih⟩ := exists_family H hn ((PF r).Y ⊕ Set (PF r).Y)
    let A := (PF r).next r (fun _ => True) (M.T 0) H.z
    let c : A.Y → M.T 0 := fun x => match x with
      | .inl f => h (.inl f) H.z
      | .inr p => h (.inr p.1.1) p.2
    have R1 : D1 n (Rng c) := by
      intro f hf
      refine ((TD.finEx (G := (PF r).Y) (R := fun g v => h (.inl g) H.z = f v)
        fun g => TD.eq (by omega) (Tt.const _) hf).or
        (TD.finEx (G := Set (PF r).Y) (R := fun S v => ∃ k, h (.inr S) k = f v) fun S =>
          TD.ex (i := 0) (by omega) (dh _ _ _ (Tt.var _ _) hf.sh))).congr fun v => ?_
      constructor
      · rintro (⟨g, e⟩ | ⟨S, k, e⟩)
        · exact ⟨.inl g, e⟩
        · exact ⟨.inr (⟨S, trivial⟩, k), e⟩
      · rintro ⟨g | ⟨⟨S, hS⟩, k⟩, h⟩
        · exact .inl ⟨g, h⟩
        · exact .inr ⟨S, k, h⟩
    refine ⟨A, c, fun t => .inr (⟨∅, trivial⟩, t), ⟨?_, R1, ?_, ?_, ?_⟩,
      next_ok (pf_ok r) (fun _ _ => trivial) (fun _ _ => trivial), dh (.inr ∅), ?_, fun t => rfl,
      fun t => Set.image_empty _⟩
    · rintro (g | ⟨⟨S, hS⟩, k⟩) (g' | ⟨⟨S', hS'⟩, k'⟩) e
      · exact congrArg _ (Sum.inl_injective (ih _ _ _ _ e).1)
      · exact absurd (ih _ _ _ _ e).1 (by simp)
      · exact absurd (ih _ _ _ _ e).1 (by simp)
      · obtain ⟨h1, h2⟩ := ih _ _ _ _ e
        have h1 : S = S' := Sum.inr_injective h1
        have h2 : k = k' := h2
        subst h1; subst h2; rfl
    · intro f g hf hg
      refine (TD.finEx (G := (PF r).Y) (R := fun a v => h (.inl a) H.z = f v ∧
        ((∃ b : (PF r).Y, a ∈ (PF r).ext b ∧ h (.inl b) H.z = g v) ∨
          ∃ S : Set (PF r).Y, a ∈ S ∧ ∃ k, h (.inr S) k = g v)) fun a =>
        (TD.eq (by omega) (Tt.const _) hf).and
          ((TD.finEx fun b => (TD.prop _).and (TD.eq (by omega) (Tt.const _) hg)).or
            (TD.finEx fun S => (TD.prop _).and
              (TD.ex (i := 0) (by omega) (dh _ _ _ (Tt.var _ _) hg.sh))))).congr fun v => ?_
      constructor
      · rintro ⟨a, h1, ⟨b, h2, h3⟩ | ⟨S, h2, k, h3⟩⟩
        · exact ⟨.inl a, .inl b, h1, h3, a, h2, rfl⟩
        · exact ⟨.inl a, .inr (⟨S, trivial⟩, k), h1, h3, a, h2, rfl⟩
      · rintro ⟨_, b | ⟨⟨S, hS⟩, k⟩, h1, h3, a, h2, rfl⟩
        · exact ⟨a, h1, .inl ⟨b, h2, h3⟩⟩
        · exact ⟨a, h1, .inr ⟨S, h2, k, h3⟩⟩
    · intro f g hf hg
      refine ((TD.finEx (G := (PF r).Y) (R := fun a v => h (.inl a) H.z = f v ∧
        ∃ b : (PF r).Y, (PF r).lev a ≤ (PF r).lev b ∧ h (.inl b) H.z = g v) fun a =>
        (TD.eq (by omega) (Tt.const _) hf).and
          (TD.finEx fun b => (TD.prop _).and (TD.eq (by omega) (Tt.const _) hg))).or
        ((R1 f hf).and (TD.finEx (G := Set (PF r).Y) (R := fun S v => ∃ k, h (.inr S) k = g v)
          fun S => TD.ex (i := 0) (by omega) (dh _ _ _ (Tt.var _ _) hg.sh)))).congr fun v => ?_
      constructor
      · rintro (⟨a, h1, b, h2, h3⟩ | ⟨⟨a, h1⟩, S, k, h2⟩)
        · exact ⟨.inl a, .inl b, h1, h3, h2⟩
        · refine ⟨a, .inr (⟨S, trivial⟩, k), h1, h2, ?_⟩
          cases a with
          | inl a => exact (HL.lev_lt a).le
          | inr p => exact le_refl r
      · rintro ⟨a, b | ⟨⟨S, hS⟩, k⟩, h1, h2, h3⟩
        · cases a with
          | inl a => exact .inl ⟨a, h1, b, h3, h2⟩
          | inr p => exact absurd h3 (not_le.2 (HL.lev_lt b))
        · exact .inr ⟨⟨a, h1⟩, S, k, h2⟩
    · intro f hf
      refine ((TD.finEx (G := (PF r).Y) (R := fun g v => (PF r).zr g ∧ h (.inl g) H.z = f v)
        fun g => (TD.prop _).and (TD.eq (by omega) (Tt.const _) hf)).or
        (TD.finEx (G := Set (PF r).Y) (R := fun S v => h (.inr S) H.z = f v) fun S =>
          TD.eq (by omega) (Tt.const _) hf)).congr fun v => ?_
      constructor
      · rintro (⟨g, h1, h⟩ | ⟨S, h⟩)
        · exact ⟨.inl g, h, h1⟩
        · exact ⟨.inr (⟨S, trivial⟩, H.z), h, rfl⟩
      · rintro ⟨g | ⟨⟨S, hS⟩, k⟩, h, h1⟩
        · exact .inl ⟨g, h1, h⟩
        · have h1 : k = H.z := h1
          subst h1
          exact .inr ⟨S, h⟩
    · exact fun a b e => congrArg Prod.snd (Sum.inr_injective e)
  | j + 1, hj => by
    haveI := infinite_num H
    obtain ⟨A, c, num, hc, hO, hd, hi, hl, he⟩ := exists_stage H hn r j (by omega)
    obtain ⟨c', hc', g₀, d0, hg⟩ := cod_next H hn hj A c hc (r + j + 1) hO.lev_lt
    refine ⟨_, c', fun t => .inl (num t), hc', next_ok hO ?_ fun _ h => h, ?_,
      Sum.inl_injective.comp hi, hl, fun t => ?_⟩
    · intro S' hS' f hf
      refine ((hc.rng f hf).and (TD.ex (i := j + 1) hj
        (Q := fun v w => g₀ (f v) = w ∧ ∃ y ∈ S', c' y = w)
        ((d0 _ _ hf.sh (Tt.var _ _)).and (hS' _ (Tt.var _ _))))).congr fun v => ?_
      constructor
      · rintro ⟨⟨y, hy⟩, _, rfl, y', h1, h2⟩
        rw [← hy, ← hg] at h2
        exact ⟨y, show Sum.inl y ∈ S' from hc'.inj h2 ▸ h1, hy⟩
      · rintro ⟨y, h1, h2⟩
        exact ⟨⟨y, h2⟩, _, rfl, _, h1, by rw [hg, h2]⟩
    · have := DF.comp (by omega) d0 hd
      exact fun f g hf hg' => (this f g hf hg').congr fun v => iff_of_eq (congrArg (· = g v) (hg (num (f v))).symm)
    · exact (congrArg (Set.image Sum.inl) (he t)).trans (Set.image_empty _)
end Coded

/-! ### Sets definable in the hierarchy are definable in `M` -/

instance (A : Pre) : Lh.Structure A.Y where
  funMap := fun f _ => f.elim
  RelMap := fun r v => match r, v with
    | HRel.e, v => v 0 ∈ A.ext (v 1)
    | HRel.le, v => A.lev (v 0) ≤ A.lev (v 1)
    | HRel.z, v => A.zr (v 0)

section Pull
variable {M : TStr} {n : ℕ} {A : Pre} {c : A.Y → M.T n}

theorem Tt.pushed {i : ℕ} {f : M.Val → M.T i} (hf : Tt f) {θ : M.Val → M.Val}
    (hθ : ∀ j k, Tt fun v => θ v j k) (j k : ℕ) : Tt fun v => push i (f v) (θ v) j k := by
  cases k with
  | zero =>
    by_cases h : i = j
    · subst h; simpa using hf
    · simpa [push, h] using hθ j 0
  | succ k => exact hθ j k

theorem ps_ds (hc : Cod n A c) {S : Set A.Y} (hS : PS S) : DS n c S := by
  have term : ∀ (k : ℕ) (t : Lh.Term ((Unit ⊕ A.Y) ⊕ Fin k)), ∃ f : M.Val → M.T n, Tt f ∧
      ∀ (u : M.Val) (x : A.Y) (xs : Fin k → A.Y), u n k = c x →
        (∀ i : Fin k, u n (k - 1 - i) = c (xs i)) →
          f u = c (t.realize (Sum.elim (Sum.elim (fun _ => x) id) xs)) := by
    intro k t
    cases t with
    | var a =>
      rcases a with (_ | y) | i
      · exact ⟨_, Tt.var n k, fun u x xs h _ => h⟩
      · exact ⟨_, Tt.const (c y), fun u x xs h _ => rfl⟩
      · exact ⟨_, Tt.var n (k - 1 - i), fun u x xs _ h => h i⟩
    | func f _ => exact Empty.elim f
  have key : ∀ {k : ℕ} (ψ : Lh.BoundedFormula (Unit ⊕ A.Y) k), ∃ Q : M.Val → Prop, TD n Q ∧
      ∀ (u : M.Val) (x : A.Y) (xs : Fin k → A.Y), u n k = c x →
        (∀ i : Fin k, u n (k - 1 - i) = c (xs i)) →
          (Q u ↔ ψ.Realize (Sum.elim (fun _ => x) id) xs) := by
    intro k ψ
    induction ψ with
    | falsum => exact ⟨_, TD.fls, fun _ _ _ _ _ => Iff.rfl⟩
    | @equal k t s =>
      obtain ⟨f, hf, hf'⟩ := term k t
      obtain ⟨g, hg, hg'⟩ := term k s
      refine ⟨_, TD.eq le_rfl hf hg, fun u x xs h1 h2 => ?_⟩
      rw [hf' u x xs h1 h2, hg' u x xs h1 h2]
      exact hc.inj.eq_iff
    | @rel k l R ts =>
      choose f hf hf' using fun i => term k (ts i)
      cases R with
      | e =>
        refine ⟨_, hc.e _ _ (hf 0) (hf 1), fun u x xs h1 h2 => ?_⟩
        rw [hf' 0 u x xs h1 h2, hf' 1 u x xs h1 h2]
        exact ⟨fun ⟨y, z, h3, h4, h5⟩ => by rw [hc.inj h3, hc.inj h4] at h5; exact h5,
          fun h => ⟨_, _, rfl, rfl, h⟩⟩
      | le =>
        refine ⟨_, hc.le _ _ (hf 0) (hf 1), fun u x xs h1 h2 => ?_⟩
        rw [hf' 0 u x xs h1 h2, hf' 1 u x xs h1 h2]
        exact ⟨fun ⟨y, z, h3, h4, h5⟩ => by rw [hc.inj h3, hc.inj h4] at h5; exact h5,
          fun h => ⟨_, _, rfl, rfl, h⟩⟩
      | z =>
        refine ⟨_, hc.z _ (hf 0), fun u x xs h1 h2 => ?_⟩
        rw [hf' 0 u x xs h1 h2]
        exact ⟨fun ⟨y, h3, h5⟩ => by rw [hc.inj h3] at h5; exact h5, fun h => ⟨_, rfl, h⟩⟩
    | imp φ ψ ih1 ih2 =>
      obtain ⟨Q, h, h'⟩ := ih1
      obtain ⟨Q', g, g'⟩ := ih2
      exact ⟨_, h.imp g, fun u x xs h1 h2 => imp_congr (h' u x xs h1 h2) (g' u x xs h1 h2)⟩
    | @all k φ ih =>
      obtain ⟨Q, h, h'⟩ := ih
      refine ⟨fun v => ∀ t : M.T n, Rng c t → Q (push n t v), ?_, fun u x xs h1 h2 => ?_⟩
      · exact TD.all le_rfl ((hc.rng _ (Tt.var _ _)).imp
          (h.sub (fun w => push n (w n 0) fun j k => w j (k + 1))
            (Tt.pushed (Tt.var n 0) fun j k => Tt.var j (k + 1))))
      · have step : ∀ y, Q (push n (c y) u) ↔ φ.Realize (Sum.elim (fun _ => x) id)
            (Fin.snoc xs y) := by
          intro y
          refine h' _ x _ h1 fun i => ?_
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp
          · have e : k + 1 - 1 - (i.castSucc : ℕ) = (k - 1 - i) + 1 := by
              simp only [Fin.val_castSucc]; omega
            rw [e, push_succ, h2, Fin.snoc_castSucc]
        exact ⟨fun h y => (step y).1 (h _ ⟨y, rfl⟩), fun h t ⟨y, hy⟩ => hy ▸ (step y).2 (h y)⟩
  obtain ⟨φ, hφ⟩ := hS
  obtain ⟨Q, hQ, hQ'⟩ := key φ
  intro f hf
  refine ((hc.rng f hf).and (hQ.sub (fun v => push n (f v) v)
    (Tt.pushed hf fun j k => Tt.var j k))).congr fun v => ?_
  have : ∀ y, Q (push n (c y) v) ↔ y ∈ S := fun y =>
    (hQ' _ y default (by simp) (fun i => i.elim0)).trans (hφ fun _ => y)
  constructor
  · rintro ⟨⟨y, hy⟩, h⟩
    rw [← hy] at h ⊢
    exact ⟨y, (this y).1 h, rfl⟩
  · rintro ⟨y, h, hy⟩
    rw [← hy]
    exact ⟨⟨y, rfl⟩, (this y).2 h⟩

theorem pre_lt (y x : A.Y) : Lt y x ↔ A.lev y < A.lev x := not_le
theorem pre_sim (y x : A.Y) : Sim y x ↔ A.lev y = A.lev x :=
  ⟨fun h => Nat.le_antisymm h.1 h.2, fun h => ⟨Nat.le_of_eq h, Nat.le_of_eq h.symm⟩⟩

theorem pre_hier (hc : Cod n A c) {r L : ℕ} (hL : r < L) (hO : A.OK r L (DS n c)) :
    PreH A.Y r := by
  refine ⟨fun x => le_refl (A.lev x), fun x y z => le_trans (a := A.lev x),
    fun x y => le_total (A.lev x) (A.lev y), fun y x h => (pre_lt _ _).2 (hO.ext_lt x y h),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ hne
    obtain ⟨m, hm, hmax⟩ := WellFounded.has_min (measure fun y : A.Y => L - A.lev y).wf S hne
    refine ⟨m, hm, fun z hz => ?_⟩
    have h1 : ¬ (L - A.lev z < L - A.lev m) := hmax z hz
    have h2 := hO.lev_lt z
    change A.lev z ≤ A.lev m
    omega
  · intro S _ hne
    obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (measure A.lev).wf S hne
    exact ⟨m, hm, fun z hz => not_lt.1 (hmin z hz)⟩
  · intro S hS i hi l hl
    obtain ⟨x, h1, h2, h3, h4⟩ := hO.fib _ (hO.lev_lt i) S (ps_ds hc hS)
      (fun y hy => (pre_lt _ _).1 (hi y hy)) l hl
    refine ⟨x, h1, (pre_sim _ _).2 h2, h3, fun y => ?_⟩
    change y ∈ A.ext x ↔ _
    rw [h4]
  · intro S hS i hi
    obtain ⟨x, ⟨h2, h3, h4⟩, h5⟩ := hO.zer _ (hO.lev_lt i) S (ps_ds hc hS)
      fun y hy => (pre_lt _ _).1 (hi y hy)
    refine ⟨x, ⟨(pre_sim _ _).2 h2, h3, fun y => ?_⟩, fun x' ⟨h2', h3', h4'⟩ =>
      h5 x' ⟨(pre_sim _ _).1 h2', h3', Set.ext h4'⟩⟩
    change y ∈ A.ext x ↔ _
    rw [h4]
  · have he : DS n c (∅ : Set A.Y) := ps_ds hc ps_empty
    have : ∀ k (x : A.Y), k ≤ A.lev x → HasD k x := by
      intro k
      induction k with
      | zero => exact fun _ _ => trivial
      | succ k ih =>
        intro x h
        obtain ⟨y, ⟨hy, -⟩, -⟩ := hO.zer k (lt_trans h (hO.lev_lt x)) ∅ he (by simp)
        exact ⟨y, (pre_lt _ _).2 (by omega), ih y hy.ge⟩
    obtain ⟨x, ⟨hx, -⟩, -⟩ := hO.zer r hL ∅ he (by simp)
    exact ⟨x, this r x hx.ge⟩
end Pull
end DST
