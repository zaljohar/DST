import DST.Axioms
import DST.Assign
import DST.Definable

/-!
# From a hierarchy to a model of DST

`Hier X` lists the facts about a countable nonstandard hierarchy that the construction uses.
From them we build the membership relation and verify the axioms.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace DST

theorem TransGen_lift {A B : Type} {r : A → A → Prop} {s : B → B → Prop} (f : A → B)
    (h : ∀ a b, r a b → s (f a) (f b)) {a b : A} (hab : Relation.TransGen r a b) :
    Relation.TransGen s (f a) (f b) := by
  induction hab with
  | single h' => exact .single (h _ _ h')
  | tail _ h' ih => exact ih.tail (h _ _ h')

/-- There are at least `n` levels below `x`. -/
def HasD {M : Type} [Lh.Structure M] : ℕ → M → Prop
  | 0, _ => True
  | n + 1, x => ∃ y, Lt y x ∧ HasD n y

/-- A hierarchy with deep enough levels, seen from inside through its definable sets. -/
structure Hier (X : Type) [Lh.Structure X] : Prop where
  refl : ∀ x : X, Le x x
  trans : ∀ x y z : X, Le x y → Le y z → Le x z
  total : ∀ x y : X, Le x y ∨ Le y x
  e_lt : ∀ y x : X, E0 y x → Lt y x
  max : ∀ S : Set X, PS S → S.Nonempty → ∃ m ∈ S, ∀ z ∈ S, Le z m
  min : ∀ S : Set X, PS S → S.Nonempty → ∃ m ∈ S, ∀ z ∈ S, Le m z
  fib : ∀ S : Set X, PS S → ∀ i, (∀ y ∈ S, Lt y i) → ∀ l : List X,
    ∃ x, (∀ a ∈ l, x ≠ a) ∧ Sim x i ∧ ¬ Zr x ∧ ∀ y, E0 y x ↔ y ∈ S
  zer : ∀ S : Set X, PS S → ∀ i, (∀ y ∈ S, Lt y i) →
    ∃ x, (Sim x i ∧ Zr x ∧ ∀ y, E0 y x ↔ y ∈ S) ∧
      ∀ x', (Sim x' i ∧ Zr x' ∧ ∀ y, E0 y x' ↔ y ∈ S) → x' = x
  deep : ∀ n, ∃ x : X, HasD n x

/-- `x` has level exactly `n`. -/
def Lv {X : Type} [Lh.Structure X] : ℕ → X → Prop
  | 0, x => ∀ y, Le x y
  | n + 1, x => ∃ y, Lv n y ∧ Lt y x ∧ ∀ z, Lt z x → Le z y

/-- Pure elements of level `n`. -/
def P {X : Type} [Lh.Structure X] : ℕ → X → Prop
  | 0, x => Lv 0 x ∧ Zr x
  | n + 1, x => Lv (n + 1) x ∧ Zr x ∧ ∃ y, E0 y x ∧ P n y

def Pure {X : Type} [Lh.Structure X] (x : X) : Prop := ∃ n, P n x

/-- Cyclic elements of the level of `i`. -/
def Cy {X : Type} [Lh.Structure X] (i : X) : Set X := {y | Sim y i ∧ ¬ Pure y}

section
variable {X : Type} [Lh.Structure X]

/-! ### Definability of the basic notions -/

theorem PD.lt {α : Type} {f g : (α → X) → X} (hf : PT f) (hg : PT g) :
    PD fun v => Lt (f v) (g v) := (PD.le hg hf).not
theorem PD.sim {α : Type} {f g : (α → X) → X} (hf : PT f) (hg : PT g) :
    PD fun v => Sim (f v) (g v) := (PD.le hf hg).and (PD.le hg hf)

theorem ps_Lv : ∀ n, PS {x : X | Lv n x}
  | 0 => PD.all (Q := fun v y => Le (v ()) y) (PD.le (PT.var _) (PT.var _))
  | n + 1 => PD.ex (Q := fun v y => Lv n y ∧ Lt y (v ()) ∧ ∀ z, Lt z (v ()) → Le z y)
      (((ps_Lv n).mem (PT.var none)).and ((PD.lt (PT.var _) (PT.var _)).and
        (PD.all (Q := fun v z => Lt z (v (some ())) → Le z (v none))
          ((PD.lt (PT.var _) (PT.var _)).imp (PD.le (PT.var _) (PT.var _))))))

theorem ps_P : ∀ n, PS {x : X | P n x}
  | 0 => (ps_Lv 0).and (PD.z (PT.var _))
  | n + 1 => (ps_Lv (n + 1)).and ((PD.z (PT.var _)).and
      (PD.ex (Q := fun v y => E0 y (v ()) ∧ P n y)
        ((PD.e (PT.var _) (PT.var _)).and ((ps_P n).mem (PT.var none)))))

theorem ps_empty : PS (∅ : Set X) := PD.fls
theorem ps_ext (x : X) : PS {y | E0 y x} := PD.e (PT.var _) (PT.const _)
theorem ps_single (x : X) : PS ({x} : Set X) := PD.eq (PT.var _) (PT.const _)

namespace Hier
variable (H : Hier X)
include H

/-! ### Levels -/

theorem lt_le {x y : X} (h : Lt x y) : Le x y := (H.total x y).resolve_right h
theorem lt_of_le_lt {x y z : X} (h : Le x y) (h' : Lt y z) : Lt x z :=
  fun h2 => h' (H.trans _ _ _ h2 h)
theorem lt_of_lt_le {x y z : X} (h : Lt x y) (h' : Le y z) : Lt x z :=
  fun h2 => h (H.trans _ _ _ h' h2)
theorem lt_or_sim {x y : X} (h : Le x y) : Lt x y ∨ Sim x y := by
  by_cases h' : Le y x
  · exact .inr ⟨h, h'⟩
  · exact .inl h'
theorem sim_symm {x y : X} (h : Sim x y) : Sim y x := ⟨h.2, h.1⟩
theorem sim_trans {x y z : X} (h : Sim x y) (h' : Sim y z) : Sim x z :=
  ⟨H.trans _ _ _ h.1 h'.1, H.trans _ _ _ h'.2 h.2⟩

theorem lv_sim : ∀ {n} {x x' : X}, Lv n x → Sim x x' → Lv n x'
  | 0, _, _, h, s => fun y => H.trans _ _ _ s.2 (h y)
  | _ + 1, _, _, ⟨y, h1, h2, h3⟩, s =>
    ⟨y, h1, H.lt_of_lt_le h2 s.1, fun z hz => h3 z (H.lt_of_lt_le hz s.2)⟩

theorem lv_uniq : ∀ {n} {x x' : X}, Lv n x → Lv n x' → Sim x x'
  | 0, _, _, h, h' => ⟨h _, h' _⟩
  | _ + 1, x, x', ⟨y, h1, h2, h3⟩, ⟨y', h1', h2', h3'⟩ => by
    have s := lv_uniq h1 h1'
    constructor
    · by_contra hc
      exact h2' (H.trans _ _ _ (h3 _ hc) s.1)
    · by_contra hc
      exact h2 (H.trans _ _ _ (h3' _ hc) s.2)

theorem lv_inj : ∀ {n m} {x : X}, Lv n x → Lv m x → n = m
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h, ⟨_, _, h2, _⟩ => absurd (h _) h2
  | _ + 1, 0, _, ⟨_, _, h2, _⟩, h => absurd (h _) h2
  | _ + 1, _ + 1, _, ⟨_, h1, h2, h3⟩, ⟨_, h1', h2', h3'⟩ =>
    congrArg _ (lv_inj h1 (H.lv_sim h1' ⟨h3 _ h2', h3' _ h2⟩))

theorem lv_below : ∀ {n} {x y : X}, Lv n x → Lt y x → ∃ m < n, Lv m y
  | 0, _, _, h, h' => absurd (h _) h'
  | n + 1, _, _, ⟨_, h1, _, h3⟩, h' => by
    rcases H.lt_or_sim (h3 _ h') with h | h
    · obtain ⟨m, hm, h4⟩ := lv_below h1 h
      exact ⟨m, by omega, h4⟩
    · exact ⟨n, by omega, H.lv_sim h1 (H.sim_symm h)⟩

theorem not_deep : ∀ {n} {x : X}, Lv n x → ∀ z, Le z x → ¬ HasD (n + 1) z
  | 0, _, h, z, hz, ⟨y, hy, _⟩ => H.lt_of_lt_le hy hz (h y)
  | _ + 1, _, ⟨_, h1, _, h3⟩, z, hz, ⟨y, hy, hd⟩ =>
    not_deep h1 y (h3 _ (H.lt_of_lt_le hy hz)) hd

theorem lv_ex : ∀ n, ∃ x : X, Lv n x
  | 0 => by
    obtain ⟨x, -⟩ := H.deep 0
    obtain ⟨m, -, hm⟩ := H.min Set.univ ((PD.fls (X := X)).not.congr fun _ => by simp) ⟨x, trivial⟩
    exact ⟨m, fun y => hm y trivial⟩
  | n + 1 => by
    obtain ⟨y, hy⟩ := lv_ex n
    obtain ⟨d, hd⟩ := H.deep (n + 1)
    have hdy : Lt y d := fun h => H.not_deep hy d h hd
    obtain ⟨m, hm, hm'⟩ := H.min {z | Lt y z} (PD.lt (PT.const _) (PT.var _)) ⟨d, hdy⟩
    refine ⟨m, y, hy, hm, fun z hz => ?_⟩
    by_contra hc
    exact hz (hm' z hc)

theorem p_lv : ∀ {n} {x : X}, P n x → Lv n x
  | 0, _, h => h.1
  | _ + 1, _, h => h.1

omit H in
theorem p_zr : ∀ {n} {x : X}, P n x → Zr x
  | 0, _, h => h.2
  | _ + 1, _, h => h.2.1

theorem ps_Cy (i : X) : PS (Cy i) := by
  by_cases h : ∃ n, Lv n i
  · obtain ⟨n, hn⟩ := h
    refine ((PD.sim (PT.var ()) (PT.const i)).and ((ps_P n).mem (PT.var ())).not).congr
      fun v => and_congr_right fun hs => not_congr ⟨fun h => ⟨n, h⟩, ?_⟩
    rintro ⟨m, hm⟩
    have : m = n := H.lv_inj (H.p_lv hm) (H.lv_sim hn (H.sim_symm hs))
    exact this ▸ hm
  · refine (PD.sim (PT.var ()) (PT.const i)).congr
      fun v => ⟨fun hs => ⟨hs, ?_⟩, fun h => h.1⟩
    rintro ⟨m, hm⟩
    exact h ⟨m, H.lv_sim (H.p_lv hm) hs⟩

theorem cy_eq {i j : X} (h : Sim i j) : Cy i = Cy j := by
  ext y
  exact and_congr_left fun _ => ⟨fun h' => H.sim_trans h' h,
    fun h' => H.sim_trans h' (H.sim_symm h)⟩

end Hier

/-- The properties of the assignment on the level of `i`. -/
structure Good (β : X → Set X) (i : X) : Prop where
  val : ∀ c ∈ Cy i, PS (β c) ∧ (β c).Nonempty ∧ β c ⊆ Cy i
  surj : ∀ A B : Set X, PS A → (∀ y ∈ A, Lt y i) → PS B → B.Nonempty → B ⊆ Cy i →
    ∃ c ∈ Cy i, (∀ y, E0 y c ↔ y ∈ A) ∧ β c = B
  inj : ∀ c ∈ Cy i, ∀ d ∈ Cy i, (∀ y, E0 y c ↔ E0 y d) → β c = β d → c = d
  conn : ∀ c ∈ Cy i, ∀ d ∈ Cy i,
    Relation.TransGen (fun y x => x ∈ Cy i ∧ y ∈ β x) d c

namespace Hier
variable (H : Hier X)
include H

theorem not_pure_of_not_zr {x : X} (h : ¬ Zr x) : ¬ Pure x := fun ⟨_, hn⟩ => h (p_zr hn)

theorem exists_good_at [Countable X] (i : X) : ∃ β : X → Set X, Good β i := by
  classical
  let C := {y // y ∈ Cy i}
  let ι := {A : Set X // PS A ∧ ∀ y ∈ A, Lt y i}
  let A : C → ι := fun c => ⟨{y | E0 y c.1}, ps_ext _,
    fun y hy => H.lt_of_lt_le (H.e_lt _ _ hy) c.2.1.1⟩
  let I : Set (Set C) := {B | PS (Subtype.val '' B)}
  have fibre : ∀ (a : ι) (l : List X), ∃ c : C, A c = a ∧ c.1 ∉ l := by
    intro a l
    obtain ⟨x, h1, h2, h3, h4⟩ := H.fib a.1 a.2.1 i a.2.2 l
    exact ⟨⟨x, h2, H.not_pure_of_not_zr h3⟩, Subtype.ext (Set.ext h4), fun h => h1 x h rfl⟩
  have hA : ∀ a, (A ⁻¹' {a}).Infinite := by
    intro a hfin
    obtain ⟨c, hc, hc'⟩ := fibre a (hfin.toFinset.toList.map Subtype.val)
    exact hc' (List.mem_map.2 ⟨c, by simpa using hc, rfl⟩)
  haveI : Nonempty C := by
    obtain ⟨c, -⟩ := fibre ⟨∅, ps_empty, by simp⟩ []
    exact ⟨c⟩
  have hI : I.Countable :=
    countable_PS.preimage_of_injOn (f := fun B : Set C => Subtype.val '' B)
      (Set.image_injective.2 Subtype.val_injective).injOn
  have huniv : Set.univ ∈ I := by
    change PS (Subtype.val '' (Set.univ : Set C))
    rw [Set.image_univ, Subtype.range_coe]
    exact H.ps_Cy i
  have hpair : ∀ h c : C, ({h, c} : Set C) ∈ I := by
    intro h c
    change PS (Subtype.val '' ({h, c} : Set C))
    rw [Set.image_pair]
    exact (PD.eq (PT.var ()) (PT.const h.1)).or (PD.eq (PT.var ()) (PT.const c.1))
  obtain ⟨β, h1, h2, h3, h4⟩ := assignment A hA I hI huniv hpair
  let β' : X → Set X := fun x => if hx : x ∈ Cy i then Subtype.val '' β ⟨x, hx⟩ else ∅
  have hβ' : ∀ c : C, β' c.1 = Subtype.val '' β c := fun c => dif_pos c.2
  refine ⟨β', ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [hβ' ⟨c, hc⟩]
    refine ⟨(h1 _).1, (h1 _).2.image _, ?_⟩
    rintro _ ⟨y, -, rfl⟩; exact y.2
  · intro S B hS hSi hB hBn hBC
    have hBi : Subtype.val '' (Subtype.val ⁻¹' B : Set C) = B := by
      rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.2 hBC
    obtain ⟨c, hc, hc'⟩ := h2 ⟨S, hS, hSi⟩ (Subtype.val ⁻¹' B)
      (show PS _ by rw [hBi]; exact hB) (by
        obtain ⟨b, hb⟩ := hBn; exact ⟨⟨b, hBC hb⟩, hb⟩)
    refine ⟨c.1, c.2, fun y => ?_, by rw [hβ', hc', hBi]⟩
    exact Set.ext_iff.1 (congrArg Subtype.val hc) y
  · intro c hc d hd hE hβ
    rw [hβ' ⟨c, hc⟩, hβ' ⟨d, hd⟩] at hβ
    exact congrArg Subtype.val (h3 ⟨c, hc⟩ ⟨d, hd⟩ (Subtype.ext (Set.ext hE))
      (Set.image_injective.2 Subtype.val_injective hβ))
  · intro c hc d hd
    have h5 := Relation.transGen_swap.2 (h4 ⟨c, hc⟩ ⟨d, hd⟩)
    refine TransGen_lift (Subtype.val : C → X) ?_ h5
    intro a b hab
    refine ⟨b.2, ?_⟩
    rw [hβ' b]
    exact ⟨a, hab, rfl⟩

theorem exists_good [Countable X] : ∃ β : X → Set X, ∀ i, Good β i := by
  classical
  choose b hb using H.exists_good_at
  let s : Setoid X := ⟨Sim, fun x => ⟨H.refl x, H.refl x⟩, H.sim_symm, H.sim_trans⟩
  let r : X → X := fun x => (Quotient.mk s x).out
  have hr : ∀ x, Sim (r x) x := fun x => Quotient.exact (s := s) (Quotient.out_eq _)
  have hr' : ∀ {x y}, Sim x y → r x = r y := fun {x y} h =>
    congrArg Quotient.out (Quotient.sound (s := s) h)
  refine ⟨fun x => b (r x) x, fun i => ?_⟩
  have hc : Cy (r i) = Cy i := H.cy_eq (hr i)
  have hg := hb (r i)
  have hβ : ∀ c ∈ Cy i, b (r c) c = b (r i) c := fun c hc => by rw [hr' hc.1]
  have hlt : ∀ y, Lt y i → Lt y (r i) := fun y h => H.lt_of_lt_le h (hr i).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c h
    have := hg.val c (hc ▸ h)
    rw [hc] at this
    simpa only [hβ c h] using this
  · intro A B h1 h2 h3 h4 h5
    obtain ⟨c, h6, h7, h8⟩ := hg.surj A B h1 (fun y hy => hlt y (h2 y hy)) h3 h4 (hc ▸ h5)
    rw [hc] at h6
    exact ⟨c, h6, h7, (hβ c h6).trans h8⟩
  · intro c h1 d h2 h3 h4
    simp only [hβ c h1, hβ d h2] at h4
    exact hg.inj c (hc ▸ h1) d (hc ▸ h2) h3 h4
  · intro c h1 d h2
    refine TransGen_lift id ?_ (hg.conn c (hc ▸ h1) d (hc ▸ h2))
    intro x y h
    rw [hc] at h
    refine ⟨h.1, ?_⟩
    change x ∈ b (r y) y
    rw [hβ y h.1]; exact h.2

end Hier

/-- Membership of the model. -/
def ins (β : X → Set X) (y x : X) : Prop := E0 y x ∨ (¬ Pure x ∧ y ∈ β x)

namespace Hier
variable (H : Hier X) {β : X → Set X} (G : ∀ i, Good β i)
include H G

theorem self_cy {x : X} (h : ¬ Pure x) : x ∈ Cy x := ⟨⟨H.refl x, H.refl x⟩, h⟩

theorem ins_cases {y x : X} (h : ins β y x) : Lt y x ∨ (y ∈ Cy x ∧ ¬ Pure x) := by
  rcases h with h | ⟨h, h'⟩
  · exact .inl (H.e_lt _ _ h)
  · exact .inr ⟨((G x).val x (H.self_cy G h)).2.2 h', h⟩

theorem ins_le {y x : X} (h : ins β y x) : Le y x := by
  rcases H.ins_cases G h with h | h
  · exact H.lt_le h
  · exact h.1.1.1

/-- Representation lemma, existence. -/
theorem rep_ex (S : Set X) (hS : PS S) : ∃ x, ∀ y, ins β y x ↔ y ∈ S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨i, hi⟩ := H.lv_ex 0
    obtain ⟨x, ⟨h1, h2, h3⟩, -⟩ := H.zer ∅ ps_empty i (by simp)
    have hp : Pure x := ⟨0, H.lv_sim hi (H.sim_symm h1), h2⟩
    exact ⟨x, fun y => by simp only [ins, h3, hp, not_true, false_and, or_false]⟩
  obtain ⟨r, hr, hmax⟩ := H.max S hS hne
  by_cases hp : ∃ p ∈ S, Sim p r ∧ Pure p
  · obtain ⟨p, hpS, hpr, n, hpn⟩ := hp
    obtain ⟨i, hi⟩ := H.lv_ex (n + 1)
    have hlt : ∀ y ∈ S, Lt y i := by
      obtain ⟨z, h1, h2, h3⟩ := hi
      have s := H.lv_uniq h1 (H.p_lv hpn)
      exact fun y hy => H.lt_of_le_lt (H.trans _ _ _ (hmax y hy) (H.trans _ _ _ hpr.2 s.2)) h2
    obtain ⟨x, ⟨h1, h2, h3⟩, -⟩ := H.zer S hS i hlt
    have hx : Pure x := ⟨n + 1, H.lv_sim hi (H.sim_symm h1), h2, p, (h3 p).2 hpS, hpn⟩
    exact ⟨x, fun y => by simp only [ins, h3, hx, not_true, false_and, or_false]⟩
  · have hB : {y | y ∈ S ∧ Sim y r} ⊆ Cy r := fun y hy => ⟨hy.2, fun h => hp ⟨y, hy.1, hy.2, h⟩⟩
    obtain ⟨c, hc, h1, h2⟩ := (G r).surj {y | y ∈ S ∧ Lt y r} {y | y ∈ S ∧ Sim y r}
      ((hS.mem (PT.var ())).and (PD.lt (PT.var ()) (PT.const r))) (fun y hy => hy.2)
      ((hS.mem (PT.var ())).and (PD.sim (PT.var ()) (PT.const r)))
      ⟨r, hr, H.refl r, H.refl r⟩ hB
    refine ⟨c, fun y => ?_⟩
    simp only [ins, h1, h2, hc.2, not_false_eq_true, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases H.lt_or_sim (hmax y h) with h' | h'
      · exact .inl ⟨h, h'⟩
      · exact .inr ⟨h, h'⟩

theorem pure_ins {x y : X} (h : Pure x) : ins β y x ↔ E0 y x := by simp [ins, h]

theorem pure_ne_cyc {x x' : X} (h : ∀ y, ins β y x ↔ ins β y x') (hx : Pure x) :
    Pure x' := by
  by_contra hx'
  obtain ⟨-, ⟨b, hb⟩, hsub⟩ := (G x').val x' (H.self_cy G hx')
  have hbx : E0 b x := (H.pure_ins G hx).1 ((h b).2 (.inr ⟨hx', hb⟩))
  have hbs := (hsub hb).1
  obtain ⟨n, hn⟩ := hx
  cases n with
  | zero => exact H.e_lt _ _ hbx (hn.1 b)
  | succ n =>
    obtain ⟨⟨z, h1, h2, h3⟩, -, p, hp, hpn⟩ := hn
    have hpx' : ins β p x' := (h p).1 (.inl hp)
    have hbp : Le b p := H.trans _ _ _ (h3 _ (H.e_lt _ _ hbx)) (H.lv_uniq h1 (H.p_lv hpn)).1
    rcases H.ins_cases G hpx' with h' | h'
    · exact h' (H.trans _ _ _ hbs.2 hbp)
    · exact h'.1.2 ⟨n, hpn⟩

/-- Representation lemma, uniqueness. -/
theorem rep_inj {x x' : X} (h : ∀ y, ins β y x ↔ ins β y x') : x = x' := by
  by_cases hx : Pure x
  · have hx' := H.pure_ne_cyc G h hx
    have hE : ∀ y, E0 y x ↔ E0 y x' := fun y => by
      rw [← H.pure_ins G hx, h, H.pure_ins G hx']
    have key : ∀ {a b : X} {n m : ℕ}, (∀ y, E0 y a ↔ E0 y b) → P n a → P m b → n ≤ m := by
      intro a b n m hE ha hb
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨-, -, p, hp, hpn⟩ := ha
        obtain ⟨k, hk, hk'⟩ := H.lv_below (H.p_lv hb) (H.e_lt _ _ ((hE p).1 hp))
        have := H.lv_inj hk' (H.p_lv hpn)
        omega
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hx'
    have hnm : n = m := le_antisymm (key hE hn hm) (key (fun y => (hE y).symm) hm hn)
    subst hnm
    have hs := H.lv_uniq (H.p_lv hn) (H.p_lv hm)
    obtain ⟨z, -, hz⟩ := H.zer {y | E0 y x} (ps_ext x) x fun y hy => H.e_lt _ _ hy
    rw [hz x ⟨⟨H.refl x, H.refl x⟩, p_zr hn, fun y => Iff.rfl⟩,
      hz x' ⟨H.sim_symm hs, p_zr hm, fun y => (hE y).symm⟩]
  · have hx' : ¬ Pure x' := fun h' => hx (H.pure_ne_cyc G (fun y => (h y).symm) h')
    have key : ∀ {a b : X}, (∀ y, ins β y a ↔ ins β y b) → ¬ Pure a → Le a b := by
      intro a b h ha
      obtain ⟨-, ⟨c, hc⟩, hsub⟩ := (G a).val a (H.self_cy G ha)
      exact H.trans _ _ _ (hsub hc).1.2 (H.ins_le G ((h c).1 (.inr ⟨ha, hc⟩)))
    have hs : Sim x x' := ⟨key h hx, key (fun y => (h y).symm) hx'⟩
    have hE : ∀ {a : X}, ¬ Pure a → ∀ y, E0 y a ↔ ins β y a ∧ Lt y a := by
      intro a ha y
      refine ⟨fun h => ⟨.inl h, H.e_lt _ _ h⟩, ?_⟩
      rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd (((G a).val a (H.self_cy G ha)).2.2 h.2).1.2 h'
    have hB : ∀ {a : X}, ¬ Pure a → ∀ y, y ∈ β a ↔ ins β y a ∧ Le a y := by
      intro a ha y
      refine ⟨fun h => ⟨.inr ⟨ha, h⟩, (((G a).val a (H.self_cy G ha)).2.2 h).1.2⟩, ?_⟩
      rintro ⟨h | h, h'⟩
      · exact absurd h' (H.e_lt _ _ h)
      · exact h.2
    have lt_iff : ∀ y, Lt y x ↔ Lt y x' := fun y =>
      ⟨fun h => H.lt_of_lt_le h hs.1, fun h => H.lt_of_lt_le h hs.2⟩
    have le_iff : ∀ y, Le x y ↔ Le x' y := fun y =>
      ⟨fun h => H.trans _ _ _ hs.2 h, fun h => H.trans _ _ _ hs.1 h⟩
    refine (G x').inj x ⟨hs, hx⟩ x' (H.self_cy G hx') (fun y => ?_) (Set.ext fun y => ?_)
    · rw [hE hx, hE hx', h, lt_iff]
    · rw [hB hx, hB hx', h, le_iff]

/-! ### Descendancy -/

theorem reach_le {y x : X} (h : Relation.TransGen (ins β) y x) : Le y x := by
  induction h with
  | single h => exact H.ins_le G h
  | tail _ h ih => exact H.trans _ _ _ ih (H.ins_le G h)

theorem reach_cyc {x : X} (hx : ¬ Pure x) (y : X) :
    Relation.TransGen (ins β) y x ↔ Lt y x ∨ y ∈ Cy x := by
  have conn : ∀ {c d : X}, c ∈ Cy x → d ∈ Cy x → Relation.TransGen (ins β) d c := by
    intro c d hc hd
    exact TransGen_lift (s := ins β) id (fun a b h => Or.inr ⟨h.1.2, h.2⟩) ((G x).conn c hc d hd)
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact (H.ins_cases G h).imp id And.left
    | head h _ ih =>
      rcases ih with ih | ih
      · exact .inl (H.lt_of_le_lt (H.ins_le G h) ih)
      · rcases H.ins_cases G h with h | h
        · exact .inl (H.lt_of_lt_le h ih.1.1)
        · exact .inr (H.cy_eq ih.1 ▸ h.1)
  · rintro (h | h)
    · obtain ⟨c, hc, h1, -⟩ := (G x).surj {y} (Cy x) (ps_single y)
        (by rintro z rfl; exact h) (H.ps_Cy x) ⟨x, H.self_cy G hx⟩ subset_rfl
      exact .head (.inl ((h1 y).2 rfl)) (conn (H.self_cy G hx) hc)
    · exact conn (H.self_cy G hx) h

theorem reach_pure {x : X} (hx : Pure x) (y : X) :
    Relation.TransGen (ins β) y x ↔ E0 y x ∨ ∃ z, E0 z x ∧ Relation.TransGen (ins β) y z := by
  constructor
  · intro h
    cases h with
    | single h => exact .inl ((H.pure_ins G hx).1 h)
    | tail h h' => exact .inr ⟨_, (H.pure_ins G hx).1 h', h⟩
  · rintro (h | ⟨z, h, h'⟩)
    · exact .single (.inl h)
    · exact h'.tail (.inl h)

/-- Descendancy restricted to standard levels below `n` is definable. -/
theorem pr_reach : ∀ n, PR fun y x : X => (∃ m < n, Lv m x) ∧ Relation.TransGen (ins β) y x
  | 0 => (PD.fls).congr fun v => by simp
  | n + 1 => by
    have ih := pr_reach n
    have hV : ∀ b : Bool, PT (X := X) fun v : Bool → X => v b := PT.var
    refine ((ih.app (hV false) (hV true)).or (((ps_Lv n).mem (hV true)).and
      ((((ps_P n).mem (hV true)).not.and ((PD.lt (hV false) (hV true)).or
        ((PD.sim (hV false) (hV true)).and ((ps_P n).mem (hV false)).not))).or
      (((ps_P n).mem (hV true)).and ((PD.e (hV false) (hV true)).or
        (PD.ex (Q := fun v z => E0 z (v true) ∧ ((∃ m < n, Lv m z) ∧
            Relation.TransGen (ins β) (v false) z))
          ((PD.e (PT.var _) (PT.var _)).and (ih.app (PT.var _) (PT.var none))))))))).congr ?_
    intro v
    generalize v false = y
    generalize v true = x
    simp only [Set.mem_ofPred_eq]
    have pure_iff : ∀ z, Lv n z → (P n z ↔ Pure z) := fun z hz =>
      ⟨fun h => ⟨n, h⟩, fun ⟨m, hm⟩ => H.lv_inj (H.p_lv hm) hz ▸ hm⟩
    by_cases hx : Lv n x
    · have h1 : ¬ ∃ m < n, Lv m x := fun ⟨m, hm, h⟩ => by
        have := H.lv_inj h hx; omega
      have h2 : ∃ m < n + 1, Lv m x := ⟨n, by omega, hx⟩
      simp only [h1, false_and, false_or, hx, true_and, h2]
      rw [pure_iff x hx]
      by_cases hp : Pure x
      · rw [H.reach_pure G hp]
        simp only [hp, not_true, false_and, false_or, true_and]
        refine or_congr_right (exists_congr fun z => and_congr_right fun hz => ?_)
        exact and_iff_right (H.lv_below hx (H.e_lt _ _ hz))
      · rw [H.reach_cyc G hp]
        simp only [hp, not_false_eq_true, true_and, false_and, or_false]
        refine or_congr_right (and_congr_right fun hs => not_congr ?_)
        exact pure_iff y (H.lv_sim hx (H.sim_symm hs))
    · have h1 : (∃ m < n + 1, Lv m x) ↔ ∃ m < n, Lv m x := by
        refine ⟨fun ⟨m, hm, h⟩ => ⟨m, ?_, h⟩, fun ⟨m, hm, h⟩ => ⟨m, by omega, h⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
        · exact h'
        · exact absurd h hx
      simp only [h1, hx, false_and, or_false]

theorem ps_reach (x : X) : PS {y | Relation.TransGen (ins β) y x} := by
  by_cases hx : Pure x
  · obtain ⟨n, hn⟩ := hx
    refine ((H.pr_reach G (n + 1)).app (PT.var ()) (PT.const x)).congr fun v => ?_
    exact and_iff_right ⟨n, by omega, H.p_lv hn⟩
  · refine ((PD.lt (PT.var ()) (PT.const x)).or ((H.ps_Cy x).mem (PT.var ()))).congr fun v => ?_
    exact (H.reach_cyc G hx _).symm

theorem exists_closure (x : X) : ∃ t, Tran (ins β) t ∧ (∀ z, ins β z x → ins β z t) ∧
    ∀ y, ins β y t ↔ Relation.TransGen (ins β) y x := by
  obtain ⟨t, ht⟩ := H.rep_ex G _ (H.ps_reach G x)
  refine ⟨t, fun u v huv hv => (ht u).2 (.head huv ((ht v).1 hv)),
    fun z hz => (ht z).2 (.single hz), ht⟩

theorem desc_iff (y x : X) : Desc (ins β) y x ↔ Relation.TransGen (ins β) y x := by
  constructor
  · intro h
    obtain ⟨t, h1, h2, h3⟩ := H.exists_closure G x
    exact (h3 y).1 (h t h1 h2)
  · intro h t ht hx
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact hx _ h
    | head h _ ih => exact ht _ _ h ih

/-- The disguised membership of the model is `E₀`. -/
theorem dis_iff (y x : X) : Dis (ins β) y x ↔ E0 y x := by
  unfold Dis
  rw [H.desc_iff G]
  constructor
  · rintro ⟨h | ⟨h, h'⟩, hn⟩
    · exact h
    · have hy := ((G x).val x (H.self_cy G h)).2.2 h'
      refine absurd ((H.reach_cyc G hy.2 x).2 (.inr ?_)) hn
      exact H.cy_eq hy.1 ▸ H.self_cy G h
  · exact fun h => ⟨.inl h, fun h' => H.e_lt _ _ h (H.reach_le G h')⟩
end Hier

/-! ### Inductive sets -/

/-- `s = y ∪ {y}`. -/
def IsSucc (m : X → X → Prop) (s y : X) : Prop := ∀ z, m z s ↔ m z y ∨ z = y

/-- `w` contains the empty set and is closed under successor. -/
def Inductive (m : X → X → Prop) (w : X) : Prop :=
  (∃ e, (∀ z, ¬ m z e) ∧ m e w) ∧ ∀ y, m y w → ∃ s, IsSucc m s y ∧ m s w

namespace Hier
variable (H : Hier X) {β : X → Set X} (G : ∀ i, Good β i)
include H G

theorem ps_mem (x : X) : PS {y | ins β y x} := by
  by_cases hx : Pure x
  · exact (ps_ext x).congr fun v => (H.pure_ins G hx).symm
  · refine ((ps_ext x).or (((G x).val x (H.self_cy G hx)).1)).congr fun v => ?_
    exact or_congr_right (and_iff_right hx).symm

theorem exists_succ (y : X) : ∃ s, IsSucc (ins β) s y :=
  H.rep_ex G {z | ins β z y ∨ z = y} ((H.ps_mem G y).or (PD.eq (PT.var ()) (PT.const y)))

theorem exists_inductive : ∃ w, Inductive (ins β) w := by
  obtain ⟨w, hw⟩ := H.rep_ex G Set.univ (PD.fls.not.congr fun _ => by simp)
  obtain ⟨e, he⟩ := H.rep_ex G ∅ ps_empty
  refine ⟨w, ⟨e, fun z h => (he z).1 h, (hw e).2 trivial⟩, fun y _ => ?_⟩
  obtain ⟨s, hs⟩ := H.exists_succ G y
  exact ⟨s, hs, (hw s).2 trivial⟩

/-- The successor of a cyclic element lies in the same component, and conversely. -/
theorem succ_cy {s y i : X} (hs : IsSucc (ins β) s y) (h : s ∈ Cy i) : y ∈ Cy i := by
  have hys : ins β y s := (hs y).2 (.inr rfl)
  obtain ⟨-, ⟨b, hb⟩, hsub⟩ := (G s).val s (H.self_cy G h.2)
  have hbs := hsub hb
  have hby : ins β b y ∨ b = y := (hs b).1 (.inr ⟨h.2, hb⟩)
  rcases hby with hby | rfl
  · rcases H.ins_cases G hby with h' | h'
    · exact absurd (H.trans _ _ _ (H.ins_le G hys) hbs.1.2) h'
    · exact ⟨H.sim_trans (H.sim_trans (H.sim_symm h'.1.1) hbs.1) h.1, h'.2⟩
  · exact H.cy_eq h.1 ▸ hbs

/-- Every inductive set can be shrunk to a smaller one, so none is least. -/
theorem no_least_inductive : ¬ ∃ w, Inductive (ins β) w ∧
    ∀ w', Inductive (ins β) w' → ∀ z, ins β z w → ins β z w' := by
  rintro ⟨w, ⟨⟨e, he, hew⟩, hsucc⟩, hleast⟩
  obtain ⟨r, hr, hmax⟩ := H.max _ (H.ps_mem G w) ⟨e, hew⟩
  have hr : ins β r w := hr
  -- an element of greatest level is cyclic
  have hrc : ¬ Pure r := by
    rintro ⟨n, hn⟩
    obtain ⟨s, hs, hsw⟩ := hsucc r hr
    have hrs : ins β r s := (hs r).2 (.inr rfl)
    rcases H.ins_cases G hrs with h | h
    · exact h (hmax s hsw)
    · exact h.1.2 ⟨n, hn⟩
  obtain ⟨w', hw'⟩ := H.rep_ex G {z | ins β z w ∧ ¬ z ∈ Cy r}
    ((H.ps_mem G w).and (PD.not (H.ps_Cy r)))
  have hind : Inductive (ins β) w' := by
    refine ⟨⟨e, he, (hw' e).2 ⟨hew, fun h => ?_⟩⟩, fun y hy => ?_⟩
    · obtain ⟨-, ⟨b, hb⟩, -⟩ := (G e).val e (H.self_cy G h.2)
      exact he b (.inr ⟨h.2, hb⟩)
    · obtain ⟨hyw, hyc⟩ := (hw' y).1 hy
      obtain ⟨s, hs, hsw⟩ := hsucc y hyw
      exact ⟨s, hs, (hw' s).2 ⟨hsw, fun h => hyc (H.succ_cy G hs h)⟩⟩
  exact ((hw' r).1 (hleast w' hind r hr)).2 (H.self_cy G hrc)

end Hier

/-- Sets defined by formulas of the language `{=, E₀}` are internal. -/
theorem pd_bounded {α : Type} {n : ℕ} (φ : Lset.BoundedFormula α n) :
    PD (X := X) (α := α ⊕ Fin n) fun v =>
      (letI := strOf (E0 (M := X)); φ.Realize (v ∘ .inl) (v ∘ .inr)) := by
  have pt : ∀ {n : ℕ} (t : Lset.Term (α ⊕ Fin n)), PT (X := X) (α := α ⊕ Fin n) fun v =>
      (letI := strOf (E0 (M := X)); t.realize (Sum.elim (v ∘ .inl) (v ∘ .inr))) := by
    intro n t
    cases t with
    | var a => exact ⟨.inl a, fun v => by cases a <;> rfl⟩
    | func f => exact f.elim
  induction φ with
  | falsum => exact PD.fls
  | equal s t => exact PD.eq (pt s) (pt t)
  | rel r ts => cases r; exact PD.e (pt (ts 0)) (pt (ts 1))
  | imp _ _ ih1 ih2 => exact ih1.imp ih2
  | @all k φ ih =>
    refine PD.all (Q := fun (v : α ⊕ Fin k → X) (x : X) => (letI := strOf (E0 (M := X));
      φ.Realize (v ∘ Sum.inl) (Fin.snoc (v ∘ Sum.inr) x : Fin (k + 1) → X))) ?_
    refine (ih.subst (α := Option (α ⊕ Fin k))
      (f := fun s w => w (Sum.elim (fun a => some (.inl a))
        (fun j => Fin.lastCases none (fun i => some (.inr i)) j) s))
      (fun s => PT.var _)).congr fun w => ?_
    refine iff_of_eq ?_
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

/-- **Main construction.** A countable hierarchy yields a model of `DST`. -/
theorem Hier.models [Countable X] (H : Hier X) :
    ∃ m : X → X → Prop, (letI := strOf m; X ⊨ DST) ∧ Dis m = E0 ∧
      (∃ w, Inductive m w) ∧ ¬ ∃ w, Inductive m w ∧ ∀ w', Inductive m w' → ∀ z, m z w → m z w' := by
  obtain ⟨β, G⟩ := H.exists_good
  refine ⟨ins β, (models_DST_iff _).2 ⟨?_, ?_, ?_, ?_⟩, ?_, H.exists_inductive G,
    H.no_least_inductive G⟩
  · exact fun x y h => H.rep_inj G h
  · intro x
    obtain ⟨t, h1, h2, -⟩ := H.exists_closure G x
    exact ⟨t, h1, h2⟩
  · intro k φ p
    have hE : Dis (ins β) = E0 := by funext y x; exact propext (H.dis_iff G y x)
    rw [hE]
    refine H.rep_ex G {y | Sat E0 φ (Sum.elim p fun _ => y)} ?_
    refine ((pd_bounded φ).subst (α := Unit)
      (f := fun s v => Sum.elim (Sum.elim p fun _ => v ()) (fun i : Fin 0 => i.elim0) s) ?_).congr
      fun v => ?_
    · rintro ((i | u) | j)
      · exact PT.const (p i)
      · exact PT.var ()
      · exact j.elim0
    · letI := strOf (E0 (M := X))
      have h1 : ∀ a b : Fin 0 → X, BoundedFormula.Realize φ (Sum.elim p fun _ => v ()) a ↔
          BoundedFormula.Realize φ (Sum.elim p fun _ => v ()) b := fun a b => by
        rw [Subsingleton.elim a b]
      exact h1 _ _
  · intro k φ p x hx hs z hz
    rw [H.desc_iff G] at hz
    induction hz using Relation.TransGen.head_induction_on with
    | single h => exact hs _ _ hx h
    | head h _ ih => exact hs _ _ ih h
  · funext y x; exact propext (H.dis_iff G y x)

end
end DST
