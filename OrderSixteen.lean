module

public import SupportCounting

@[expose] public section

noncomputable section

namespace Couret.FourierThree

variable {G : Type*} [AddCommGroup G]

theorem fourTorsionPairHom_injective_iff (x y : G)
    (hx : (4 : ℕ) • x = 0) (hy : (4 : ℕ) • y = 0) :
    Function.Injective (fourTorsionPairHom x y hx hy) ↔
      (2 : ℕ) • x ≠ 0 ∧ (2 : ℕ) • y ≠ 0 ∧ (2 : ℕ) • x ≠ (2 : ℕ) • y := by
  constructor
  · intro hf
    have h1 := hf.ne (by decide : ((2, 0) : ZMod 4 × ZMod 4) ≠ 0)
    have h2 := hf.ne (by decide : ((0, 2) : ZMod 4 × ZMod 4) ≠ 0)
    have h3 := hf.ne (by decide : ((2, 0) : ZMod 4 × ZMod 4) ≠ (0, 2))
    norm_num [fourTorsionPairHom, ZMod.val_ofNat] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hsum : (2 : ℕ) • x + (2 : ℕ) • y ≠ 0 := by
      intro h
      apply h3
      calc
        (2 : ℕ) • x = (2 : ℕ) • x + (4 : ℕ) • y := by rw [hy, add_zero]
        _ = ((2 : ℕ) • x + (2 : ℕ) • y) + (2 : ℕ) • y := by abel
        _ = (2 : ℕ) • y := by rw [h, zero_add]
    have hx6 : (6 : ℕ) • x = (2 : ℕ) • x := by
      calc
        (6 : ℕ) • x = (4 : ℕ) • x + (2 : ℕ) • x := by abel
        _ = (2 : ℕ) • x := by rw [hx, zero_add]
    have hy6 : (6 : ℕ) • y = (2 : ℕ) • y := by
      calc
        (6 : ℕ) • y = (4 : ℕ) • y + (2 : ℕ) • y := by abel
        _ = (2 : ℕ) • y := by rw [hy, zero_add]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨i, j⟩ hz
    change (Fin.val (i : Fin 4)) • x + (Fin.val (j : Fin 4)) • y = 0 at hz
    fin_cases i <;> fin_cases j <;>
      norm_num at hz ⊢
    all_goals try rfl
    all_goals
      have hz2 := congrArg (fun z : G => (2 : ℕ) • z) hz
      norm_num [nsmul_add, ← mul_nsmul, hx, hy, hx6, hy6] at hz2
      first
        | exact (h1 hz).elim
        | exact (h2 hz).elim
        | exact (hsum hz).elim
        | exact (h1 hz2).elim
        | exact (h2 hz2).elim
        | exact (hsum hz2).elim

variable [Fintype G]
local instance : DecidableEq G := Classical.decEq G

private lemma pairHom_injective_iff_card (f : ZMod 4 × ZMod 4 →+ G) :
    Function.Injective f ↔ Nat.card f.range = 16 := by
  classical
  let : Fintype f.range := Fintype.ofFinite _
  constructor
  · intro hf
    have e : (ZMod 4 × ZMod 4) ≃ f.range := Equiv.ofInjective f hf
    calc
      Nat.card f.range = Nat.card (ZMod 4 × ZMod 4) := (Nat.card_congr e).symm
      _ = 16 := by norm_num [Nat.card_eq_fintype_card]
  · intro h
    have hr : Fintype.card f.range = 16 := by
      rw [← Nat.card_eq_fintype_card]
      exact h
    have hc : Fintype.card f.range = Fintype.card (ZMod 4 × ZMod 4) := by
      simpa using hr
    let e : f.range ≃ (ZMod 4 × ZMod 4) := Fintype.equivOfCardEq hc
    have hs : Function.Surjective (e ∘ f.rangeRestrict) :=
      e.surjective.comp f.rangeRestrict_surjective
    have hi : Function.Injective (e ∘ f.rangeRestrict) :=
      (Finite.injective_iff_surjective).mpr hs
    intro a b hab
    apply hi
    exact congrArg e (Subtype.ext hab)

theorem pair_generates_sixteen_iff (x y : G)
    (hx : (4 : ℕ) • x = 0) (hy : (4 : ℕ) • y = 0) :
    Nat.card (AddSubgroup.closure {x, y}) = 16 ↔
      (2 : ℕ) • x ≠ 0 ∧ (2 : ℕ) • y ≠ 0 ∧ (2 : ℕ) • x ≠ (2 : ℕ) • y := by
  rw [← fourTorsionPairHom_range x y hx hy, ← pairHom_injective_iff_card,
    fourTorsionPairHom_injective_iff]

def doublingHom : G →+ G where
  toFun x := (2 : ℕ) • x
  map_zero' := by simp
  map_add' x y := by simp only [nsmul_add]

def twoTorsionSize : ℕ := Nat.card {x : G // (2 : ℕ) • x = 0}

private lemma zero_double_fiber_card :
    (Finset.univ.filter fun x : G => (2 : ℕ) • x = 0).card = twoTorsionSize (G := G) := by
  classical
  simp [twoTorsionSize, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma double_fiber_card (x : G) :
    (Finset.univ.filter fun y : G => (2 : ℕ) • y = (2 : ℕ) • x).card =
      twoTorsionSize (G := G) := by
  classical
  let e : {y : G // (2 : ℕ) • y = (2 : ℕ) • x} ≃
      {z : G // (2 : ℕ) • z = 0} :=
    { toFun := fun y => ⟨(y : G) - x, by rw [nsmul_sub, y.property, sub_self]⟩
      invFun := fun z => ⟨(z : G) + x, by rw [nsmul_add, z.property, zero_add]⟩
      left_inv := by intro y; apply Subtype.ext; simp
      right_inv := by intro z; apply Subtype.ext; simp }
  have h : Nat.card {y : G // (2 : ℕ) • y = (2 : ℕ) • x} =
      twoTorsionSize (G := G) := Nat.card_congr e
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h

private lemma nonzero_double_card :
    Nat.card {x : G // (2 : ℕ) • x ≠ 0} = Fintype.card G - twoTorsionSize (G := G) := by
  classical
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, twoTorsionSize]

private lemma admissible_second_card (x : G) (hx : (2 : ℕ) • x ≠ 0) :
    Nat.card {y : G // (2 : ℕ) • y ≠ 0 ∧ (2 : ℕ) • y ≠ (2 : ℕ) • x} =
      Fintype.card G - 2 * twoTorsionSize (G := G) := by
  classical
  let Z := Finset.univ.filter fun y : G => (2 : ℕ) • y = 0
  let X := Finset.univ.filter fun y : G => (2 : ℕ) • y = (2 : ℕ) • x
  have hd : Disjoint Z X := by
    apply Finset.disjoint_left.mpr
    intro y hz hy
    have hz' : (2 : ℕ) • y = 0 := (Finset.mem_filter.mp hz).2
    have hy' : (2 : ℕ) • y = (2 : ℕ) • x := (Finset.mem_filter.mp hy).2
    exact hx (hy'.symm.trans hz')
  have hc : (Z ∪ X).card = 2 * twoTorsionSize (G := G) := by
    rw [Finset.card_union_of_disjoint hd]
    rw [show Z.card = twoTorsionSize (G := G) from zero_double_fiber_card,
      show X.card = twoTorsionSize (G := G) from double_fiber_card x]
    omega
  have he : (Finset.univ.filter fun y : G =>
      (2 : ℕ) • y ≠ 0 ∧ (2 : ℕ) • y ≠ (2 : ℕ) • x) = Finset.univ \ (Z ∪ X) := by
    ext y
    simp [Z, X]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, he,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc]

abbrev DoubledPair :=
  {p : G × G // (2 : ℕ) • p.1 ≠ 0 ∧ (2 : ℕ) • p.2 ≠ 0 ∧
    (2 : ℕ) • p.1 ≠ (2 : ℕ) • p.2}

private def doubledPairEquiv : DoubledPair (G := G) ≃
    Σ x : {x : G // (2 : ℕ) • x ≠ 0},
      {y : G // (2 : ℕ) • y ≠ 0 ∧ (2 : ℕ) • y ≠ (2 : ℕ) • (x : G)} where
  toFun p := ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1, p.2.2.2.symm⟩⟩
  invFun p := ⟨((p.1 : G), (p.2 : G)), p.1.2, p.2.2.1, p.2.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem doubledPair_count :
    Nat.card (DoubledPair (G := G)) =
      (Fintype.card G - twoTorsionSize (G := G)) *
      (Fintype.card G - 2 * twoTorsionSize (G := G)) := by
  classical
  rw [Nat.card_congr doubledPairEquiv, Nat.card_sigma]
  have hc (x : {x : G // (2 : ℕ) • x ≠ 0}) :
      Nat.card {y : G // (2 : ℕ) • y ≠ 0 ∧ (2 : ℕ) • y ≠ (2 : ℕ) • (x : G)} =
        Fintype.card G - 2 * twoTorsionSize (G := G) :=
    admissible_second_card (G := G) (x : G) x.property
  simp_rw [hc]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, nonzero_double_card]
  simp

def sixteenPairEquiv (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    DifferencePair (G := G) 16 ≃ DoubledPair (G := G) where
  toFun p := ⟨p.1, (pair_generates_sixteen_iff _ _ (hfour _) (hfour _)).mp p.2.2.2.2⟩
  invFun p := ⟨p.1,
    (by intro h; apply p.2.1; simp [h]),
    (by intro h; apply p.2.2.1; simp [h]),
    (by intro h; apply p.2.2.2; rw [h]),
    (pair_generates_sixteen_iff _ _ (hfour _) (hfour _)).mpr p.2⟩
  left_inv p := rfl
  right_inv p := rfl

/-- Closed order-16 pair count, with natural-number differences. -/
theorem order_sixteen_pair_count (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Nat.card (DifferencePair (G := G) 16) =
      (Fintype.card G - twoTorsionSize (G := G)) *
      (Fintype.card G - 2 * twoTorsionSize (G := G)) := by
  rw [Nat.card_congr (sixteenPairEquiv hfour), doubledPair_count]

theorem order_sixteen_support_count (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    6 * Nat.card (UnorderedSupport (G := G) 16) =
      Fintype.card G * (Fintype.card G - twoTorsionSize (G := G)) *
      (Fintype.card G - 2 * twoTorsionSize (G := G)) := by
  rw [support_count_reduction, order_sixteen_pair_count hfour, Nat.mul_assoc]

theorem order_sixteen_support_count_div (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Nat.card (UnorderedSupport (G := G) 16) =
      (Fintype.card G * (Fintype.card G - twoTorsionSize (G := G)) *
      (Fintype.card G - 2 * twoTorsionSize (G := G))) / 6 := by
  calc
    _ = (6 * Nat.card (UnorderedSupport (G := G) 16)) / 6 := by omega
    _ = _ := by rw [order_sixteen_support_count hfour]

#print axioms pair_generates_sixteen_iff
#print axioms doubledPair_count
#print axioms order_sixteen_pair_count
#print axioms order_sixteen_support_count
#print axioms order_sixteen_support_count_div

end Couret.FourierThree
