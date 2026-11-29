module

public import OrderFour

@[expose] public section

noncomputable section
namespace Couret.FourierThree

variable {G : Type*} [AddCommGroup G] [Fintype G]
local instance : DecidableEq G := Classical.decEq G

abbrev AllDifferencePair :=
  {p : G × G // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2}

/-- Reuses the counting argument of OrderFour.nonzeroDistinctPair_count. -/
theorem allDifferencePair_count :
    Nat.card (AllDifferencePair (G := G)) =
      (Fintype.card G - 1) * (Fintype.card G - 2) := by
  classical
  let e : AllDifferencePair (G := G) ≃
      Σ x : {x : G // x ≠ 0}, {y : G // y ≠ 0 ∧ y ≠ (x : G)} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1, p.2.2.2.symm⟩⟩
      invFun := fun p => ⟨((p.1 : G), (p.2 : G)), p.1.2, p.2.2.1, p.2.2.2.symm⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have hc (x : {x : G // x ≠ 0}) :
      Nat.card {y : G // y ≠ 0 ∧ y ≠ (x : G)} = Fintype.card G - 2 := by
    have he : (Finset.univ.filter fun y : G => y ≠ 0 ∧ y ≠ (x : G)) =
        Finset.univ \ {0, (x : G)} := by ext y; simp
    have htwo : ({0, (x : G)} : Finset G).card = 2 := by simp [Ne.symm x.property]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, he,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, htwo]
  have hz : Nat.card {x : G // x ≠ 0} = Fintype.card G - 1 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [hc]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, hz]
  simp

theorem differencePair_partition (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Nat.card (DifferencePair (G := G) 4) + Nat.card (DifferencePair (G := G) 8) +
      Nat.card (DifferencePair (G := G) 16) =
      (Fintype.card G - 1) * (Fintype.card G - 2) := by
  classical
  let A := Finset.univ.filter fun p : G × G => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2
  let F (d : ℕ) := A.filter fun p => Nat.card (AddSubgroup.closure {p.1, p.2}) = d
  have he : A = F 4 ∪ (F 8 ∪ F 16) := by
    ext p
    simp only [F, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hh := (Finset.mem_filter.mp hp).2
      have hc := differenceSubgroup_card_cases (0 : G) p.1 p.2
        hh.1.symm hh.2.1.symm hh.2.2 (by simpa using hfour p.1) (by simpa using hfour p.2)
      simp only [differenceSubgroup, sub_zero] at hc
      rcases hc with h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · rintro (h | h | h) <;> exact h.1
  have hd (d e : ℕ) (hde : d ≠ e) : Disjoint (F d) (F e) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hde ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hc := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd 4 8 (by decide), hd 4 16 (by decide)⟩),
    Finset.card_union_of_disjoint (hd 8 16 (by decide))] at hc
  have hF (d : ℕ) : (F d).card = Nat.card (DifferencePair (G := G) d) := by
    simp [F, A, DifferencePair, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter, and_assoc]
  have hA : A.card = Nat.card (AllDifferencePair (G := G)) := by
    simp [A, AllDifferencePair, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hA, allDifferencePair_count, hF 4, hF 8, hF 16] at hc
  omega

private lemma torsion_bounds_of_nonzero_double
    (hfour : ∀ x : G, (4 : ℕ) • x = 0) (x : G) (hx : (2 : ℕ) • x ≠ 0) :
    2 ≤ twoTorsionSize (G := G) ∧ 2 * twoTorsionSize (G := G) ≤ Fintype.card G := by
  classical
  let Z := Finset.univ.filter fun y : G => (2 : ℕ) • y = 0
  let X := Finset.univ.filter fun y : G => (2 : ℕ) • y = (2 : ℕ) • x
  have hz : Z.card = twoTorsionSize (G := G) := by
    simp [Z, twoTorsionSize, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : ({0, (2 : ℕ) • x} : Finset G) ⊆ Z := by
    intro z h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · simp [Z]
    · simp [Z, ← mul_nsmul, hfour]
  have hlow := Finset.card_le_card hsub
  have htwo : ({0, (2 : ℕ) • x} : Finset G).card = 2 := by simp [Ne.symm hx]
  rw [htwo, hz] at hlow
  let e : {y : G // (2 : ℕ) • y = (2 : ℕ) • x} ≃
      {z : G // (2 : ℕ) • z = 0} :=
    { toFun := fun y => ⟨(y : G) - x, by rw [nsmul_sub, y.property, sub_self]⟩
      invFun := fun z => ⟨(z : G) + x, by rw [nsmul_add, z.property, zero_add]⟩
      left_inv := by intro y; apply Subtype.ext; simp
      right_inv := by intro z; apply Subtype.ext; simp }
  have hX : X.card = twoTorsionSize (G := G) := by
    have h := Nat.card_congr e
    simpa [X, twoTorsionSize, Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  have hd : Disjoint Z X := by
    apply Finset.disjoint_left.mpr
    intro y hy hz'
    exact hx ((Finset.mem_filter.mp hz').2.symm.trans (Finset.mem_filter.mp hy).2)
  have hhi := Finset.card_le_card (Finset.subset_univ (Z ∪ X))
  rw [Finset.card_union_of_disjoint hd, hz, hX, Finset.card_univ] at hhi
  exact ⟨hlow, by omega⟩

theorem order_eight_pair_count (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Nat.card (DifferencePair (G := G) 8) =
      3 * (twoTorsionSize (G := G) - 2) * (Fintype.card G - twoTorsionSize (G := G)) := by
  have hp := differencePair_partition hfour
  rw [order_four_pair_count hfour, order_sixteen_pair_count hfour] at hp
  by_cases hall : ∀ x : G, (2 : ℕ) • x = 0
  · have hm : twoTorsionSize (G := G) = Fintype.card G := by
      simp [twoTorsionSize, Nat.card_eq_fintype_card, Fintype.card_subtype, hall]
    simp only [hm, Nat.sub_self, mul_zero, zero_add] at hp ⊢
    omega
  · push_neg at hall
    obtain ⟨x, hx⟩ := hall
    obtain ⟨hm, hn⟩ := torsion_bounds_of_nonzero_double hfour x hx
    have hnm : twoTorsionSize (G := G) ≤ Fintype.card G := by omega
    have hn2 : 2 ≤ Fintype.card G := by omega
    have e1 : Fintype.card G - 1 + 1 = Fintype.card G := by omega
    have e2 : Fintype.card G - 2 + 2 = Fintype.card G := by omega
    have e3 : twoTorsionSize (G := G) - 1 + 1 = twoTorsionSize (G := G) := by omega
    have e4 : twoTorsionSize (G := G) - 2 + 2 = twoTorsionSize (G := G) := by omega
    have e5 : Fintype.card G - twoTorsionSize (G := G) + twoTorsionSize (G := G) = Fintype.card G := by omega
    have e6 : Fintype.card G - 2 * twoTorsionSize (G := G) + 2 * twoTorsionSize (G := G) = Fintype.card G := by omega
    nlinarith

theorem order_eight_support_count (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    6 * Nat.card (UnorderedSupport (G := G) 8) =
      Fintype.card G * (3 * (twoTorsionSize (G := G) - 2) *
        (Fintype.card G - twoTorsionSize (G := G))) := by
  rw [support_count_reduction, order_eight_pair_count hfour]

theorem order_eight_support_count_div (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Nat.card (UnorderedSupport (G := G) 8) =
      (Fintype.card G * (3 * (twoTorsionSize (G := G) - 2) *
        (Fintype.card G - twoTorsionSize (G := G)))) / 6 := by
  calc
    _ = (6 * Nat.card (UnorderedSupport (G := G) 8)) / 6 := by omega
    _ = _ := by rw [order_eight_support_count hfour]

#print axioms allDifferencePair_count
#print axioms differencePair_partition
#print axioms order_eight_pair_count
#print axioms order_eight_support_count
#print axioms order_eight_support_count_div

end Couret.FourierThree
