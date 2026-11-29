module

public import Generalisation

@[expose] public section

namespace Couret.FourierThree

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def trivialCharacterCount (D : AddSubgroup G) : ℕ := by
  classical
  exact (Finset.univ.filter fun χ : AddChar G ℂ => ∀ x : D, χ (x : G) = 1).card

/-- Double character orthogonality counts the annihilator of any subgroup. -/
theorem trivialCharacterCount_mul (D : AddSubgroup G) :
    trivialCharacterCount D * Nat.card D = Fintype.card G := by
  classical
  let : Fintype D := Fintype.ofFinite D
  have hr (χ : AddChar G ℂ) :
      ∑ x : D, χ (x : G) =
        if (∀ x : D, χ (x : G) = 1) then (Fintype.card D : ℂ) else 0 := by
    let ψ : AddChar D ℂ := χ.compAddMonoidHom D.subtype
    have hz : ψ = 0 ↔ ∀ x : D, χ (x : G) = 1 := by
      constructor
      · intro h x
        have hh := congrArg (fun f : AddChar D ℂ => f x) h
        simpa [ψ] using hh
      · intro h
        ext x
        exact h x
    change ∑ x : D, ψ x = _
    simp only [AddChar.sum_eq_ite, hz]
  have hl : (∑ χ : AddChar G ℂ, ∑ x : D, χ (x : G)) =
      (trivialCharacterCount D : ℂ) * Fintype.card D := by
    simp_rw [hr]
    simp [trivialCharacterCount, Finset.sum_ite]
  have ht : (∑ χ : AddChar G ℂ, ∑ x : D, χ (x : G)) =
      (Fintype.card G : ℂ) := by
    rw [Finset.sum_comm]
    simp [AddChar.sum_apply_eq_ite]
  have hh : (trivialCharacterCount D : ℂ) * Fintype.card D = Fintype.card G :=
    hl.symm.trans ht
  have hn : trivialCharacterCount D * Fintype.card D = Fintype.card G := by
    exact_mod_cast hh
  simpa [Nat.card_eq_fintype_card] using hn

def differenceSubgroup (a b c : G) : AddSubgroup G :=
  AddSubgroup.closure {b - a, c - a}

lemma trivialOn_difference_iff (χ : AddChar G ℂ) (a b c : G) :
    (∀ x : differenceSubgroup a b c, χ (x : G) = 1) ↔
      χ (b - a) = 1 ∧ χ (c - a) = 1 := by
  constructor
  · intro h
    exact ⟨h ⟨b - a, AddSubgroup.subset_closure (by simp)⟩,
      h ⟨c - a, AddSubgroup.subset_closure (by simp)⟩⟩
  · rintro ⟨hb, hc⟩ x
    let E : AddSubgroup G :=
      { carrier := {g | χ g = 1}
        zero_mem' := χ.map_zero_eq_one
        add_mem' := by
          intro u v hu hv
          change χ u = 1 at hu
          change χ v = 1 at hv
          change χ (u + v) = 1
          rw [χ.map_add_eq_mul, hu, hv, mul_one]
        neg_mem' := by
          intro u hu
          change χ u = 1 at hu
          change χ (-u) = 1
          rw [χ.map_neg_eq_inv, hu, inv_one] }
    have hle : differenceSubgroup a b c ≤ E := by
      apply (AddSubgroup.closure_le E).mpr
      intro g hg
      rcases hg with rfl | hg
      · exact hb
      · have hg' : g = c - a := hg
        subst g
        exact hc
    exact hle x.property

noncomputable def powerMultiplicity (a b c : G) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun χ : AddChar G ℂ =>
    Complex.normSq (χ a + χ b + χ c) = t).card

theorem maximalMultiplicity_mul (a b c : G)
    (hb : (4 : ℕ) • (b - a) = 0) (hc : (4 : ℕ) • (c - a) = 0) :
    powerMultiplicity a b c 9 * Nat.card (differenceSubgroup a b c) =
      Fintype.card G := by
  classical
  have h : powerMultiplicity a b c 9 = trivialCharacterCount (differenceSubgroup a b c) := by
    unfold powerMultiplicity trivialCharacterCount
    congr 1
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      character_maximal_iff χ a b c hb hc, trivialOn_difference_iff]
  rw [h]
  exact trivialCharacterCount_mul _

noncomputable def valueCount {I : Type*} [Fintype I] (f : I → ℝ) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => f i = t).card

private lemma threeValue_counts {I : Type*} [Fintype I] (f : I → ℝ)
    (hf : ∀ i, f i = 1 ∨ f i = 5 ∨ f i = 9)
    (hs : ∑ i, f i = 3 * (Fintype.card I : ℝ)) :
    let n := valueCount f
    (n 1 : ℝ) = (Fintype.card I : ℝ) / 2 + n 9 ∧
      (n 5 : ℝ) = (Fintype.card I : ℝ) / 2 - 2 * n 9 := by
  classical
  dsimp only
  let n := valueCount f
  have hi (t : ℝ) : (∑ i, if f i = t then (1 : ℝ) else 0) = (n t : ℝ) := by
    simp [n, valueCount]
  have ht : (n 1 : ℝ) + n 5 + n 9 = Fintype.card I := by
    have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => show
      (if f i = 1 then (1 : ℝ) else 0) + (if f i = 5 then 1 else 0) +
        (if f i = 9 then 1 else 0) = 1 from by
      rcases hf i with h | h | h <;> norm_num [h])
    simpa only [Finset.sum_add_distrib, hi, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ] using h
  have hw : (n 1 : ℝ) + 5 * n 5 + 9 * n 9 = 3 * Fintype.card I := by
    have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => show
      (if f i = 1 then (1 : ℝ) else 0) + 5 * (if f i = 5 then 1 else 0) +
        9 * (if f i = 9 then 1 else 0) = f i from by
      rcases hf i with h | h | h <;> norm_num [h])
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hi, hs] using h
  change (n 1 : ℝ) = _ ∧ (n 5 : ℝ) = _
  constructor <;> linarith

/-- Complete real-valued multiplicity formulas in terms of the size of the
subgroup of differences; divisions here are real divisions, not truncation. -/
theorem character_power_multiplicities (a b c : G)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : (4 : ℕ) • (b - a) = 0) (hc : (4 : ℕ) • (c - a) = 0) :
    let N : ℝ := Fintype.card G
    let d : ℝ := Nat.card (differenceSubgroup a b c)
    (powerMultiplicity a b c 1 : ℝ) = N / 2 + N / d ∧
    (powerMultiplicity a b c 5 : ℝ) = N / 2 - 2 * (N / d) ∧
    (powerMultiplicity a b c 9 : ℝ) = N / d := by
  classical
  dsimp only
  have hd : (Nat.card (differenceSubgroup a b c) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (differenceSubgroup a b c)).ne'
  have hm := maximalMultiplicity_mul a b c hb hc
  have hm' : (powerMultiplicity a b c 9 : ℝ) * Nat.card (differenceSubgroup a b c) =
      Fintype.card G := by exact_mod_cast hm
  have h9 : (powerMultiplicity a b c 9 : ℝ) =
      (Fintype.card G : ℝ) / Nat.card (differenceSubgroup a b c) :=
    (eq_div_iff hd).mpr hm'
  have hsum : (∑ χ : AddChar G ℂ, Complex.normSq (χ a + χ b + χ c)) =
      3 * (Fintype.card (AddChar G ℂ) : ℝ) := by
    simpa only [AddChar.card_eq] using character_power_sum a b c hab hac hbc
  have hcounts := threeValue_counts (fun χ : AddChar G ℂ =>
    Complex.normSq (χ a + χ b + χ c)) (fun χ => character_power_profile χ a b c hb hc) hsum
  change (powerMultiplicity a b c 1 : ℝ) =
      (Fintype.card (AddChar G ℂ) : ℝ) / 2 + powerMultiplicity a b c 9 ∧
    (powerMultiplicity a b c 5 : ℝ) =
      (Fintype.card (AddChar G ℂ) : ℝ) / 2 - 2 * powerMultiplicity a b c 9 at hcounts
  simp only [AddChar.card_eq] at hcounts
  exact ⟨hcounts.1.trans (by rw [h9]), hcounts.2.trans (by rw [h9]), h9⟩

#print axioms trivialCharacterCount_mul
#print axioms character_power_multiplicities

end Couret.FourierThree
