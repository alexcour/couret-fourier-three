module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic

@[expose] public section

/-! First formal layer of the exponent-four research programme.
This file proves the permitted squared magnitudes and their maximal-value criterion.
It does not yet prove the multiplicity formula or the universal catalogue. -/

namespace Couret.FourierThree

lemma fourthRoot_cases (z : ℂ) (hz : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have hf : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    calc
      _ = (z ^ 2 - 1) * (z ^ 2 - Complex.I ^ 2) := by ring
      _ = z ^ 4 - 1 := by rw [Complex.I_sq]; ring
      _ = 0 := by rw [hz]; ring
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hf
  tauto

lemma fourthRoot_power_profile (u v : ℂ) (hu : u ^ 4 = 1) (hv : v ^ 4 = 1) :
    Complex.normSq (1 + u + v) = 1 ∨
      Complex.normSq (1 + u + v) = 5 ∨ Complex.normSq (1 + u + v) = 9 := by
  rcases fourthRoot_cases u hu with rfl | rfl | rfl | rfl <;>
    rcases fourthRoot_cases v hv with rfl | rfl | rfl | rfl <;>
    norm_num [Complex.normSq_apply]

lemma fourthRoot_maximal_iff (u v : ℂ) (hu : u ^ 4 = 1) (hv : v ^ 4 = 1) :
    Complex.normSq (1 + u + v) = 9 ↔ u = 1 ∧ v = 1 := by
  rcases fourthRoot_cases u hu with rfl | rfl | rfl | rfl <;>
    rcases fourthRoot_cases v hv with rfl | rfl | rfl | rfl <;>
    norm_num [Complex.normSq_apply, Complex.ext_iff]

variable {G : Type*} [AddCommGroup G]

lemma character_fourthRoot (χ : AddChar G ℂ) (x : G) (hx : (4 : ℕ) • x = 0) :
    χ x ^ 4 = 1 := by
  rw [← χ.map_nsmul_eq_pow, hx, χ.map_zero_eq_one]

variable [Finite G]

lemma character_normSq (χ : AddChar G ℂ) (a : G) : Complex.normSq (χ a) = 1 := by
  change RCLike.normSq (χ a) = 1
  rw [RCLike.normSq_eq_def', χ.norm_apply]
  norm_num

lemma anchored_normSq (χ : AddChar G ℂ) (a b c : G) :
    Complex.normSq (χ a + χ b + χ c) =
      Complex.normSq (1 + χ (b - a) + χ (c - a)) := by
  have hb : χ b = χ a * χ (b - a) := by
    rw [← χ.map_add_eq_mul]
    congr 1
    abel
  have hc : χ c = χ a * χ (c - a) := by
    rw [← χ.map_add_eq_mul]
    congr 1
    abel
  have hf : χ a + χ b + χ c = χ a * (1 + χ (b - a) + χ (c - a)) := by
    rw [hb, hc]
    ring
  rw [hf, Complex.normSq_mul, character_normSq, one_mul]

/-- No rank or size bound is imposed on the finite abelian ambient group.
Only the two differences need to be annihilated by four. Distinctness is not
needed for this restriction on values. -/
theorem character_power_profile (χ : AddChar G ℂ) (a b c : G)
    (hb : (4 : ℕ) • (b - a) = 0) (hc : (4 : ℕ) • (c - a) = 0) :
    Complex.normSq (χ a + χ b + χ c) = 1 ∨
      Complex.normSq (χ a + χ b + χ c) = 5 ∨
      Complex.normSq (χ a + χ b + χ c) = 9 := by
  rw [anchored_normSq]
  exact fourthRoot_power_profile _ _ (character_fourthRoot χ _ hb)
    (character_fourthRoot χ _ hc)

/-- The maximal squared magnitude means that the character is trivial on
both differences, hence on their generated subgroup. -/
theorem character_maximal_iff (χ : AddChar G ℂ) (a b c : G)
    (hb : (4 : ℕ) • (b - a) = 0) (hc : (4 : ℕ) • (c - a) = 0) :
    Complex.normSq (χ a + χ b + χ c) = 9 ↔
      χ (b - a) = 1 ∧ χ (c - a) = 1 := by
  rw [anchored_normSq]
  exact fourthRoot_maximal_iff _ _ (character_fourthRoot χ _ hb)
    (character_fourthRoot χ _ hc)

#print axioms character_power_profile
#print axioms character_maximal_iff

lemma character_normSq_expansion (χ : AddChar G ℂ) (a b c : G) :
    Complex.normSq (χ a + χ b + χ c) =
      3 + 2 * (χ (a - b)).re + 2 * (χ (a - c)).re + 2 * (χ (b - c)).re := by
  simp only [Complex.normSq_add, character_normSq, add_mul, Complex.add_re,
    ← χ.map_neg_eq_conj, ← χ.map_add_eq_mul, ← sub_eq_add_neg]
  ring

/-- Orthogonality determines the first moment without any exponent restriction. -/
theorem character_power_sum [Fintype G] (a b c : G)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ χ : AddChar G ℂ, Complex.normSq (χ a + χ b + χ c) =
      3 * (Fintype.card G : ℝ) := by
  classical
  have hsum (x : G) (hx : x ≠ 0) : ∑ χ : AddChar G ℂ, (χ x).re = 0 := by
    have h := congrArg Complex.re (AddChar.sum_apply_eq_ite (α := G) x)
    simpa [hx] using h
  simp_rw [character_normSq_expansion]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum _ (sub_ne_zero.mpr hab), hsum _ (sub_ne_zero.mpr hac),
    hsum _ (sub_ne_zero.mpr hbc)]
  simp [AddChar.card_eq, mul_comm]

#print axioms character_power_sum

end Couret.FourierThree
