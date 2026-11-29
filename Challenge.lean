module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic

/-!
# Universal fourth-torsion three-character profiles
The 49-bin grid records the real and imaginary coordinates of sums of three
fourth roots of unity. Frequencies, not the complex values, are normalized.
The separating phase models give exactly 23 profiles, or 18 with no neutral
entry. Every ambient fourth-torsion triple reduces to a model, and every
model is realized on its finite character dual. Squared-magnitude formulas
require fourth-torsion only of differences. Rank-dependent profile tables,
graph isomorphism classification, a separate adjacency-eigenvalue theorem,
scientific originality and independent human review are not asserted.
-/

@[expose] public section

noncomputable section
namespace Couret.PalomarFourier

abbrev Phase := ZMod 4 × (ZMod 4 × ZMod 4)
abbrev GridHistogram := Fin 49 → ℚ
def rootReal (u : ZMod 4) : ℤ := ![1,0,-1,0] u
def rootImag (u : ZMod 4) : ℤ := ![0,1,0,-1] u
/-- Real-major 7 by 7 grid: 7*(real+3)+(imag+3). -/
def bin (p : Phase) : ℕ :=
  7 * (rootReal p.1 + rootReal p.2.1 + rootReal p.2.2 + 3).toNat +
    (rootImag p.1 + rootImag p.2.1 + rootImag p.2.2 + 3).toNat
def phaseHistogram (K : AddSubgroup Phase) : GridHistogram := fun b =>
  (Nat.card {p : K // bin p = b.val} : ℚ) / (Nat.card K : ℚ)
def separates (K : AddSubgroup Phase) : Prop :=
  (∃ p : Phase, p ∈ K ∧ p.1 ≠ p.2.1) ∧
  (∃ p : Phase, p ∈ K ∧ p.1 ≠ p.2.2) ∧
  (∃ p : Phase, p ∈ K ∧ p.2.1 ≠ p.2.2)
def noZero (K : AddSubgroup Phase) : Prop :=
  (∃ p : Phase, p ∈ K ∧ p.1 ≠ 0) ∧
  (∃ p : Phase, p ∈ K ∧ p.2.1 ≠ 0) ∧
  (∃ p : Phase, p ∈ K ∧ p.2.2 ≠ 0)
def profileCatalogue : Set GridHistogram :=
  {h | ∃ K : AddSubgroup Phase, separates K ∧ phaseHistogram K = h}
def loopFreeCatalogue : Set GridHistogram :=
  {h | ∃ K : AddSubgroup Phase, separates K ∧ noZero K ∧ phaseHistogram K = h}
def phaseSum (p : Phase) : ℂ :=
  Complex.I ^ p.1.val + Complex.I ^ p.2.1.val + Complex.I ^ p.2.2.val
def phaseFrequency (K : AddSubgroup Phase) (z : ℂ) : ℚ :=
  (Nat.card {p : K // phaseSum p = z} : ℚ) / (Nat.card K : ℚ)
variable {G : Type*} [AddCommGroup G] [Fintype G]
def complexFrequency (s : Fin 3 → G) (z : ℂ) : ℚ :=
  (Nat.card {χ : AddChar G ℂ // χ (s 0) + χ (s 1) + χ (s 2) = z} : ℚ) /
    (Fintype.card G : ℚ)
def differenceSubgroup (a b c : G) : AddSubgroup G := AddSubgroup.closure {b-a,c-a}
def powerMultiplicity (a b c : G) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun χ : AddChar G ℂ =>
    Complex.normSq (χ a + χ b + χ c) = t).card

/-- Exactly 23 normalized complex profiles occur on separating phase subgroups. -/
theorem phase_profile_count : Nat.card profileCatalogue = 23 := by
  sorry

/-- Exactly 18 profiles remain when no entry is the neutral element. -/
theorem loop_free_phase_profile_count : Nat.card loopFreeCatalogue = 18 := by
  sorry

/-- All sums lie in the 49-bin grid, which loses no distinctions between complex values. -/
theorem phase_grid_faithful (p q : Phase) :
    bin p < 49 ∧ bin q < 49 ∧ (phaseSum p = phaseSum q ↔ bin p = bin q) := by
  sorry

/-- Every distinct fourth-torsion triple in any finite abelian group has a separating phase model.
Only the three entries, not the whole ambient group, must be annihilated by four. -/
theorem ambient_phase_reduction (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (hinj : Function.Injective s) :
    ∃ K : AddSubgroup Phase, separates K ∧ ((∀ i, s i ≠ 0) → noZero K) ∧ ∀ z : ℂ,
      complexFrequency s z = phaseFrequency K z := by
  sorry

/-- Every separating phase subgroup is realized by a distinct fourth-torsion triple
on its finite character dual. This does not claim realization in every fixed group. -/
theorem phase_profile_realization (K : AddSubgroup Phase) (hsep : separates K) :
    ∃ s : Fin 3 → AddChar K ℂ, Function.Injective s ∧
      (∀ i, (4 : ℕ) • s i = 0) ∧ ∀ z : ℂ,
        complexFrequency s z = phaseFrequency K z := by
  sorry

/-- Coordinatewise nontrivial phase models have realizations with no neutral entry. -/
theorem loop_free_phase_profile_realization (K : AddSubgroup Phase)
    (hsep : separates K) (hnz : noZero K) :
    ∃ s : Fin 3 → AddChar K ℂ, Function.Injective s ∧
      (∀ i, (4 : ℕ) • s i = 0) ∧ (∀ i, s i ≠ 0) ∧ ∀ z : ℂ,
        complexFrequency s z = phaseFrequency K z := by
  sorry

/-- An embedding preserves normalized frequencies at every complex value, without torsion assumptions. -/
theorem frequency_embedding_invariance {H : Type*} [AddCommGroup H] [Fintype H]
    (f : G →+ H) (hf : Function.Injective f) (s : Fin 3 → G) (z : ℂ) :
    complexFrequency (f ∘ s) z = complexFrequency s z := by
  sorry

/-- Fourth-torsion differences of a distinct triple generate a subgroup of order 4, 8 or 16. -/
theorem difference_order_cases (a b c : G) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : (4 : ℕ) • (b-a) = 0) (hc : (4 : ℕ) • (c-a) = 0) :
    Nat.card (differenceSubgroup a b c) = 4 ∨
      Nat.card (differenceSubgroup a b c) = 8 ∨ Nat.card (differenceSubgroup a b c) = 16 := by
  sorry

/-- The three squared-magnitude multiplicities depend only on ambient order and difference-subgroup order.
Here only the differences must be annihilated by four; divisions are real divisions. -/
theorem power_multiplicity_formulas (a b c : G) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : (4 : ℕ) • (b-a) = 0) (hc : (4 : ℕ) • (c-a) = 0) :
    let N : ℝ := Fintype.card G
    let d : ℝ := Nat.card (differenceSubgroup a b c)
    (powerMultiplicity a b c 1 : ℝ) = N/2 + N/d ∧
      (powerMultiplicity a b c 5 : ℝ) = N/2 - 2*(N/d) ∧
      (powerMultiplicity a b c 9 : ℝ) = N/d := by
  sorry

end Couret.PalomarFourier
