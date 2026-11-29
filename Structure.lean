module

public import Multiplicity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace Couret.FourierThree

variable {G : Type*} [AddCommGroup G]

private lemma nsmul_mod_four (x : G) (hx : (4 : ℕ) • x = 0) (n : ℕ) :
    (n % 4) • x = n • x := by
  have hn : n = n % 4 + (n / 4) * 4 := by omega
  calc
    (n % 4) • x = (n % 4) • x + (n / 4) • ((4 : ℕ) • x) := by
      rw [hx, smul_zero, add_zero]
    _ = (n % 4 + (n / 4) * 4) • x := by
      rw [add_nsmul, mul_nsmul, smul_comm (n / 4) (4 : ℕ) x]
    _ = n • x := by rw [← hn]

def fourTorsionPairHom (x y : G) (hx : (4 : ℕ) • x = 0) (hy : (4 : ℕ) • y = 0) :
    ZMod 4 × ZMod 4 →+ G where
  toFun z := z.1.val • x + z.2.val • y
  map_zero' := by simp
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add,
      nsmul_mod_four x hx, nsmul_mod_four y hy, add_nsmul]
    abel

lemma fourTorsionPairHom_range (x y : G)
    (hx : (4 : ℕ) • x = 0) (hy : (4 : ℕ) • y = 0) :
    (fourTorsionPairHom x y hx hy).range = AddSubgroup.closure {x, y} := by
  let f := fourTorsionPairHom x y hx hy
  have hxmem : x ∈ f.range := by
    refine ⟨(1, 0), ?_⟩
    norm_num [f, fourTorsionPairHom, ZMod.val_one_eq_one_mod]
  have hymem : y ∈ f.range := by
    refine ⟨(0, 1), ?_⟩
    norm_num [f, fourTorsionPairHom, ZMod.val_one_eq_one_mod]
  change f.range = _
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact (AddSubgroup.closure {x, y}).add_mem
      ((AddSubgroup.closure {x, y}).nsmul_mem (AddSubgroup.subset_closure (by simp)) z.1.val)
      ((AddSubgroup.closure {x, y}).nsmul_mem (AddSubgroup.subset_closure (by simp)) z.2.val)
  · apply (AddSubgroup.closure_le f.range).mpr
    intro g hg
    rcases hg with rfl | hg
    · exact hxmem
    · have hg' : g = y := hg
      subst g
      exact hymem

variable [Fintype G]

theorem differenceSubgroup_card_dvd_sixteen (a b c : G)
    (hb : (4 : ℕ) • (b - a) = 0) (hc : (4 : ℕ) • (c - a) = 0) :
    Nat.card (differenceSubgroup a b c) ∣ 16 := by
  have h := AddSubgroup.card_range_dvd (fourTorsionPairHom (b - a) (c - a) hb hc)
  rw [fourTorsionPairHom_range] at h
  simpa [differenceSubgroup, Nat.card_eq_fintype_card] using h

lemma differenceSubgroup_card_ge_three (a b c : G)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ Nat.card (differenceSubgroup a b c) := by
  classical
  let D := differenceSubgroup a b c
  let : Fintype D := Fintype.ofFinite D
  let x : D := ⟨b - a, AddSubgroup.subset_closure (by simp)⟩
  let y : D := ⟨c - a, AddSubgroup.subset_closure (by simp)⟩
  have hx : x ≠ 0 := by
    intro h
    have h' : b - a = 0 := congrArg (fun z : D => (z : G)) h
    exact (sub_ne_zero.mpr hab.symm) h'
  have hy : y ≠ 0 := by
    intro h
    have h' : c - a = 0 := congrArg (fun z : D => (z : G)) h
    exact (sub_ne_zero.mpr hac.symm) h'
  have hxy : x ≠ y := by
    intro h
    have h' : b - a = c - a := congrArg (fun z : D => (z : G)) h
    apply hbc
    simpa only [sub_add_cancel] using congrArg (fun z : G => z + a) h'
  have ht : ({0, x, y} : Finset D).card = 3 := by
    simp [hxy, Ne.symm hx, Ne.symm hy]
  have h := Finset.card_le_card (Finset.subset_univ ({0, x, y} : Finset D))
  rw [ht, Finset.card_univ] at h
  simpa [Nat.card_eq_fintype_card, D] using h

/-- The three possible orders follow from a quotient of C4 × C4 and
the three distinct elements 0, b-a, c-a in the subgroup. -/
theorem differenceSubgroup_card_cases (a b c : G)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : (4 : ℕ) • (b - a) = 0) (hc : (4 : ℕ) • (c - a) = 0) :
    Nat.card (differenceSubgroup a b c) = 4 ∨
    Nat.card (differenceSubgroup a b c) = 8 ∨
    Nat.card (differenceSubgroup a b c) = 16 := by
  have hd := differenceSubgroup_card_dvd_sixteen a b c hb hc
  have hge := differenceSubgroup_card_ge_three a b c hab hac hbc
  have hm : Nat.card (differenceSubgroup a b c) ∈ Nat.divisors 16 :=
    Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have hs : Nat.divisors 16 = {1, 2, 4, 8, 16} := by decide
  rw [hs] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

/-- Every squared-magnitude histogram is one of these three explicit profiles.
All equalities count characters; they do not identify graph isomorphism classes. -/
theorem character_power_three_profiles (a b c : G)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : (4 : ℕ) • (b - a) = 0) (hc : (4 : ℕ) • (c - a) = 0) :
    let N : ℝ := Fintype.card G
    ((powerMultiplicity a b c 1 : ℝ) = 3 * N / 4 ∧
      (powerMultiplicity a b c 5 : ℝ) = 0 ∧
      (powerMultiplicity a b c 9 : ℝ) = N / 4) ∨
    ((powerMultiplicity a b c 1 : ℝ) = 5 * N / 8 ∧
      (powerMultiplicity a b c 5 : ℝ) = N / 4 ∧
      (powerMultiplicity a b c 9 : ℝ) = N / 8) ∨
    ((powerMultiplicity a b c 1 : ℝ) = 9 * N / 16 ∧
      (powerMultiplicity a b c 5 : ℝ) = 3 * N / 8 ∧
      (powerMultiplicity a b c 9 : ℝ) = N / 16) := by
  have hm := character_power_multiplicities a b c hab hac hbc hb hc
  dsimp only at hm ⊢
  rcases differenceSubgroup_card_cases a b c hab hac hbc hb hc with hd | hd | hd
  · left
    simp only [hd, Nat.cast_ofNat] at hm
    exact ⟨by linarith [hm.1], by linarith [hm.2.1], hm.2.2⟩
  · right; left
    simp only [hd, Nat.cast_ofNat] at hm
    exact ⟨by linarith [hm.1], by linarith [hm.2.1], hm.2.2⟩
  · right; right
    simp only [hd, Nat.cast_ofNat] at hm
    exact ⟨by linarith [hm.1], by linarith [hm.2.1], hm.2.2⟩

#print axioms differenceSubgroup_card_cases
#print axioms character_power_three_profiles

end Couret.FourierThree
