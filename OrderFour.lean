module

public import OrderSixteen

@[expose] public section

noncomputable section

namespace Couret.FourierThree

variable {G : Type*} [AddCommGroup G]

private lemma nsmul_mod_annihilated (n : ℕ) (x : G) (hx : n • x = 0) (m : ℕ) :
    (m % n) • x = m • x := by
  calc
    (m % n) • x = (m % n) • x + (m / n) • (n • x) := by rw [hx, smul_zero, add_zero]
    _ = (m % n + n * (m / n)) • x := by rw [add_nsmul, mul_nsmul]
    _ = m • x := by rw [Nat.mod_add_div]

def torsionCyclicHom (n : ℕ) [NeZero n] (x : G) (hx : n • x = 0) : ZMod n →+ G where
  toFun z := z.val • x
  map_zero' := by simp
  map_add' u v := by simp only [ZMod.val_add, nsmul_mod_annihilated n x hx, add_nsmul]

lemma four_torsion_points_distinct (x : G) (hx4 : (4 : ℕ) • x = 0)
    (hx2 : (2 : ℕ) • x ≠ 0) :
    x ≠ 0 ∧ (2 : ℕ) • x ≠ -x ∧ x ≠ (2 : ℕ) • x ∧ x ≠ -x := by
  have hx : x ≠ 0 := by intro h; apply hx2; simp [h]
  have h23 : (2 : ℕ) • x ≠ -x := by
    intro h
    have h3 : (3 : ℕ) • x = 0 := by
      calc
        (3 : ℕ) • x = (2 : ℕ) • x + x := by abel
        _ = 0 := by rw [h, neg_add_cancel]
    apply hx
    calc
      x = (4 : ℕ) • x - (3 : ℕ) • x := by abel
      _ = 0 := by rw [hx4, h3, sub_self]
  have h12 : x ≠ (2 : ℕ) • x := by
    intro h
    have hh := congrArg (fun z : G => z - x) h
    apply hx
    simpa [two_nsmul] using hh.symm
  have h13 : x ≠ -x := by
    intro h
    apply hx2
    calc
      (2 : ℕ) • x = x + x := by abel
      _ = x + -x := congrArg (fun z : G => x + z) h
      _ = 0 := add_neg_cancel x
  exact ⟨hx, h23, h12, h13⟩

variable [Fintype G]
local instance : DecidableEq G := Classical.decEq G

private lemma closure_card_four_of_dvd (x y : G)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hd : Nat.card (AddSubgroup.closure {x, y}) ∣ 4) :
    Nat.card (AddSubgroup.closure {x, y}) = 4 := by
  have hge := differenceSubgroup_card_ge_three (0 : G) x y hx.symm hy.symm hxy
  simp only [differenceSubgroup, sub_zero] at hge
  have hm : Nat.card (AddSubgroup.closure {x, y}) ∈ Nat.divisors 4 :=
    Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have hs : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hs] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

lemma elementary_pair_card_four (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hx2 : (2 : ℕ) • x = 0) (hy2 : (2 : ℕ) • y = 0) :
    Nat.card (AddSubgroup.closure {x, y}) = 4 := by
  let fx := torsionCyclicHom 2 x hx2
  let fy := torsionCyclicHom 2 y hy2
  let f : ZMod 2 × ZMod 2 →+ G :=
    { toFun := fun z => fx z.1 + fy z.2
      map_zero' := by simp
      map_add' := by intro u v; simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  have hxr : x ∈ f.range := by
    refine ⟨(1, 0), ?_⟩
    norm_num [f, fx, fy, torsionCyclicHom, ZMod.val_one_eq_one_mod]
  have hyr : y ∈ f.range := by
    refine ⟨(0, 1), ?_⟩
    norm_num [f, fx, fy, torsionCyclicHom, ZMod.val_one_eq_one_mod]
  have hle : AddSubgroup.closure {x, y} ≤ f.range := by
    apply (AddSubgroup.closure_le f.range).mpr
    intro z hz
    rcases hz with rfl | hz
    · exact hxr
    · have hz' : z = y := hz
      subst z
      exact hyr
  have hd := (AddSubgroup.card_dvd_of_le hle).trans (AddSubgroup.card_range_dvd f)
  apply closure_card_four_of_dvd x y hx hy hxy
  simpa [Nat.card_eq_fintype_card] using hd

lemma cyclic_pair_card_four (x y : G) (hx4 : (4 : ℕ) • x = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hyform : y = (2 : ℕ) • x ∨ y = -x) :
    Nat.card (AddSubgroup.closure {x, y}) = 4 := by
  let f := torsionCyclicHom 4 x hx4
  have hxr : x ∈ f.range := by
    refine ⟨1, ?_⟩
    norm_num [f, torsionCyclicHom, ZMod.val_one_eq_one_mod]
  have hyr : y ∈ f.range := by
    rcases hyform with rfl | rfl
    · exact f.range.nsmul_mem hxr 2
    · exact f.range.neg_mem hxr
  have hle : AddSubgroup.closure {x, y} ≤ f.range := by
    apply (AddSubgroup.closure_le f.range).mpr
    intro z hz
    rcases hz with rfl | hz
    · exact hxr
    · have hz' : z = y := hz
      subst z
      exact hyr
  have hd := (AddSubgroup.card_dvd_of_le hle).trans (AddSubgroup.card_range_dvd f)
  apply closure_card_four_of_dvd x y hx hy hxy
  simpa [Nat.card_eq_fintype_card] using hd

lemma order_four_generator_alternatives (x y : G)
    (hx4 : (4 : ℕ) • x = 0) (hx2 : (2 : ℕ) • x ≠ 0)
    (hy : y ≠ 0) (hxy : x ≠ y)
    (hd : Nat.card (AddSubgroup.closure {x, y}) = 4) :
    y = (2 : ℕ) • x ∨ y = -x := by
  classical
  let D := AddSubgroup.closure {x, y}
  let : Fintype D := Fintype.ofFinite D
  let a : D := ⟨x, AddSubgroup.subset_closure (by simp)⟩
  let b : D := ⟨y, AddSubgroup.subset_closure (by simp)⟩
  have ha4 : (4 : ℕ) • a = 0 := by apply Subtype.ext; exact hx4
  have ha2 : (2 : ℕ) • a ≠ 0 := by
    intro h
    exact hx2 (congrArg (fun z : D => (z : G)) h)
  obtain ⟨ha, h23, h12, h13⟩ := four_torsion_points_distinct a ha4 ha2
  have hc : ({0, a, (2 : ℕ) • a, -a} : Finset D).card = 4 := by
    simp [ha, ha2, h23, h12, h13, Ne.symm ha, Ne.symm ha2]
  have hdc : Fintype.card D = 4 := by simpa [Nat.card_eq_fintype_card, D] using hd
  have he : ({0, a, (2 : ℕ) • a, -a} : Finset D) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hdc, hc]
  have hb : b ∈ ({0, a, (2 : ℕ) • a, -a} : Finset D) := by rw [he]; exact Finset.mem_univ _
  have hb' : y = 0 ∨ y = x ∨ y = (2 : ℕ) • x ∨ y = -x := by
    simpa [a, b, Subtype.ext_iff] using hb
  rcases hb' with h | h | h | h
  · exact (hy h).elim
  · exact (hxy h.symm).elim
  · exact Or.inl h
  · exact Or.inr h

/-- The three cyclic families and the elementary-abelian family exhaust type four. -/
theorem pair_generates_four_iff (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hx4 : (4 : ℕ) • x = 0) (hy4 : (4 : ℕ) • y = 0) :
    Nat.card (AddSubgroup.closure {x, y}) = 4 ↔
      ((2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) ∨
      ((2 : ℕ) • x ≠ 0 ∧ y = (2 : ℕ) • x) ∨
      ((2 : ℕ) • x ≠ 0 ∧ y = -x) ∨
      ((2 : ℕ) • y ≠ 0 ∧ x = (2 : ℕ) • y) := by
  constructor
  · intro hd
    by_cases hx2 : (2 : ℕ) • x = 0
    · by_cases hy2 : (2 : ℕ) • y = 0
      · exact Or.inl ⟨hx2, hy2⟩
      · have hd' : Nat.card (AddSubgroup.closure {y, x}) = 4 := by
          simpa [Set.pair_comm] using hd
        rcases order_four_generator_alternatives y x hy4 hy2 hx hxy.symm hd' with h | h
        · exact Or.inr (Or.inr (Or.inr ⟨hy2, h⟩))
        · exfalso
          apply hy2
          simpa [h] using hx2
    · rcases order_four_generator_alternatives x y hx4 hx2 hy hxy hd with h | h
      · exact Or.inr (Or.inl ⟨hx2, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx2, h⟩))
  · rintro (h | h | h | h)
    · exact elementary_pair_card_four x y hx hy hxy h.1 h.2
    · exact cyclic_pair_card_four x y hx4 hx hy hxy (Or.inl h.2)
    · exact cyclic_pair_card_four x y hx4 hx hy hxy (Or.inr h.2)
    · have hd := cyclic_pair_card_four y x hy4 hy hx hxy.symm (Or.inl h.2)
      simpa [Set.pair_comm] using hd

private lemma nonzeroDistinctPair_count {H : Type*} [Fintype H] [Zero H] :
    Nat.card {p : H × H // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2} =
      (Fintype.card H - 1) * (Fintype.card H - 2) := by
  classical
  let e : {p : H × H // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2} ≃
      Σ x : {x : H // x ≠ 0}, {y : H // y ≠ 0 ∧ y ≠ (x : H)} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1, p.2.2.2.symm⟩⟩
      invFun := fun p => ⟨((p.1 : H), (p.2 : H)), p.1.2, p.2.2.1, p.2.2.2.symm⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have hc (x : {x : H // x ≠ 0}) :
      Nat.card {y : H // y ≠ 0 ∧ y ≠ (x : H)} = Fintype.card H - 2 := by
    have he : (Finset.univ.filter fun y : H => y ≠ 0 ∧ y ≠ (x : H)) =
        Finset.univ \ {0, (x : H)} := by ext y; simp
    have htwo : ({0, (x : H)} : Finset H).card = 2 := by simp [Ne.symm x.property]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, he,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, htwo]
  have hz : Nat.card {x : H // x ≠ 0} = Fintype.card H - 1 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [hc]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, hz]
  simp

abbrev ElementaryPair := {p : G × G // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
  (2 : ℕ) • p.1 = 0 ∧ (2 : ℕ) • p.2 = 0}

abbrev OrderFourElement := {x : G // (2 : ℕ) • x ≠ 0}

theorem elementaryPair_count :
    Nat.card (ElementaryPair (G := G)) =
      (twoTorsionSize (G := G) - 1) * (twoTorsionSize (G := G) - 2) := by
  classical
  let H := (doublingHom (G := G)).ker
  let : Fintype H := Fintype.ofFinite H
  let e : ElementaryPair (G := G) ≃
      {p : H × H // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2} :=
    { toFun := fun p => ⟨(⟨p.1.1, p.2.2.2.2.1⟩, ⟨p.1.2, p.2.2.2.2.2⟩),
        (by intro h; exact p.2.1 (congrArg (fun z : H => (z : G)) h)),
        (by intro h; exact p.2.2.1 (congrArg (fun z : H => (z : G)) h)),
        (by intro h; exact p.2.2.2.1 (congrArg (fun z : H => (z : G)) h))⟩
      invFun := fun p => ⟨((p.1.1 : G), (p.1.2 : G)),
        (by intro h; exact p.2.1 (Subtype.ext h)),
        (by intro h; exact p.2.2.1 (Subtype.ext h)),
        (by intro h; exact p.2.2.2 (Subtype.ext h)),
        p.1.1.property, p.1.2.property⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have hm : Fintype.card H = twoTorsionSize (G := G) := by
    change Fintype.card H = Nat.card H
    exact Nat.card_eq_fintype_card.symm
  rw [Nat.card_congr e, nonzeroDistinctPair_count, hm]

def cyclicOrderedPair (i : Fin 3) (x : G) : G × G :=
  ![(x, (2 : ℕ) • x), (x, -x), ((2 : ℕ) • x, x)] i

lemma cyclicOrderedPair_props (hfour : ∀ x : G, (4 : ℕ) • x = 0)
    (i : Fin 3) (x : G) (hx2 : (2 : ℕ) • x ≠ 0) :
    let p := cyclicOrderedPair i x
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
      Nat.card (AddSubgroup.closure {p.1, p.2}) = 4 ∧
      ¬ ((2 : ℕ) • p.1 = 0 ∧ (2 : ℕ) • p.2 = 0) := by
  obtain ⟨hx, h23, h12, h13⟩ := four_torsion_points_distinct x (hfour x) hx2
  fin_cases i
  · change x ≠ 0 ∧ (2 : ℕ) • x ≠ 0 ∧ x ≠ (2 : ℕ) • x ∧ _
    exact ⟨hx, hx2, h12, cyclic_pair_card_four x _ (hfour x) hx hx2 h12 (Or.inl rfl),
      fun h => hx2 h.1⟩
  · change x ≠ 0 ∧ -x ≠ 0 ∧ x ≠ -x ∧ _
    exact ⟨hx, neg_ne_zero.mpr hx, h13,
      cyclic_pair_card_four x _ (hfour x) hx (neg_ne_zero.mpr hx) h13 (Or.inr rfl),
      fun h => hx2 h.1⟩
  · change (2 : ℕ) • x ≠ 0 ∧ x ≠ 0 ∧ (2 : ℕ) • x ≠ x ∧ _
    have hd := cyclic_pair_card_four x _ (hfour x) hx hx2 h12 (Or.inl rfl)
    exact ⟨hx2, hx, h12.symm, by
      change Nat.card (AddSubgroup.closure {(2 : ℕ) • x, x}) = 4
      rw [Set.pair_comm]
      exact hd, fun h => hx2 h.2⟩

private lemma cyclicOrderedPair_injective (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Function.Injective (fun p : Fin 3 × OrderFourElement (G := G) =>
      cyclicOrderedPair p.1 (p.2 : G)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hx := x.property
  have hy := y.property
  have h1 := congrArg (fun p : G × G => (2 : ℕ) • p.1) h
  have h2 := congrArg (fun p : G × G => (2 : ℕ) • p.2) h
  fin_cases i <;> fin_cases j <;>
    simp_all [cyclicOrderedPair, Subtype.ext_iff, nsmul_neg, ← mul_nsmul, hfour]

def typeFourPairMap (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    ElementaryPair (G := G) ⊕ (Fin 3 × OrderFourElement (G := G)) → DifferencePair (G := G) 4
  | Sum.inl p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1,
      elementary_pair_card_four _ _ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2⟩
  | Sum.inr p => by
      have hp := cyclicOrderedPair_props hfour p.1 (p.2 : G) p.2.property
      exact ⟨cyclicOrderedPair p.1 (p.2 : G), hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

private lemma typeFourPairMap_injective (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Function.Injective (typeFourPairMap hfour) := by
  rintro (p | p) (q | q) h
  · have hraw : p.1 = q.1 := congrArg (fun z => z.1) h
    exact congrArg Sum.inl (Subtype.ext hraw)
  · have hraw : p.1 = cyclicOrderedPair q.1 (q.2 : G) := congrArg (fun z => z.1) h
    exfalso
    apply (cyclicOrderedPair_props hfour q.1 (q.2 : G) q.2.property).2.2.2.2
    have hp : (2 : ℕ) • p.1.1 = 0 ∧ (2 : ℕ) • p.1.2 = 0 :=
      ⟨p.2.2.2.2.1, p.2.2.2.2.2⟩
    simpa only [hraw] using hp
  · have hraw : cyclicOrderedPair p.1 (p.2 : G) = q.1 := congrArg (fun z => z.1) h
    exfalso
    apply (cyclicOrderedPair_props hfour p.1 (p.2 : G) p.2.property).2.2.2.2
    have hq : (2 : ℕ) • q.1.1 = 0 ∧ (2 : ℕ) • q.1.2 = 0 :=
      ⟨q.2.2.2.2.1, q.2.2.2.2.2⟩
    simpa only [← hraw] using hq
  · have hraw : cyclicOrderedPair p.1 (p.2 : G) = cyclicOrderedPair q.1 (q.2 : G) :=
      congrArg (fun z => z.1) h
    exact congrArg Sum.inr (cyclicOrderedPair_injective hfour hraw)

private lemma typeFourPairMap_surjective (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Function.Surjective (typeFourPairMap hfour) := by
  intro p
  rcases (pair_generates_four_iff p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1
    (hfour _) (hfour _)).mp p.2.2.2.2 with h | h | h | h
  · exact ⟨Sum.inl ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, h.1, h.2⟩, rfl⟩
  · refine ⟨Sum.inr (0, ⟨p.1.1, h.1⟩), ?_⟩
    apply Subtype.ext
    change (p.1.1, (2 : ℕ) • p.1.1) = p.1
    exact Prod.ext rfl h.2.symm
  · refine ⟨Sum.inr (1, ⟨p.1.1, h.1⟩), ?_⟩
    apply Subtype.ext
    change (p.1.1, -p.1.1) = p.1
    exact Prod.ext rfl h.2.symm
  · refine ⟨Sum.inr (2, ⟨p.1.2, h.1⟩), ?_⟩
    apply Subtype.ext
    change ((2 : ℕ) • p.1.2, p.1.2) = p.1
    exact Prod.ext h.2.symm rfl

theorem order_four_pair_count (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Nat.card (DifferencePair (G := G) 4) =
      3 * (Fintype.card G - twoTorsionSize (G := G)) +
      (twoTorsionSize (G := G) - 1) * (twoTorsionSize (G := G) - 2) := by
  classical
  let e := Equiv.ofBijective (typeFourPairMap hfour)
    ⟨typeFourPairMap_injective hfour, typeFourPairMap_surjective hfour⟩
  have hc : Nat.card (OrderFourElement (G := G)) = Fintype.card G - twoTorsionSize (G := G) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, twoTorsionSize]
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_prod, elementaryPair_count, hc]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

theorem order_four_support_count (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    6 * Nat.card (UnorderedSupport (G := G) 4) =
      Fintype.card G * (3 * (Fintype.card G - twoTorsionSize (G := G)) +
        (twoTorsionSize (G := G) - 1) * (twoTorsionSize (G := G) - 2)) := by
  rw [support_count_reduction, order_four_pair_count hfour]

theorem order_four_support_count_div (hfour : ∀ x : G, (4 : ℕ) • x = 0) :
    Nat.card (UnorderedSupport (G := G) 4) =
      (Fintype.card G * (3 * (Fintype.card G - twoTorsionSize (G := G)) +
        (twoTorsionSize (G := G) - 1) * (twoTorsionSize (G := G) - 2))) / 6 := by
  calc
    _ = (6 * Nat.card (UnorderedSupport (G := G) 4)) / 6 := by omega
    _ = _ := by rw [order_four_support_count hfour]

#print axioms pair_generates_four_iff
#print axioms elementaryPair_count
#print axioms order_four_pair_count
#print axioms order_four_support_count
#print axioms order_four_support_count_div

end Couret.FourierThree
