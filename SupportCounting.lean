module

public import Structure
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

noncomputable section

namespace Couret.FourierThree

variable {G : Type*} [AddCommGroup G] [Fintype G]
local instance : DecidableEq G := Classical.decEq G

/-- An intrinsic definition: all differences between members of the support. -/
def supportDifferenceSubgroup (s : Finset G) : AddSubgroup G :=
  AddSubgroup.closure {z | ∃ x ∈ s, ∃ y ∈ s, z = x - y}

omit [Fintype G] in
theorem supportDifferenceSubgroup_triple (a b c : G) :
    supportDifferenceSubgroup {a, b, c} = differenceSubgroup a b c := by
  let D := differenceSubgroup a b c
  have hb : b - a ∈ D := AddSubgroup.subset_closure (by simp)
  have hc : c - a ∈ D := AddSubgroup.subset_closure (by simp)
  have hm (x : G) (hx : x ∈ ({a, b, c} : Finset G)) : x - a ∈ D := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · exact hb
    · exact hc
  apply le_antisymm
  · apply (AddSubgroup.closure_le D).mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    have h := D.sub_mem (hm x hx) (hm y hy)
    change x - y ∈ D
    have he : x - y = (x - a) - (y - a) := by abel
    rw [he]
    exact h
  · apply (AddSubgroup.closure_le (supportDifferenceSubgroup {a, b, c})).mpr
    intro z hz
    rcases hz with rfl | hz
    · exact AddSubgroup.subset_closure ⟨b, by simp, a, by simp, rfl⟩
    · have hz' : z = c - a := hz
      subst z
      exact AddSubgroup.subset_closure ⟨c, by simp, a, by simp, rfl⟩

omit [Fintype G] in
theorem differenceSubgroup_swap_anchor (a b c : G) :
    differenceSubgroup a b c = differenceSubgroup b a c := by
  rw [← supportDifferenceSubgroup_triple, ← supportDifferenceSubgroup_triple]
  congr 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

omit [Fintype G] in
theorem differenceSubgroup_translate (a b c t : G) :
    differenceSubgroup (t + a) (t + b) (t + c) = differenceSubgroup a b c := by
  have hb : t + b - (t + a) = b - a := by abel
  have hc : t + c - (t + a) = c - a := by abel
  simp only [differenceSubgroup, hb, hc]

abbrev DifferencePair (d : ℕ) :=
  {p : G × G // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
    Nat.card (AddSubgroup.closure {p.1, p.2}) = d}

abbrev OrderedSupport (d : ℕ) :=
  {t : G × G × G // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    Nat.card (differenceSubgroup t.1 t.2.1 t.2.2) = d}

abbrev UnorderedSupport (d : ℕ) :=
  {s : Finset G // s.card = 3 ∧ Nat.card (supportDifferenceSubgroup s) = d}

def anchoredSupportEquiv (d : ℕ) : OrderedSupport (G := G) d ≃ G × DifferencePair (G := G) d where
  toFun t := (t.1.1, ⟨(t.1.2.1 - t.1.1, t.1.2.2 - t.1.1),
    sub_ne_zero.mpr t.2.1.symm, sub_ne_zero.mpr t.2.2.1.symm,
    (by intro h; apply t.2.2.2.1; simpa using congrArg (fun z => z + t.1.1) h),
    t.2.2.2.2⟩)
  invFun p := ⟨(p.1, p.1 + p.2.1.1, p.1 + p.2.1.2),
    (by intro h; apply p.2.2.1; have h' := congrArg (fun z => z - p.1) h
        simpa using h'.symm),
    (by intro h; apply p.2.2.2.1; have h' := congrArg (fun z => z - p.1) h
        simpa using h'.symm),
    (by intro h; exact p.2.2.2.2.1 (add_left_cancel h)),
    (by simpa [differenceSubgroup] using p.2.2.2.2.2)⟩
  left_inv t := by
    apply Subtype.ext
    dsimp
    congr 1; abel
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp
      congr 1 <;> abel

theorem orderedSupport_count (d : ℕ) :
    Nat.card (OrderedSupport (G := G) d) =
      Fintype.card G * Nat.card (DifferencePair (G := G) d) := by
  rw [Nat.card_congr (anchoredSupportEquiv d), Nat.card_prod, Nat.card_eq_fintype_card]

omit [AddCommGroup G] [Fintype G] in
lemma enumeration_support {s : Finset G} (e : Fin 3 ≃ s) :
    s = {(e 0 : G), (e 1 : G), (e 2 : G)} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    have h := congrArg (fun z : s => (z : G)) hi
    fin_cases i <;> simp_all
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (e _).property

abbrev EnumeratedSupport (d : ℕ) :=
  Σ s : UnorderedSupport (G := G) d, Fin 3 ≃ s.1

def enumerationToOrdered (d : ℕ) (p : EnumeratedSupport (G := G) d) :
    OrderedSupport (G := G) d := by
  let s := p.1.1
  let e := p.2
  have h01 : (e 0 : G) ≠ (e 1 : G) := by
    intro h
    have := e.injective (Subtype.ext h)
    norm_num at this
  have h02 : (e 0 : G) ≠ (e 2 : G) := by
    intro h
    have := e.injective (Subtype.ext h)
    norm_num at this
  have h12 : (e 1 : G) ≠ (e 2 : G) := by
    intro h
    have := e.injective (Subtype.ext h)
    norm_num at this
  refine ⟨((e 0 : G), (e 1 : G), (e 2 : G)), h01, h02, h12, ?_⟩
  rw [← supportDifferenceSubgroup_triple, ← enumeration_support e]
  exact p.1.2.2

lemma enumerationToOrdered_injective (d : ℕ) :
    Function.Injective (enumerationToOrdered (G := G) d) := by
  rintro ⟨s, e⟩ ⟨t, f⟩ h
  have h0 : (e 0 : G) = (f 0 : G) := congrArg (fun z => z.1.1) h
  have h1 : (e 1 : G) = (f 1 : G) := congrArg (fun z => z.1.2.1) h
  have h2 : (e 2 : G) = (f 2 : G) := congrArg (fun z => z.1.2.2) h
  have hst : s = t := by
    apply Subtype.ext
    rw [enumeration_support e, enumeration_support f, h0, h1, h2]
  subst t
  have hef : e = f := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  cases hef
  rfl

lemma enumerationToOrdered_surjective (d : ℕ) :
    Function.Surjective (enumerationToOrdered (G := G) d) := by
  intro t
  let a := t.1.1
  let b := t.1.2.1
  let c := t.1.2.2
  have hab : a ≠ b := t.2.1
  have hac : a ≠ c := t.2.2.1
  have hbc : b ≠ c := t.2.2.2.1
  let s : Finset G := {a, b, c}
  have hs : s.card = 3 := by simp [s, hab, hac, hbc]
  have hd : Nat.card (supportDifferenceSubgroup s) = d := by
    rw [supportDifferenceSubgroup_triple]
    exact t.2.2.2.2
  let g : Fin 3 → s := fun i => ⟨![a, b, c] i, by fin_cases i <;> simp [s]⟩
  have hgi : Function.Injective g := by
    intro i j h
    have h' := congrArg (fun z : s => (z : G)) h
    fin_cases i <;> fin_cases j <;> simp_all [g]
  have hgs : Function.Surjective g := by
    intro x
    have hx := x.property
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · exact ⟨0, Subtype.ext hx.symm⟩
    · exact ⟨1, Subtype.ext hx.symm⟩
    · exact ⟨2, Subtype.ext hx.symm⟩
  let e := Equiv.ofBijective g ⟨hgi, hgs⟩
  refine ⟨⟨⟨s, hs, hd⟩, e⟩, ?_⟩
  apply Subtype.ext
  rfl

/-- Six bijective enumerations of each three-element support. -/
theorem orderedSupport_count_six (d : ℕ) :
    Nat.card (OrderedSupport (G := G) d) = 6 * Nat.card (UnorderedSupport (G := G) d) := by
  classical
  let : Fintype (UnorderedSupport (G := G) d) := Fintype.ofFinite _
  let e : EnumeratedSupport (G := G) d ≃ OrderedSupport (G := G) d :=
    Equiv.ofBijective (enumerationToOrdered d)
      ⟨enumerationToOrdered_injective d, enumerationToOrdered_surjective d⟩
  have hc (s : UnorderedSupport (G := G) d) : Nat.card (Fin 3 ≃ s.1) = 6 := by
    let es : Fin 3 ≃ s.1 := (Finset.equivFinOfCardEq s.2.1).symm
    norm_num [Nat.card_eq_fintype_card, Fintype.card_equiv es, Nat.factorial]
  rw [← Nat.card_congr e]
  change Nat.card (Σ s : UnorderedSupport (G := G) d, Fin 3 ≃ s.1) = _
  rw [Nat.card_sigma]
  simp_rw [hc]
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Exact reduction from unordered supports to ordered nonzero difference pairs.
No exponent assumption is needed for this combinatorial identity. -/
theorem support_count_reduction (d : ℕ) :
    6 * Nat.card (UnorderedSupport (G := G) d) =
      Fintype.card G * Nat.card (DifferencePair (G := G) d) := by
  rw [← orderedSupport_count_six, orderedSupport_count]

#print axioms differenceSubgroup_swap_anchor
#print axioms differenceSubgroup_translate
#print axioms orderedSupport_count_six
#print axioms support_count_reduction

end Couret.FourierThree
