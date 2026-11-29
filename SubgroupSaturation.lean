module

public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic

@[expose] public section

namespace Couret.FourierThree

/-- A family containing zero and stable under adjoining every element contains
every subgroup of a finite abelian group. This certifies the completeness
argument, not the numerical checks for a particular list. -/
theorem subgroup_saturation_complete {A : Type*} [AddCommGroup A] [Fintype A]
    (C : Set (AddSubgroup A)) (hzero : (⊥ : AddSubgroup A) ∈ C)
    (hstep : ∀ H ∈ C, ∀ x : A, H ⊔ AddSubgroup.closure {x} ∈ C) :
    ∀ H : AddSubgroup A, H ∈ C := by
  classical
  have hfinite (s : Finset A) : AddSubgroup.closure (s : Set A) ∈ C := by
    induction s using Finset.induction_on with
    | empty =>
      have he : AddSubgroup.closure (∅ : Set A) = ⊥ := by
        apply le_antisymm
        · exact (AddSubgroup.closure_le _).mpr (by simp)
        · exact bot_le
      simpa only [Finset.coe_empty, he] using hzero
    | @insert x s hx ih =>
      have he : (↑(insert x s) : Set A) = (s : Set A) ∪ {x} := by
        ext y
        simp only [Finset.mem_coe, Finset.mem_insert, Set.mem_union, Set.mem_singleton_iff]
        tauto
      rw [he, AddSubgroup.closure_union]
      exact hstep _ ih x
  intro H
  let s := Finset.univ.filter fun x : A => x ∈ H
  have he : AddSubgroup.closure (s : Set A) = H := by
    apply le_antisymm
    · apply (AddSubgroup.closure_le H).mpr
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      apply AddSubgroup.subset_closure
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  rw [← he]
  exact hfinite s

#print axioms subgroup_saturation_complete
end Couret.FourierThree
