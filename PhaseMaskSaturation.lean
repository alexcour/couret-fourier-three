module

public import PhaseMaskJoinChecks
public import SubgroupSaturation

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Couret.FourierThree

theorem checked_phaseJoin_eq (i j : Fin 129) (x : DiscretePhase)
    (h : phaseJoinCheck i x j) :
    phaseMaskSubgroup j = phaseMaskSubgroup i ⊔ AddSubgroup.closure {x} := by
  apply le_antisymm
  · intro p hp
    obtain ⟨n, hn⟩ := h.2.2 p hp
    have ha : p - n.val • x ∈ phaseMaskSubgroup i ⊔ AddSubgroup.closure {x} :=
      (show phaseMaskSubgroup i ≤ phaseMaskSubgroup i ⊔ AddSubgroup.closure {x} from le_sup_left) hn
    have hx : x ∈ phaseMaskSubgroup i ⊔ AddSubgroup.closure {x} :=
      (show AddSubgroup.closure {x} ≤ phaseMaskSubgroup i ⊔ AddSubgroup.closure {x} from le_sup_right) (AddSubgroup.subset_closure (by simp))
    have hb := (phaseMaskSubgroup i ⊔ AddSubgroup.closure {x}).nsmul_mem hx n.val
    simpa only [sub_add_cancel] using
      (phaseMaskSubgroup i ⊔ AddSubgroup.closure {x}).add_mem ha hb
  · apply sup_le
    · exact h.1
    · apply (AddSubgroup.closure_le _).mpr
      intro p hp
      have he : p = x := hp
      subst p
      exact h.2.1

theorem phaseMaskSubgroups_exhaustive (H : AddSubgroup DiscretePhase) :
    ∃ i : Fin 129, phaseMaskSubgroup i = H := by
  let C : Set (AddSubgroup DiscretePhase) := Set.range phaseMaskSubgroup
  have hz : (⊥ : AddSubgroup DiscretePhase) ∈ C := ⟨0, phaseMaskSubgroup_zero⟩
  have hs : ∀ K ∈ C, ∀ x : DiscretePhase, K ⊔ AddSubgroup.closure {x} ∈ C := by
    rintro K ⟨i, rfl⟩ x
    exact ⟨phaseJoinIndex i x, checked_phaseJoin_eq i _ x (all_phaseJoins_checked i x)⟩
  exact subgroup_saturation_complete C hz hs H

#print axioms all_phaseJoins_checked
theorem phaseMasks_distinguishable : ∀ i j : Fin 129, i ≠ j →
    ∃ p : DiscretePhase,
      (phaseMaskContains (phaseMask i) p ∧ ¬ phaseMaskContains (phaseMask j) p) ∨
      (phaseMaskContains (phaseMask j) p ∧ ¬ phaseMaskContains (phaseMask i) p) := by decide

theorem phaseMaskSubgroup_injective : Function.Injective phaseMaskSubgroup := by
  intro i j h
  by_contra hne
  obtain ⟨p, hp⟩ := phaseMasks_distinguishable i j hne
  have he : phaseMaskContains (phaseMask i) p ↔ phaseMaskContains (phaseMask j) p := by
    change p ∈ phaseMaskSubgroup i ↔ p ∈ phaseMaskSubgroup j
    rw [h]
  rcases hp with hp | hp
  · exact hp.2 (he.mp hp.1)
  · exact hp.2 (he.mpr hp.1)

theorem discretePhase_subgroup_count : Nat.card (AddSubgroup DiscretePhase) = 129 := by
  let e := Equiv.ofBijective phaseMaskSubgroup
    ⟨phaseMaskSubgroup_injective, phaseMaskSubgroups_exhaustive⟩
  simpa using (Nat.card_congr e).symm

#print axioms checked_phaseJoin_eq
#print axioms phaseMaskSubgroups_exhaustive
#print axioms phaseMaskSubgroup_injective
#print axioms discretePhase_subgroup_count
end Couret.FourierThree
