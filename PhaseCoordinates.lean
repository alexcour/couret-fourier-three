module

public import PhaseCounting

@[expose] public section

noncomputable section
namespace Couret.FourierThree

def fourthRootPhaseSubgroup : AddSubgroup (Additive ℂˣ) where
  carrier := {u | (4 : ℕ) • u = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change (4 : ℕ) • u = 0 at hu
    change (4 : ℕ) • v = 0 at hv
    change (4 : ℕ) • (u + v) = 0
    rw [nsmul_add, hu, hv, add_zero]
  neg_mem' := by
    intro u hu
    change (4 : ℕ) • u = 0 at hu
    change (4 : ℕ) • (-u) = 0
    calc
      (4 : ℕ) • (-u) = -((4 : ℕ) • u) := by abel
      _ = 0 := by rw [hu, neg_zero]

abbrev FourthRootPhase := fourthRootPhaseSubgroup

def imaginaryPhase : Additive ℂˣ := Additive.ofMul (Units.mk0 Complex.I Complex.I_ne_zero)

lemma imaginaryPhase_four : (4 : ℕ) • imaginaryPhase = 0 := by
  apply Units.ext
  change Complex.I ^ 4 = 1
  norm_num

def rootPhaseHom : ZMod 4 →+ FourthRootPhase where
  toFun z := ⟨torsionCyclicHom 4 imaginaryPhase imaginaryPhase_four z, by
    change (4 : ℕ) • (torsionCyclicHom 4 imaginaryPhase imaginaryPhase_four z) = 0
    rw [← map_nsmul]
    have hz : (4 : ℕ) • z = 0 := by fin_cases z <;> decide
    rw [hz, map_zero]⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' u v := by apply Subtype.ext; exact map_add _ u v

theorem rootPhaseHom_injective : Function.Injective rootPhaseHom := by
  intro u v h
  have hc := congrArg (fun p : FourthRootPhase => (p.val.toMul : ℂ)) h
  change Complex.I ^ u.val = Complex.I ^ v.val at hc
  fin_cases u <;> fin_cases v
  all_goals try rfl
  all_goals
    norm_num [ZMod.val, ZMod.val_one_eq_one_mod, ZMod.val_ofNat, Complex.ext_iff,
      pow_succ, Complex.mul_re, Complex.mul_im] at hc

theorem rootPhaseHom_surjective : Function.Surjective rootPhaseHom := by
  intro u
  have hu : (u.val.toMul : ℂ) ^ 4 = 1 := by
    exact congrArg (fun p : Additive ℂˣ => (p.toMul : ℂ)) u.property
  rcases fourthRoot_cases _ hu with h | h | h | h
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change Complex.I ^ (0 : ZMod 4).val = (u.val.toMul : ℂ)
    rw [h]
    norm_num [ZMod.val_one_eq_one_mod]
  · refine ⟨2, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change Complex.I ^ (2 : ZMod 4).val = (u.val.toMul : ℂ)
    rw [h]
    norm_num [ZMod.val_ofNat]
  · refine ⟨1, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change Complex.I ^ (1 : ZMod 4).val = (u.val.toMul : ℂ)
    rw [h]
    norm_num [ZMod.val_one_eq_one_mod]
  · refine ⟨3, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change Complex.I ^ (3 : ZMod 4).val = (u.val.toMul : ℂ)
    rw [h]
    norm_num [ZMod.val_ofNat, pow_succ]

def rootPhaseEquiv : ZMod 4 ≃+ FourthRootPhase :=
  AddEquiv.ofBijective rootPhaseHom ⟨rootPhaseHom_injective, rootPhaseHom_surjective⟩

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- This is the precise entry point of the fourth-torsion hypothesis:
each of the three entries, not merely their differences, is killed by four. -/
def rootEvaluationHom (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0) :
    AddChar G ℂ →+ (Fin 3 → FourthRootPhase) where
  toFun χ i := ⟨Additive.ofMul (unitEvaluation χ (s i)), by
    apply Units.ext
    change χ (s i) ^ 4 = 1
    exact character_fourthRoot χ (s i) (hs i)⟩
  map_zero' := by funext i; apply Subtype.ext; apply Units.ext; rfl
  map_add' χ ψ := by funext i; apply Subtype.ext; apply Units.ext; rfl

def phaseC4Hom (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0) :
    AddChar G ℂ →+ (Fin 3 → ZMod 4) where
  toFun χ i := rootPhaseEquiv.symm (rootEvaluationHom s hs χ i)
  map_zero' := by funext i; simp
  map_add' χ ψ := by funext i; simp

theorem phaseC4_decode (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (χ : AddChar G ℂ) (i : Fin 3) :
    Complex.I ^ (phaseC4Hom s hs χ i).val = χ (s i) := by
  have h := congrArg (fun p : FourthRootPhase => (p.val.toMul : ℂ))
    (rootPhaseEquiv.apply_symm_apply (rootEvaluationHom s hs χ i))
  exact h

def c4PhaseSum (p : Fin 3 → ZMod 4) : ℂ :=
  Complex.I ^ (p 0).val + Complex.I ^ (p 1).val + Complex.I ^ (p 2).val

theorem phaseC4_distribution_identity (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (z : ℂ) :
    Nat.card {χ : AddChar G ℂ // χ (s 0) + χ (s 1) + χ (s 2) = z} *
        Nat.card (phaseC4Hom s hs).range =
      Fintype.card G * Nat.card {p : (phaseC4Hom s hs).range // c4PhaseSum p = z} := by
  have h1 := hom_predicate_count (phaseC4Hom s hs) (fun p => c4PhaseSum p = z)
  have h2 := hom_range_card_mul_ker (phaseC4Hom s hs)
  have hc : Nat.card (AddChar G ℂ) = Fintype.card G := by
    simp [Nat.card_eq_fintype_card, AddChar.card_eq]
  rw [hc] at h2
  have hsum (χ : AddChar G ℂ) : c4PhaseSum (phaseC4Hom s hs χ) =
      χ (s 0) + χ (s 1) + χ (s 2) := by
    simp only [c4PhaseSum, phaseC4_decode]
  simp_rw [hsum] at h1
  rw [h1, h2]
  ring

#print axioms rootPhaseHom_injective
#print axioms rootPhaseHom_surjective
#print axioms phaseC4_decode
#print axioms phaseC4_distribution_identity
end Couret.FourierThree
