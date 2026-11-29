module

public import OrderEight

@[expose] public section

noncomputable section
namespace Couret.FourierThree

section UniformFibers
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]

private def rangeRepresentative (f : A →+ B) (b : f.range) : A :=
  Classical.choose b.property

private lemma rangeRepresentative_spec (f : A →+ B) (b : f.range) :
    f (rangeRepresentative f b) = b := Classical.choose_spec b.property

private def predicateFiberEquiv (f : A →+ B) (P : B → Prop) :
    {a : A // P (f a)} ≃ f.ker × {b : f.range // P (b : B)} where
  toFun a :=
    (⟨(a : A) - rangeRepresentative f ⟨f a, ⟨a, rfl⟩⟩, by
      change f ((a : A) - rangeRepresentative f _) = 0
      rw [map_sub, rangeRepresentative_spec, sub_self]⟩,
     ⟨⟨f a, ⟨a, rfl⟩⟩, a.property⟩)
  invFun q := ⟨(q.1 : A) + rangeRepresentative f q.2.1, by
    have h : f ((q.1 : A) + rangeRepresentative f q.2.1) = (q.2.1 : B) := by
      rw [map_add, show f (q.1 : A) = 0 from q.1.property,
        zero_add, rangeRepresentative_spec]
    rw [h]
    exact q.2.property⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv q := by
    have h : (⟨f ((q.1 : A) + rangeRepresentative f q.2.1),
        ⟨(q.1 : A) + rangeRepresentative f q.2.1, rfl⟩⟩ : f.range) = q.2.1 := by
      apply Subtype.ext
      simp only [map_add, show f (q.1 : A) = 0 from q.1.property,
        zero_add, rangeRepresentative_spec]
    apply Prod.ext
    · apply Subtype.ext
      change (q.1 : A) + rangeRepresentative f q.2.1 - rangeRepresentative f _ = _
      rw [h]
      simp
    · apply Subtype.ext
      exact h

/-- Every predicate on the image pulls back with one common kernel factor. -/
theorem hom_predicate_count (f : A →+ B) (P : B → Prop) :
    Nat.card {a : A // P (f a)} =
      Nat.card f.ker * Nat.card {b : f.range // P (b : B)} := by
  rw [Nat.card_congr (predicateFiberEquiv f P), Nat.card_prod]

theorem hom_range_card_mul_ker (f : A →+ B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  simpa using hom_predicate_count f (fun _ => True)

end UniformFibers

variable {G : Type*} [AddCommGroup G] [Fintype G]

def unitEvaluation (χ : AddChar G ℂ) (x : G) : ℂˣ :=
  Units.mk0 (χ x) (χ.val_isUnit x).ne_zero

abbrev PhaseTriple := Fin 3 → Additive ℂˣ

def phaseEvaluationHom (s : Fin 3 → G) : AddChar G ℂ →+ PhaseTriple where
  toFun χ i := Additive.ofMul (unitEvaluation χ (s i))
  map_zero' := by funext i; apply Units.ext; rfl
  map_add' χ ψ := by funext i; apply Units.ext; rfl

def phaseSum (p : PhaseTriple) : ℂ :=
  ((p 0).toMul : ℂ) + ((p 1).toMul : ℂ) + ((p 2).toMul : ℂ)

/-- Exact cross-multiplied equality of normalized complex distributions.
No exponent, distinctness or rank hypothesis is required for this reduction. -/
theorem phase_distribution_identity (s : Fin 3 → G) (z : ℂ) :
    Nat.card {χ : AddChar G ℂ // χ (s 0) + χ (s 1) + χ (s 2) = z} *
        Nat.card (phaseEvaluationHom s).range =
      Fintype.card G * Nat.card {p : (phaseEvaluationHom s).range // phaseSum p = z} := by
  have h1 := hom_predicate_count (phaseEvaluationHom s) (fun p => phaseSum p = z)
  have h2 := hom_range_card_mul_ker (phaseEvaluationHom s)
  have hc : Nat.card (AddChar G ℂ) = Fintype.card G := by
    simp [Nat.card_eq_fintype_card, AddChar.card_eq]
  rw [hc] at h2
  change Nat.card {χ : AddChar G ℂ // phaseSum (phaseEvaluationHom s χ) = z} * _ = _
  rw [h1, h2]
  ring

theorem phase_coordinates_fourth_roots (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (p : (phaseEvaluationHom s).range) (i : Fin 3) :
    (((p : PhaseTriple) i).toMul : ℂ) ^ 4 = 1 := by
  obtain ⟨χ, hχ⟩ := p.property
  have h := congrArg (fun q : PhaseTriple => ((q i).toMul : ℂ)) hχ
  change χ (s i) = _ at h
  rw [← h]
  exact character_fourthRoot χ (s i) (hs i)

/-- Characters separate two coordinates exactly when the original entries differ. -/
theorem phase_separates_iff (s : Fin 3 → G) (i j : Fin 3) :
    (∃ p : (phaseEvaluationHom s).range,
      (p : PhaseTriple) i ≠ (p : PhaseTriple) j) ↔ s i ≠ s j := by
  constructor
  · rintro ⟨p, hp⟩ h
    obtain ⟨χ, hχ⟩ := p.property
    apply hp
    rw [← hχ]
    change Additive.ofMul (unitEvaluation χ (s i)) =
      Additive.ofMul (unitEvaluation χ (s j))
    rw [h]
  · intro h
    obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr (sub_ne_zero.mpr h)
    refine ⟨⟨phaseEvaluationHom s χ, ⟨χ, rfl⟩⟩, ?_⟩
    intro he
    have he' := congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ)) he
    change χ (s i) = χ (s j) at he'
    apply hχ
    rw [χ.map_sub_eq_div, he']
    exact div_self (χ.val_isUnit (s j)).ne_zero

#print axioms hom_predicate_count
#print axioms hom_range_card_mul_ker
#print axioms phase_distribution_identity
#print axioms phase_coordinates_fourth_roots
#print axioms phase_separates_iff

end Couret.FourierThree
