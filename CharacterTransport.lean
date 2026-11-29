module

public import PhaseRealization

@[expose] public section

noncomputable section
namespace Couret.FourierThree
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

def characterPullback (f : G →+ H) : AddChar H ℂ →+ AddChar G ℂ where
  toFun χ := χ.compAddMonoidHom f
  map_zero' := rfl
  map_add' _ _ := rfl

theorem characterPullback_kernel_iff (f : G →+ H) (χ : AddChar H ℂ) :
    χ ∈ (characterPullback f).ker ↔ ∀ p : f.range, χ (p : H) = 1 := by
  constructor
  · intro h p
    obtain ⟨g,hg⟩ := p.property
    rw [← hg]
    exact DFunLike.congr_fun h g
  · intro h
    ext g
    exact h ⟨f g,⟨g,rfl⟩⟩

theorem characterPullback_kernel_count (f : G →+ H) :
    Nat.card (characterPullback f).ker = trivialCharacterCount f.range := by
  classical
  let e : (characterPullback f).ker ≃
      {χ : AddChar H ℂ // ∀ p : f.range, χ (p : H) = 1} :=
    { toFun := fun χ => ⟨χ, (characterPullback_kernel_iff f χ).mp χ.property⟩
      invFun := fun χ => ⟨χ, (characterPullback_kernel_iff f χ).mpr χ.property⟩
      left_inv := by intro χ; rfl
      right_inv := by intro χ; rfl }
  simpa [trivialCharacterCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    using Nat.card_congr e

/-- The pullback has image of the same size as the original homomorphism.
No injectivity or fourth-torsion assumption is used here. -/
theorem characterPullback_range_card (f : G →+ H) :
    Nat.card (characterPullback f).range = Nat.card f.range := by
  have h1 := hom_range_card_mul_ker (characterPullback f)
  have h2 := trivialCharacterCount_mul f.range
  rw [← characterPullback_kernel_count f] at h2
  have hc : Nat.card (AddChar H ℂ) = Fintype.card H := by
    simp [Nat.card_eq_fintype_card, AddChar.card_eq]
  rw [hc] at h1
  have hp : 0 < Nat.card (characterPullback f).ker := Nat.card_pos
  nlinarith

/-- Every complex character extends along an embedding of finite abelian groups. -/
theorem characterPullback_surjective (f : G →+ H) (hf : Function.Injective f) :
    Function.Surjective (characterPullback f) := by
  classical
  let e : G ≃ f.range :=
    { toFun := fun g => ⟨f g,⟨g,rfl⟩⟩
      invFun := fun p => Classical.choose p.property
      left_inv := by intro g; apply hf; exact Classical.choose_spec (show f g ∈ f.range from ⟨g,rfl⟩)
      right_inv := by intro p; apply Subtype.ext; exact Classical.choose_spec p.property }
  have he : Nat.card f.range = Fintype.card G := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  letI : Fintype (characterPullback f).range := Fintype.ofFinite _
  have hc : Fintype.card (characterPullback f).range = Fintype.card (AddChar G ℂ) := by
    rw [← Nat.card_eq_fintype_card, characterPullback_range_card, he, AddChar.card_eq]
  have hs : Function.Surjective
      (fun p : (characterPullback f).range => (p : AddChar G ℂ)) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,hc⟩).2
  intro ψ
  obtain ⟨p,hp⟩ := hs ψ
  obtain ⟨χ,hχ⟩ := p.property
  exact ⟨χ,hχ.trans hp⟩

section UniformSurjection
variable {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]

theorem surjective_hom_normalized_count (f : A →+ B) (hf : Function.Surjective f)
    (P : B → Prop) :
    (Nat.card {a : A // P (f a)} : ℚ) / (Nat.card A : ℚ) =
      (Nat.card {b : B // P b} : ℚ) / (Nat.card B : ℚ) := by
  classical
  let e : {b : f.range // P (b : B)} ≃ {b : B // P b} :=
    { toFun := fun b => ⟨b.1,b.2⟩
      invFun := fun b => ⟨⟨b.1,hf b.1⟩,b.2⟩
      left_inv := by intro b; rfl
      right_inv := by intro b; rfl }
  let er : f.range ≃ B :=
    { toFun := Subtype.val
      invFun := fun b => ⟨b,hf b⟩
      left_inv := by intro b; rfl
      right_inv := by intro b; rfl }
  have hcount := hom_predicate_count f P
  rw [Nat.card_congr e] at hcount
  have htotal := hom_range_card_mul_ker f
  rw [Nat.card_congr er] at htotal
  have hk : (Nat.card f.ker : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card f.ker).ne'
  have hb : (Nat.card B : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card B).ne'
  rw [hcount,htotal]
  push_cast
  field_simp [hk,hb]

end UniformSurjection

theorem characterPullback_normalized_count (f : G →+ H) (hf : Function.Injective f)
    (P : AddChar G ℂ → Prop) :
    (Nat.card {χ : AddChar H ℂ // P (characterPullback f χ)} : ℚ) / (Fintype.card H : ℚ) =
      (Nat.card {ψ : AddChar G ℂ // P ψ} : ℚ) / (Fintype.card G : ℚ) := by
  have hcG : Nat.card (AddChar G ℂ) = Fintype.card G := by
    simp [Nat.card_eq_fintype_card, AddChar.card_eq]
  have hcH : Nat.card (AddChar H ℂ) = Fintype.card H := by
    simp [Nat.card_eq_fintype_card, AddChar.card_eq]
  simpa only [hcG,hcH] using
    surjective_hom_normalized_count (characterPullback f) (characterPullback_surjective f hf) P

def complexCharacterFrequency (s : Fin 3 → G) (z : ℂ) : ℚ :=
  (Nat.card {χ : AddChar G ℂ // χ (s 0) + χ (s 1) + χ (s 2) = z} : ℚ) /
    (Fintype.card G : ℚ)

/-- Frequencies are invariant under embeddings, for every complex value.
This does not require torsion or distinct entries. -/
theorem complexCharacterFrequency_embedding (f : G →+ H) (hf : Function.Injective f)
    (s : Fin 3 → G) (z : ℂ) :
    complexCharacterFrequency (f ∘ s) z = complexCharacterFrequency s z := by
  exact characterPullback_normalized_count f hf (fun χ => χ (s 0) + χ (s 1) + χ (s 2) = z)

def transportedFourthTorsion (f : G →+ H) (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) : ∀ i, (4 : ℕ) • (f ∘ s) i = 0 := by
  intro i
  change (4 : ℕ) • f (s i) = 0
  rw [← map_nsmul, hs i, map_zero]

theorem ambientPhaseHom_pullback (f : G →+ H) (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (χ : AddChar H ℂ) :
    ambientPhaseHom (f ∘ s) (transportedFourthTorsion f s hs) χ =
      ambientPhaseHom s hs (characterPullback f χ) := by
  have h (i : Fin 3) :
      discreteCoordinate (ambientPhaseHom (f ∘ s) (transportedFourthTorsion f s hs) χ) i =
        discreteCoordinate (ambientPhaseHom s hs (characterPullback f χ)) i := by
    apply phaseRoot_complex_injective
    exact (ambient_coordinate_decode (f ∘ s) (transportedFourthTorsion f s hs) χ i).trans
      (ambient_coordinate_decode s hs (characterPullback f χ) i).symm
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

theorem ambientPhaseRange_embedding (f : G →+ H) (hf : Function.Injective f)
    (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0) :
    (ambientPhaseHom (f ∘ s) (transportedFourthTorsion f s hs)).range =
      (ambientPhaseHom s hs).range := by
  ext p
  constructor
  · rintro ⟨χ,rfl⟩
    exact ⟨characterPullback f χ,(ambientPhaseHom_pullback f s hs χ).symm⟩
  · rintro ⟨ψ,rfl⟩
    obtain ⟨χ,hχ⟩ := characterPullback_surjective f hf ψ
    exact ⟨χ,(ambientPhaseHom_pullback f s hs χ).trans (congrArg (ambientPhaseHom s hs) hχ)⟩

theorem ambientCharacterHistogram_embedding (f : G →+ H) (hf : Function.Injective f)
    (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0) :
    ambientCharacterHistogram (f ∘ s) (transportedFourthTorsion f s hs) =
      ambientCharacterHistogram s hs := by
  rw [ambient_histogram_eq_image,ambient_histogram_eq_image,ambientPhaseRange_embedding f hf]

def attainableHistogramSet (G : Type*) [AddCommGroup G] [Fintype G] : Set PhaseHistogram :=
  {h | ∃ s : Fin 3 → G, ∃ hs : ∀ i, (4 : ℕ) • s i = 0,
    Function.Injective s ∧ ambientCharacterHistogram s hs = h}

def attainableLoopFreeHistogramSet (G : Type*) [AddCommGroup G] [Fintype G] : Set PhaseHistogram :=
  {h | ∃ s : Fin 3 → G, ∃ hs : ∀ i, (4 : ℕ) • s i = 0,
    Function.Injective s ∧ (∀ i, s i ≠ 0) ∧ ambientCharacterHistogram s hs = h}

theorem attainableHistogramSet_mono (f : G →+ H) (hf : Function.Injective f) :
    attainableHistogramSet G ⊆ attainableHistogramSet H := by
  rintro h ⟨s,hs,hinj,he⟩
  exact ⟨f ∘ s,transportedFourthTorsion f s hs,hf.comp hinj,
    (ambientCharacterHistogram_embedding f hf s hs).trans he⟩

theorem attainableLoopFreeHistogramSet_mono (f : G →+ H) (hf : Function.Injective f) :
    attainableLoopFreeHistogramSet G ⊆ attainableLoopFreeHistogramSet H := by
  rintro h ⟨s,hs,hinj,hnz,he⟩
  refine ⟨f ∘ s,transportedFourthTorsion f s hs,hf.comp hinj,?_,
    (ambientCharacterHistogram_embedding f hf s hs).trans he⟩
  intro i hi
  apply hnz i
  apply hf
  simpa only [Function.comp_apply,map_zero] using hi

theorem attainableHistogramSet_equiv (e : G ≃+ H) :
    attainableHistogramSet G = attainableHistogramSet H :=
  Set.Subset.antisymm (attainableHistogramSet_mono e.toAddMonoidHom e.injective)
    (attainableHistogramSet_mono e.symm.toAddMonoidHom e.symm.injective)

theorem attainableLoopFreeHistogramSet_equiv (e : G ≃+ H) :
    attainableLoopFreeHistogramSet G = attainableLoopFreeHistogramSet H :=
  Set.Subset.antisymm (attainableLoopFreeHistogramSet_mono e.toAddMonoidHom e.injective)
    (attainableLoopFreeHistogramSet_mono e.symm.toAddMonoidHom e.symm.injective)

#print axioms characterPullback_kernel_iff
#print axioms characterPullback_kernel_count
#print axioms characterPullback_range_card
#print axioms characterPullback_surjective
#print axioms surjective_hom_normalized_count
#print axioms characterPullback_normalized_count
#print axioms complexCharacterFrequency_embedding
#print axioms ambientPhaseHom_pullback
#print axioms ambientPhaseRange_embedding
#print axioms ambientCharacterHistogram_embedding
#print axioms attainableHistogramSet_mono
#print axioms attainableLoopFreeHistogramSet_mono
#print axioms attainableHistogramSet_equiv
#print axioms attainableLoopFreeHistogramSet_equiv
end Couret.FourierThree
