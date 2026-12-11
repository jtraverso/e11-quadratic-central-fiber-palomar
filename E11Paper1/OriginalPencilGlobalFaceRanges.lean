module

public import E11Paper1.OriginalPencilGlobalFaceRings
public import E11Paper1.SmoothPatternGlueData

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

/-! # Ranges of the face pencil opens inside an ORIGINAL chart

The face pencil open of chart `i` along a ray set `S` is the principal open of
the pencil element of the face denominator.  That denominator is the product of
the doubled dual coordinates `χ^{2 u_k}` over the rays of cone `i` outside `S`,
so the range is cut out by the non-vanishing of these coordinates.  This
identifies intersections of face opens with face opens of the intersected ray
set, including the index-two original cone. -/

/-- The doubled dual coordinate exponent `2 u_k` of the original cone `i`. -/
def originalPencilDualGenerator (i : Fin 11) (k : Fin 4) : OriginalPencilConeMonoid i :=
  ⟨originalPencilDualDoubleGenerators i k, by
    intro l
    rw [← originalCharacterRayPairing_matrix, originalPencilDualDoubleGenerators_pairing]
    split_ifs <;> norm_num⟩

/-- The doubled dual coordinate `χ^{2 u_k}` on the original pencil chart `i`. -/
def originalPencilChartCoordinate (i : Fin 11) (k : Fin 4) : OriginalPencilChartAlgebra i :=
  Ideal.Quotient.mk _ (C (AddMonoidAlgebra.single (originalPencilDualGenerator i k) 1))

theorem originalPencilRayFaceCoefficientDenominator_eq_prod (i : Fin 11)
    (S : Finset GlobalVertex) (hS : S ⊆ originalPencilRays i) :
    originalPencilRayFaceCoefficientDenominator i S hS =
      ∏ k ∈ (originalPencilRayFacePositions i S)ᶜ,
        AddMonoidAlgebra.single (originalPencilDualGenerator i k) (1 : ℂ) := by
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  unfold originalPencilRayFaceCoefficientDenominator addSemigroupDenominator
  congr 1
  apply Subtype.ext
  rw [AddSubmonoid.coe_finset_sum]
  rfl

theorem originalPencilRayFacePencilElement_eq_prod (i : Fin 11)
    (S : Finset GlobalVertex) (hS : S ⊆ originalPencilRays i) :
    originalPencilRayFacePencilElement i S hS =
      ∏ k ∈ (originalPencilRayFacePositions i S)ᶜ, originalPencilChartCoordinate i k := by
  unfold originalPencilRayFacePencilElement
  rw [originalPencilRayFaceCoefficientDenominator_eq_prod, map_prod, map_prod]
  rfl

/-- Points of chart `i` where all doubled dual coordinates outside `F` are units. -/
def originalPencilChartFaceSet (i : Fin 11) (F : Finset (Fin 4)) :
    Set (PrimeSpectrum (OriginalPencilChartAlgebra i)) :=
  {p | ∀ k ∉ F, originalPencilChartCoordinate i k ∉ p.asIdeal}

theorem originalPencilChartFaceSet_inter (i : Fin 11) (F G : Finset (Fin 4)) :
    originalPencilChartFaceSet i (F ∩ G) =
      originalPencilChartFaceSet i F ∩ originalPencilChartFaceSet i G := by
  ext p
  simp only [originalPencilChartFaceSet, Set.mem_setOf_eq, Set.mem_inter_iff,
    Finset.mem_inter, not_and_or]
  constructor
  · intro h
    exact ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩
  · rintro ⟨h₁, h₂⟩ k (hk | hk)
    · exact h₁ k hk
    · exact h₂ k hk

theorem originalPencilChartFaceSet_univ (i : Fin 11) :
    originalPencilChartFaceSet i Finset.univ = Set.univ := by
  ext p
  simp [originalPencilChartFaceSet]

theorem originalPencilRayFacePositions_inter (i : Fin 11) (S T : Finset GlobalVertex) :
    originalPencilRayFacePositions i (S ∩ T) =
      originalPencilRayFacePositions i S ∩ originalPencilRayFacePositions i T := by
  ext k
  simp [originalPencilRayFacePositions]

theorem originalPencilRayFacePositions_rays (i : Fin 11) :
    originalPencilRayFacePositions i (originalPencilRays i) = Finset.univ := by
  ext k
  simp only [originalPencilRayFacePositions, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

theorem originalPencil_range_spec_comp_iso {A B D : Type} [CommRing A] [CommRing B]
    [CommRing D] (e : B ≃+* D) (g : A →+* B) :
    Set.range (Spec.map (CommRingCat.ofHom (e.toRingHom.comp g))) =
      Set.range (Spec.map (CommRingCat.ofHom g)) := by
  rw [← originalPencil_spec_map_comp]
  haveI : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (Scheme.Hom.surjective _).range_eq, Set.image_univ]

theorem originalPencilRayFacePencilHom_range (i : Fin 11) (S : Finset GlobalVertex)
    (hS : S ⊆ originalPencilRays i) :
    Set.range (Spec.map (CommRingCat.ofHom (originalPencilRayFacePencilHom i S hS))) =
      originalPencilChartFaceSet i (originalPencilRayFacePositions i S) := by
  unfold originalPencilRayFacePencilHom polynomialQuotientToFaceHom
  rw [originalPencil_range_spec_comp_iso]
  change Set.range (localizationAwaySpecι _ (originalPencilRayFacePencilElement i S hS)) = _
  rw [range_localizationAwaySpecι]
  ext p
  simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    originalPencilRayFacePencilElement_eq_prod, originalPencilChartFaceSet,
    Set.mem_setOf_eq]
  rw [Ideal.IsPrime.prod_mem_iff]
  simp

end
end E11Paper1
