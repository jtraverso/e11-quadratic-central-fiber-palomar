module

public import E11Paper1.OriginalCrossedForwardGlue
public import E11Paper1.OriginalCrossedOverlapDenominators

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 10000

namespace OriginalCrossedInverseOverlap
open OriginalCrossedSmoothAmbientBranches OriginalCrossedSmoothGraphBranches
open OriginalCrossedSmoothPairSwap OriginalCrossedSmoothPairSpecialization
open OriginalCrossedFinalBranchAgreement OriginalCrossedActualIntersectionDescent
open OriginalCrossedCoveredIntersectionComparison OriginalCrossedCoveredSpanIdentification
open OriginalCrossedFaceIntersections OriginalCrossedIntersectionLocalizations OriginalExceptionalFaceLattice
open OriginalExceptionalSmoothCoveredComparison OriginalExceptionalActualFace
open OriginalExceptionalActualDescent OriginalExceptionalDescendedWholeFaceCover
open OriginalCrossedFinalOpenInterfaces OriginalCrossedOriginalOpenDescent
open OriginalCrossedIntersectionUnitNormalization (normalizedIdeal)

theorem pullback_range {P X Y Z : Scheme} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) : Set.range a = f ⁻¹' Set.range g := by
  rw [← h.isoPullback_hom_fst, OriginalCrossedRawIntersectionPullback.range_iso_comp, Scheme.Pullback.range_fst]

theorem into_ambient_chart (c d : Fin 15) (x : Spec (CommRingCat.of (UniversalSectorFan.A c))) :
    UniversalSectorFan.chart c x ∈ Set.range (UniversalSectorFan.chart d) ↔
      UniversalSectorFan.input.g c d ∉ x.asIdeal := by
  have h := (scheme_glueData_ι_mem_range_iff UniversalSectorFan.input.glueData d c x)
  change UniversalSectorFan.chart c x ∈ Set.range (UniversalSectorFan.chart d) ↔
    x ∈ Set.range (UniversalSectorFan.input.f c d) at h
  rw [h]
  let d₀ : UniversalSectorFan.A c := UniversalSectorFan.input.g c d
  change x ∈ Set.range (localizationAwaySpecι (UniversalSectorFan.A c) d₀) ↔ d₀ ∉ x.asIdeal
  rw [range_localizationAwaySpecι d₀]
  exact PrimeSpectrum.mem_basicOpen d₀ x

theorem chart_contains_projected {a : Fin 10} {c : Fin 15} {b : OriginalSectorCharts.Index}
    (h : OriginalSectorGraph.oldIndex c = b)
    (x : Spec (CommRingCat.of (OriginalSectorCharts.Ring a b))) :
    OriginalSectorGlued.projection a (identifiedChart a c b h x) ∈ Set.range (UniversalSectorFan.chart c) := by
  have he := congrArg (fun m => m x) (identified_projection a c b h)
  simp only [Scheme.Hom.comp_apply] at he
  rw [he]
  exact ⟨_, rfl⟩

abbrev firstPoint (k f : Fin 4) := toIntrinsic k f f ≫ toExceptionalFace k f f

theorem firstPoint_surjective (k f : Fin 4) : Function.Surjective (firstPoint k f) := by
  haveI : IsIso (toIntrinsic k f f) := by unfold toIntrinsic; infer_instance
  have hf : Function.Surjective (toExceptionalFace k f f) := by
    intro x
    let m := OriginalExceptionalCoveredWholeFaceCover.normalizedToWhole k f
    let d : NormalizedCoveredFace k f ⟶ pullback m m := pullback.lift (𝟙 _) (𝟙 _) rfl
    refine ⟨(coveredSpanIso k f f).inv (d x), ?_⟩
    have h : d ≫ (coveredSpanIso k f f).inv ≫ toExceptionalFace k f f = 𝟙 _ := by
      rw [← coveredSpanIso_first, Iso.inv_hom_id_assoc]
      exact pullback.lift_fst _ _ _
    exact congrArg (fun v => v x) h
  intro x
  obtain ⟨u, hu⟩ := hf x
  obtain ⟨z, hz⟩ := (toIntrinsic k f f).surjective u
  exact ⟨z, (congrArg (toExceptionalFace k f f) hz).trans hu⟩

theorem firstPoint_raw (k f : Fin 4) :
    firstPoint k f ≫ (intrinsicComparison k f).hom ≫
      Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f)) =
    Spec.map (CommRingCat.ofHom ((fromRaw k f f).comp (sparseRingRestriction ℂ f f))) := by
  unfold firstPoint
  rw [Category.assoc, ← Category.assoc (toExceptionalFace k f f), intrinsic_face_square]
  simp only [toIntrinsic, Category.assoc, Iso.inv_hom_id_assoc, toSmoothFace_raw]
  rw [← Category.assoc ((pairIso k f f).hom), pairIso_raw]
  exact (Spec.map_comp (CommRingCat.ofHom (sparseRingRestriction ℂ f f))
    (CommRingCat.ofHom (fromRaw k f f))).symm

theorem first_range (k f g : Fin 4) :
    Set.range (toExceptionalFace k f g ≫ (intrinsicComparison k f).hom) =
      (Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f))) ⁻¹'
        Set.range (Spec.map (CommRingCat.ofHom (sparseRingRestriction ℂ f g))) := by
  rw [intrinsic_face_square, OriginalCrossedRawIntersectionPullback.range_iso_comp,
    pullback_range (OriginalCrossedCoveredIntersectionOpens.smooth_isPullback k f g)]

theorem intrinsic_denom_range (f g : Fin 4) :
    Set.range (Spec.map (CommRingCat.ofHom (sparseRingRestriction ℂ f g))) =
      (PrimeSpectrum.basicOpen (addSemigroupDenominator ℂ (sparseData f g)) : Set
        (PrimeSpectrum (AddMonoidAlgebra ℂ (sparseDual f)))) := by
  rw [← sparse_localization_square, CommRingCat.ofHom_comp, Spec.map_comp]
  change Set.range ((Scheme.Spec.mapIso (sparseLocalization ℂ f g).toCommRingCatIso.op).hom ≫
    localizationAwaySpecι _ _) = _
  rw [OriginalCrossedRawIntersectionPullback.range_iso_comp]
  exact range_localizationAwaySpecι (addSemigroupDenominator ℂ (sparseData f g))

theorem covered_detect (k f g : Fin 4) (x : NormalizedCoveredFace k f)
    (hx : OriginalSectorGlued.projection (i k) (coveredSmoothMap k f x) ∈
      Set.range (UniversalSectorFan.chart (selected g))) :
    x ∈ Set.range (toExceptionalFace k f g) := by
  obtain ⟨z,hz⟩ := firstPoint_surjective k f x
  have he := congrArg (fun m => m z) (first_projected k f f)
  simp only [Scheme.Hom.comp_apply] at he hz
  have hu := hx
  rw [← hz, he] at hu
  have hn := (into_ambient_chart (selected f) (selected g) _).mp hu
  change Ideal.Quotient.mk (normalizedIdeal k f f)
    (branch k f f (UniversalSectorFan.input.g (selected f) (selected g))) ∉ z.asIdeal at hn
  obtain ⟨u, hprod⟩ := OriginalCrossedOverlapDenominators.separator_associated k f g
  rw [hprod, map_mul] at hn
  have hmem : (intrinsicComparison k f).hom x ∈ Set.range
      (toExceptionalFace k f g ≫ (intrinsicComparison k f).hom) := by
    rw [first_range, intrinsic_denom_range]
    have hraw := congrArg (fun m => m z) (firstPoint_raw k f)
    simp only [Scheme.Hom.comp_apply, hz] at hraw
    change (Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f)))
      ((intrinsicComparison k f).hom x) ∈ PrimeSpectrum.basicOpen
        (addSemigroupDenominator ℂ (sparseData f g))
    rw [hraw]
    change ((fromRaw k f f).comp (sparseRingRestriction ℂ f f))
      (AddMonoidAlgebra.single (sparseDenominator f g) 1) ∉ z.asIdeal
    simp only [RingHom.comp_apply, sparseRingRestriction, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, fromRaw, MonoidPolynomialCoefficientBaseChange.fromSource_single, map_one]
    exact fun h => hn (z.asIdeal.mul_mem_right _ h)
  obtain ⟨q,hq⟩ := hmem
  exact ⟨q, (intrinsicComparison k f).hom.isOpenEmbedding.injective hq⟩

end OriginalCrossedInverseOverlap
end
end E11Paper1
