module

public import E11Paper1.OriginalCrossedRawSpanAgreement
public import E11Paper1.SmoothPatternCharacterGluedMaps

@[expose] public section

/-! The intrinsic raw common-face domain is the actual pullback of BOTH
fixed boundary-face opens over the unchanged exceptional glued source. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedRawIntersectionPullback
open OriginalCrossedAtlasFaceMaps OriginalCrossedRawSpanAgreement OriginalCrossedRawCommonFaceCharts
  OriginalExceptionalFaceLattice OriginalExceptionalActualFace

local instance chartCommRing (i : E11AffineChartIndex) :
    CommRing (UnimodularAffineToricCoordinateRing ℂ (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)) :=
  inferInstanceAs (CommRing (AddMonoidAlgebra ℂ _))
local instance faceCommRing (i : E11AffineChartIndex) (F : Finset (Fin 4)) :
    CommRing (E11AffineChartFaceLocalizationRing ℂ i F) :=
  inferInstanceAs (CommRing (Localization.Away (e11AffineChartFaceElement ℂ i F)))

local instance selfAction (A : Type) [Semiring A] : DistribMulAction A A :=
  (Semiring.toModule : Module A A).toDistribMulAction

local instance faceOpen (i : E11AffineChartIndex) (F : Finset (Fin 4)) :
    IsOpenImmersion (e11AffineChartFaceOpenι ℂ i F) := e11AffineChartFaceOpen_isOpenImmersion ℂ i F

theorem range_iso_comp {X Y Z : Scheme} (e : X ≅ Y) (j : Y ⟶ Z) : Set.range (e.hom ≫ j) = Set.range j := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e.hom x,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := e.hom.surjective y
    refine ⟨x,?_⟩
    change j (e.hom x) = j y
    rw [hx]

theorem mem_face_basicOpen (i : E11AffineChartIndex) (F : Finset (Fin 4))
    (p : PrimeSpectrum (UnimodularAffineToricCoordinateRing ℂ (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))) :
    p ∈ PrimeSpectrum.basicOpen (e11AffineChartFaceElement ℂ i F) ↔
      ∀ l ∉ F, e11AffineChartCoordinate ℂ i l ∉ p.asIdeal := by
  rw [PrimeSpectrum.mem_basicOpen, e11AffineChartFaceElement, Ideal.IsPrime.prod_mem_iff]
  simp

theorem range_face_inter (i : E11AffineChartIndex) (F H : Finset (Fin 4)) :
    Set.range (e11AffineChartFaceOpenι ℂ i (F ∩ H)) =
      Set.range (e11AffineChartFaceOpenι ℂ i F) ∩ Set.range (e11AffineChartFaceOpenι ℂ i H) := by
  have hr (J : Finset (Fin 4)) : Set.range (e11AffineChartFaceOpenι ℂ i J) =
      (PrimeSpectrum.basicOpen (e11AffineChartFaceElement ℂ i J) : Set (PrimeSpectrum
        (UnimodularAffineToricCoordinateRing ℂ (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)))) :=
    range_localizationAwaySpecι (e11AffineChartFaceElement ℂ i J)
  rw [hr, hr, hr]
  ext p
  change p ∈ PrimeSpectrum.basicOpen (e11AffineChartFaceElement ℂ i (F ∩ H)) ↔
    p ∈ PrimeSpectrum.basicOpen (e11AffineChartFaceElement ℂ i F) ∧
      p ∈ PrimeSpectrum.basicOpen (e11AffineChartFaceElement ℂ i H)
  rw [mem_face_basicOpen i (F ∩ H) p, mem_face_basicOpen i F p, mem_face_basicOpen i H p]
  simp only [Finset.mem_inter, not_and_or]
  constructor
  · intro h
    exact ⟨fun l hl => h l (Or.inl hl),fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨hF,hH⟩ l (hl | hl)
    · exact hF l hl
    · exact hH l hl

theorem rawFirst_formula (k f g : Fin 4) : rawFirst k f g =
    Spec.map (CommRingCat.ofHom (OriginalCrossedFaceIntersections.exceptionalRingRestriction ℂ k f g)) ≫
      (OriginalExceptionalActualFace.actualSchemeIso k f).hom := by
  rw [rawFirst, left_boundary, CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

instance rawFirst_open (k f g : Fin 4) : IsOpenImmersion (rawFirst k f g) := by
  rw [rawFirst_formula]
  infer_instance

def commonToWhole (k f g : Fin 4) := rawFirst k f g ≫ OriginalExceptionalRawWholeFaceCover.faceToGlued k f
instance commonToWhole_open (k f g : Fin 4) : IsOpenImmersion (commonToWhole k f g) := by
  exact @IsOpenImmersion.comp _ _ _ (rawFirst k f g)
    (OriginalExceptionalRawWholeFaceCover.faceToGlued k f) (rawFirst_open k f g)
    (inferInstanceAs (IsOpenImmersion (OriginalExceptionalRawWholeFaceCover.faceToGlued k f)))

theorem rawFirst_chart_range (k f g : Fin 4) :
    Set.range (rawFirst k f g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace) =
      Set.range (e11AffineChartFaceOpenι ℂ (atlasIndex k f) (position k f g)) := by
  exact (congrArg (fun m : _ ⟶ _ => Set.range m) (left_chart k f g boundaryFace Finset.inter_subset_left)).trans
    (range_iso_comp (OriginalCrossedRawCommonFaceCharts.actualSchemeIso ℂ k f g) _)

theorem overlap_range (k f g : Fin 4) :
    Set.range (G.f (exceptionalIndex k f) (exceptionalIndex k g)) =
      Set.range (e11AffineChartFaceOpenι ℂ (atlasIndex k f) (e11AffineChartOverlapFace (atlasIndex k f) (atlasIndex k g))) := by
  change Set.range ((e11ToricSchemeGlueData ℂ).f (atlasIndex k f) (atlasIndex k g)) = _
  exact (congrArg (fun m : _ ⟶ _ => Set.range m)
    (e11ToricOverlapIso_hom_faceOpenι ℂ (atlasIndex k f) (atlasIndex k g)).symm).trans
      (range_iso_comp (e11ToricOverlapIso ℂ (atlasIndex k f) (atlasIndex k g)) _)

/-- All points of the full intersection occur, including boundary points. -/
theorem common_range (k f g : Fin 4) : Set.range (commonToWhole k f g) =
    Set.range (OriginalExceptionalRawWholeFaceCover.faceToGlued k f) ∩
      Set.range (OriginalExceptionalRawWholeFaceCover.faceToGlued k g) := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨⟨rawFirst k f g w,rfl⟩,⟨rawSecond k f g w,?_⟩⟩
    exact (congrArg (fun m => m w) (raw_glued_agreement k f g)).symm
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    let a := e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace u
    have ha : G.ι (exceptionalIndex k f) a = z := hu
    have hj : G.ι (exceptionalIndex k f) a ∈ Set.range (G.ι (exceptionalIndex k g)) :=
      ⟨e11AffineChartFaceOpenι ℂ (atlasIndex k g) boundaryFace v,hv.trans ha.symm⟩
    have hov := (scheme_glueData_ι_mem_range_iff G (exceptionalIndex k g) (exceptionalIndex k f) a).mp hj
    rw [overlap_range] at hov
    have hb : a ∈ Set.range (e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace) := ⟨u,rfl⟩
    have hs : a ∈ Set.range (e11AffineChartFaceOpenι ℂ (atlasIndex k f) (position k f g)) := by
      rw [position, range_face_inter]
      exact ⟨hb,hov⟩
    rw [← rawFirst_chart_range] at hs
    obtain ⟨w,hw⟩ := hs
    have he : rawFirst k f g w = u := by
      apply (e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace).isOpenEmbedding.injective
      exact hw
    refine ⟨w,?_⟩
    change OriginalExceptionalRawWholeFaceCover.faceToGlued k f (rawFirst k f g w) = z
    rw [he]
    exact hu

def rawPairIso (k f g : Fin 4) : pullback (OriginalExceptionalRawWholeFaceCover.faceToGlued k f)
    (OriginalExceptionalRawWholeFaceCover.faceToGlued k g) ≅ PairSpec k f g :=
  pullbackIsoOfRangeInter _ _ (commonToWhole k f g) (common_range k f g)

theorem rawPairIso_inv_fst (k f g : Fin 4) : (rawPairIso k f g).inv ≫ pullback.fst _ _ = rawFirst k f g :=
  pullbackIsoOfRangeInter_inv_fst _ _ _ (common_range k f g) (rawFirst k f g) rfl
theorem rawPairIso_inv_snd (k f g : Fin 4) : (rawPairIso k f g).inv ≫ pullback.snd _ _ = rawSecond k f g :=
  pullbackIsoOfRangeInter_inv_snd _ _ _ (common_range k f g) (rawSecond k f g) (raw_glued_agreement k f g).symm

/-- Both projections of the intrinsic common face are the actual pullback. -/
theorem rawPair_isPullback (k f g : Fin 4) : IsPullback (rawFirst k f g) (rawSecond k f g)
    (OriginalExceptionalRawWholeFaceCover.faceToGlued k f) (OriginalExceptionalRawWholeFaceCover.faceToGlued k g) := by
  apply (IsPullback.of_hasPullback (OriginalExceptionalRawWholeFaceCover.faceToGlued k f)
    (OriginalExceptionalRawWholeFaceCover.faceToGlued k g)).of_iso (rawPairIso k f g) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom, Category.comp_id]
    rw [← rawPairIso_inv_fst, Iso.hom_inv_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id]
    rw [← rawPairIso_inv_snd, Iso.hom_inv_id_assoc]
  · simp
  · simp

end OriginalCrossedRawIntersectionPullback
end
end E11Paper1
