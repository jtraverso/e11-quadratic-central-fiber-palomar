module

public import E11Paper1.SmoothConeFaceRefinement

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Coherence of the literal smooth-cone face transitions

Restriction is the existing localization-away map, not a new formal arrow.
The generalized matching-face transition specializes to the previously
constructed pair transition. Its naturality and cocycle concern these actual
localized rings. Coverage, global cone intersections and manuscript-family
identification are not asserted.
-/

def smoothCellFaceDualInclusion (c : SmoothCell)
    {small big : Finset (Fin 4)} (h : small ⊆ big) :
    smoothCellFaceDualSemigroup c big →+ smoothCellFaceDualSemigroup c small where
  toFun m := ⟨m.1, by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact m.2 (c i) (Finset.mem_image.mpr ⟨i, h hi, rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem smoothCellFaceCoordinates_natural (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det)
    {small big : Finset (Fin 4)} (h : small ⊆ big) :
    (smoothCellFaceDualSemigroupEquiv c hc small).symm.toAddMonoidHom.comp
        (faceIntegralOrthantInclusion h) =
      (smoothCellFaceDualInclusion c h).comp
        (smoothCellFaceDualSemigroupEquiv c hc big).symm.toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro m
  apply Subtype.ext
  rfl

theorem smoothCellFaceLocalizationEquiv_natural (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    {small big : Finset (Fin 4)} (h : small ⊆ big) :
    (AddMonoidAlgebra.mapDomainRingHom R (smoothCellFaceDualInclusion c h)).comp
        (smoothCellFaceLocalizationEquiv R c hc big).toRingHom =
      (smoothCellFaceLocalizationEquiv R c hc small).toRingHom.comp
        (faceLocalizationRestriction R h) := by
  have hmaps :
      (AddMonoidAlgebra.mapDomainRingHom R (smoothCellFaceDualInclusion c h)).comp
        (AddMonoidAlgebra.mapDomainRingHom R
          (smoothCellFaceDualSemigroupEquiv c hc big).symm.toAddMonoidHom) =
      (AddMonoidAlgebra.mapDomainRingHom R
        (smoothCellFaceDualSemigroupEquiv c hc small).symm.toAddMonoidHom).comp
          (AddMonoidAlgebra.mapDomainRingHom R (faceIntegralOrthantInclusion h)) := by
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp,
      ← AddMonoidAlgebra.mapDomainRingHom_comp]
    exact congrArg (AddMonoidAlgebra.mapDomainRingHom R)
      (smoothCellFaceCoordinates_natural c hc h).symm
  change (AddMonoidAlgebra.mapDomainRingHom R (smoothCellFaceDualInclusion c h)).comp
      ((AddMonoidAlgebra.mapDomainRingHom R
        (smoothCellFaceDualSemigroupEquiv c hc big).symm.toAddMonoidHom).comp
          (faceLocalizationPartialOrthantRingEquiv R big).toRingHom) = _
  rw [← RingHom.comp_assoc, hmaps, RingHom.comp_assoc,
    faceLocalizationPartialOrthantRingEquiv_natural]
  rfl

def smoothMatchingFacesDualEquiv (c d : SmoothCell)
    (fc fd : Finset (Fin 4)) (h : fc.image c = fd.image d) :
    smoothCellFaceDualSemigroup c fc ≃+ smoothCellFaceDualSemigroup d fd where
  toFun m := ⟨m.1, by intro r hr; apply m.2 r; rwa [h]⟩
  invFun m := ⟨m.1, by intro r hr; apply m.2 r; rwa [← h]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem smoothMatchingFacesDualEquiv_trans (c d e : SmoothCell)
    (fc fd fe : Finset (Fin 4))
    (hcd : fc.image c = fd.image d) (hde : fd.image d = fe.image e) :
    (smoothMatchingFacesDualEquiv c d fc fd hcd).trans
        (smoothMatchingFacesDualEquiv d e fd fe hde) =
      smoothMatchingFacesDualEquiv c e fc fe (hcd.trans hde) := by
  ext m
  rfl

def smoothMatchingFacesTransition (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det)
    (fc fd : Finset (Fin 4)) (h : fc.image c = fd.image d) :
    Localization.Away (faceComplementPolynomial R fc) ≃+*
      Localization.Away (faceComplementPolynomial R fd) :=
  (smoothCellFaceLocalizationEquiv R c hc fc).trans
    ((AddMonoidAlgebra.mapDomainRingEquiv R
      (smoothMatchingFacesDualEquiv c d fc fd h)).trans
        (smoothCellFaceLocalizationEquiv R d hd fd).symm)

theorem smoothMatchingFacesTransition_pair (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det) :
    smoothMatchingFacesTransition R c hc d hd
      (smoothCellCommonRayFace c d) (smoothCellCommonRayFace d c)
      (smoothCellCommonRayFace_images_agree c d) =
        smoothCellCommonFaceTransition R c hc d hd := by
  rfl

theorem smoothMatchingFacesTransition_cocycle (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det)
    (e : SmoothCell) (he : IsUnit (smoothRelativeCellMatrix e).det)
    (fc fd fe : Finset (Fin 4))
    (hcd : fc.image c = fd.image d) (hde : fd.image d = fe.image e) :
    (smoothMatchingFacesTransition R c hc d hd fc fd hcd).trans
        (smoothMatchingFacesTransition R d hd e he fd fe hde) =
      smoothMatchingFacesTransition R c hc e he fc fe (hcd.trans hde) := by
  have hq :
      (AddMonoidAlgebra.mapDomainRingEquiv R
        (smoothMatchingFacesDualEquiv c d fc fd hcd)).trans
          (AddMonoidAlgebra.mapDomainRingEquiv R
            (smoothMatchingFacesDualEquiv d e fd fe hde)) =
      AddMonoidAlgebra.mapDomainRingEquiv R
        (smoothMatchingFacesDualEquiv c e fc fe (hcd.trans hde)) := by
    rw [← AddMonoidAlgebra.mapDomainRingEquiv_trans,
      smoothMatchingFacesDualEquiv_trans]
  apply RingEquiv.ext
  intro x
  change (smoothCellFaceLocalizationEquiv R e he fe).symm
      ((AddMonoidAlgebra.mapDomainRingEquiv R
        (smoothMatchingFacesDualEquiv d e fd fe hde))
          ((smoothCellFaceLocalizationEquiv R d hd fd)
            ((smoothCellFaceLocalizationEquiv R d hd fd).symm
              ((AddMonoidAlgebra.mapDomainRingEquiv R
                (smoothMatchingFacesDualEquiv c d fc fd hcd))
                  (smoothCellFaceLocalizationEquiv R c hc fc x))))) =
    (smoothCellFaceLocalizationEquiv R e he fe).symm
      ((AddMonoidAlgebra.mapDomainRingEquiv R
        (smoothMatchingFacesDualEquiv c e fc fe (hcd.trans hde)))
          (smoothCellFaceLocalizationEquiv R c hc fc x))
  rw [RingEquiv.apply_symm_apply]
  exact congrArg (smoothCellFaceLocalizationEquiv R e he fe).symm
    (RingEquiv.congr_fun hq (smoothCellFaceLocalizationEquiv R c hc fc x))

theorem smoothMatchingFacesTransition_natural (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det)
    {sc bc sd bd : Finset (Fin 4)} (hcs : sc ⊆ bc) (hds : sd ⊆ bd)
    (hs : sc.image c = sd.image d) (hb : bc.image c = bd.image d) :
    (smoothMatchingFacesTransition R c hc d hd sc sd hs).toRingHom.comp
        (faceLocalizationRestriction R hcs) =
      (faceLocalizationRestriction R hds).comp
        (smoothMatchingFacesTransition R c hc d hd bc bd hb).toRingHom := by
  have hchar :
      (smoothMatchingFacesDualEquiv c d sc sd hs).toAddMonoidHom.comp
        (smoothCellFaceDualInclusion c hcs) =
      (smoothCellFaceDualInclusion d hds).comp
        (smoothMatchingFacesDualEquiv c d bc bd hb).toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro m
    rfl
  have hrings := congrArg (AddMonoidAlgebra.mapDomainRingHom R) hchar
  simp only [AddMonoidAlgebra.mapDomainRingHom_comp] at hrings
  have hcn := smoothCellFaceLocalizationEquiv_natural R c hc hcs
  have hdn := smoothCellFaceLocalizationEquiv_natural R d hd hds
  apply RingHom.ext
  intro x
  apply (smoothCellFaceLocalizationEquiv R d hd sd).injective
  change (smoothCellFaceLocalizationEquiv R d hd sd)
      ((smoothCellFaceLocalizationEquiv R d hd sd).symm
        ((AddMonoidAlgebra.mapDomainRingEquiv R
          (smoothMatchingFacesDualEquiv c d sc sd hs))
            (smoothCellFaceLocalizationEquiv R c hc sc
              (faceLocalizationRestriction R hcs x)))) =
    (smoothCellFaceLocalizationEquiv R d hd sd)
      (faceLocalizationRestriction R hds
        (smoothMatchingFacesTransition R c hc d hd bc bd hb x))
  rw [RingEquiv.apply_symm_apply]
  have hcx := RingHom.congr_fun hcn x
  have hdx := RingHom.congr_fun hdn
    (smoothMatchingFacesTransition R c hc d hd bc bd hb x)
  change (AddMonoidAlgebra.mapDomainRingHom R (smoothCellFaceDualInclusion c hcs))
      (smoothCellFaceLocalizationEquiv R c hc bc x) =
    smoothCellFaceLocalizationEquiv R c hc sc
      (faceLocalizationRestriction R hcs x) at hcx
  change (AddMonoidAlgebra.mapDomainRingHom R (smoothCellFaceDualInclusion d hds))
      (smoothCellFaceLocalizationEquiv R d hd bd
        (smoothMatchingFacesTransition R c hc d hd bc bd hb x)) =
    smoothCellFaceLocalizationEquiv R d hd sd
      (faceLocalizationRestriction R hds
        (smoothMatchingFacesTransition R c hc d hd bc bd hb x)) at hdx
  rw [← hcx, ← hdx]
  change (AddMonoidAlgebra.mapDomainRingHom R
      (smoothMatchingFacesDualEquiv c d sc sd hs).toAddMonoidHom)
        ((AddMonoidAlgebra.mapDomainRingHom R (smoothCellFaceDualInclusion c hcs))
          (smoothCellFaceLocalizationEquiv R c hc bc x)) =
    (AddMonoidAlgebra.mapDomainRingHom R (smoothCellFaceDualInclusion d hds))
      ((smoothCellFaceLocalizationEquiv R d hd bd)
        ((smoothCellFaceLocalizationEquiv R d hd bd).symm
          ((AddMonoidAlgebra.mapDomainRingHom R
            (smoothMatchingFacesDualEquiv c d bc bd hb).toAddMonoidHom)
              (smoothCellFaceLocalizationEquiv R c hc bc x))))
  rw [RingEquiv.apply_symm_apply]
  exact RingHom.congr_fun hrings (smoothCellFaceLocalizationEquiv R c hc bc x)

def smoothCellTripleRayFace (c d e : SmoothCell) : Finset (Fin 4) :=
  smoothCellCommonRayFace c d ∩ smoothCellCommonRayFace c e

theorem smoothCellTripleRayFace_image (c d e : SmoothCell) :
    (smoothCellTripleRayFace c d e).image c =
      Finset.univ.image c ∩ Finset.univ.image d ∩ Finset.univ.image e := by
  ext r
  constructor
  · intro hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hid, hie⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp hid).2⟩, (Finset.mem_filter.mp hie).2⟩
  · intro hr
    obtain ⟨hcd, he⟩ := Finset.mem_inter.mp hr
    obtain ⟨hc, hd⟩ := Finset.mem_inter.mp hcd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨i, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩, rfl⟩

theorem smoothCellTripleRayFace_swap_image (c d e : SmoothCell) :
    (smoothCellTripleRayFace c d e).image c =
      (smoothCellTripleRayFace d c e).image d := by
  rw [smoothCellTripleRayFace_image, smoothCellTripleRayFace_image]
  ext r
  simp only [Finset.mem_inter]
  tauto

theorem smoothCellTripleRayFace_third_image (c d e : SmoothCell) :
    (smoothCellTripleRayFace c d e).image c =
      (smoothCellTripleRayFace e c d).image e := by
  rw [smoothCellTripleRayFace_image, smoothCellTripleRayFace_image]
  ext r
  simp only [Finset.mem_inter]
  tauto

/-- Existing pair transitions commute with the actual restriction to the
common triple face on both chart sides. -/
theorem smoothCellPairToTriple_transition (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det)
    (e : SmoothCell) :
    (smoothMatchingFacesTransition R c hc d hd
      (smoothCellTripleRayFace c d e) (smoothCellTripleRayFace d c e)
      (smoothCellTripleRayFace_swap_image c d e)).toRingHom.comp
        (faceLocalizationRestriction R
          (show smoothCellTripleRayFace c d e ⊆ smoothCellCommonRayFace c d
            from Finset.inter_subset_left)) =
      (faceLocalizationRestriction R
        (show smoothCellTripleRayFace d c e ⊆ smoothCellCommonRayFace d c
          from Finset.inter_subset_left)).comp
            (smoothCellCommonFaceTransition R c hc d hd).toRingHom := by
  rw [← smoothMatchingFacesTransition_pair R c hc d hd]
  exact smoothMatchingFacesTransition_natural R c hc d hd _ _
    (smoothCellTripleRayFace_swap_image c d e)
    (smoothCellCommonRayFace_images_agree c d)

theorem smoothCellTripleTransition_cocycle (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det)
    (e : SmoothCell) (he : IsUnit (smoothRelativeCellMatrix e).det) :
    let fc := smoothCellTripleRayFace c d e
    let fd := smoothCellTripleRayFace d c e
    let fe := smoothCellTripleRayFace e c d
    let hcd := smoothCellTripleRayFace_swap_image c d e
    let hce := smoothCellTripleRayFace_third_image c d e
    (smoothMatchingFacesTransition R c hc d hd fc fd hcd).trans
        (smoothMatchingFacesTransition R d hd e he fd fe (hcd.symm.trans hce)) =
      smoothMatchingFacesTransition R c hc e he fc fe hce := by
  exact smoothMatchingFacesTransition_cocycle R c hc d hd e he _ _ _ _ _

/-- Concrete consumer: every triple of occurrences in a certified pattern,
with unimodularity supplied by the existing determinant certificate. -/
theorem smoothPattern_tripleTransition_cocycle
    (R : Type*) [CommRing R] (P : List SmoothCell)
    (hP : P ∈ smoothDistinctPatternCellLists) (i j k : Fin P.length) :
    let c := P.get i
    let d := P.get j
    let e := P.get k
    let hc := smoothDistinctPatternCell_isUnit_det
      (List.mem_flatten.mpr ⟨P, hP, List.get_mem P i⟩)
    let hd := smoothDistinctPatternCell_isUnit_det
      (List.mem_flatten.mpr ⟨P, hP, List.get_mem P j⟩)
    let he := smoothDistinctPatternCell_isUnit_det
      (List.mem_flatten.mpr ⟨P, hP, List.get_mem P k⟩)
    let fc := smoothCellTripleRayFace c d e
    let fd := smoothCellTripleRayFace d c e
    let fe := smoothCellTripleRayFace e c d
    let hcd := smoothCellTripleRayFace_swap_image c d e
    let hce := smoothCellTripleRayFace_third_image c d e
    (smoothMatchingFacesTransition R c hc d hd fc fd hcd).trans
        (smoothMatchingFacesTransition R d hd e he fd fe (hcd.symm.trans hce)) =
      smoothMatchingFacesTransition R c hc e he fc fe hce := by
  exact smoothCellTripleTransition_cocycle R _ _ _ _ _ _

end

end E11Paper1
