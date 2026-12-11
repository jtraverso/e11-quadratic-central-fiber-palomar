module

public import E11Paper1.OriginalCrossedWholeGlue
public import E11Paper1.OriginalExceptionalNeighborWholeFaceCover

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 10000

namespace OriginalCrossedWholeTriangles
open OriginalCrossedWholeGlue OriginalCrossedForwardGlue OriginalCrossedSmoothGraphBranches
open OriginalCrossedFinalOpenInterfaces OriginalCrossedOriginalOpenDescent
open OriginalCrossedFixedFinalOpenComparison (commonBase comparison_commonBase)
open OriginalExceptionalActualDescent OriginalExceptionalDescendedWholeFaceCover
open OriginalExceptionalCommonRoot OriginalExceptionalCartier

def commonToFace (k : Fin 4) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Face k) (Coefficients k)))

theorem exceptional_coefficient (k f : Fin 4) :
    descendedToFinal k f ≫ base = commonBase k f ≫ OriginalExceptionalCommonPrincipalOpen.toBase k := by
  apply (cancel_epi (faceDescent k f)).mp
  rw [face_base, ← Category.assoc, ← OriginalExceptionalActualCommonBase.commonCoverProjection_fac]
  rw [Category.assoc, ← (OriginalExceptionalCommonRootOpen.actual_isPullback k).w, ← Category.assoc]
  have h := (quadraticAffineSchemeEffectiveDescent_isPullback (leftUnit k)
    (OriginalExceptionalActualCommonBase.commonCoverProjection k f) (normalizedDeck k f)
    (normalizedDeck_sq k f) (OriginalCrossedActualInvolutions.exceptionalDeck_common_cover k f)).w
  rw [← h]
  rfl

def commonEval (k : Fin 4) : Polynomial (Face k) →+* Coefficients k :=
  Polynomial.eval₂RingHom (algebraMap (Face k) (Coefficients k))
    (leftHom k (originalPencilOpenParameter 0))

theorem commonEval_left (k : Fin 4) :
    (commonEval k).comp (Polynomial.mapRingHom (originalPencilCommonFaceLeft 0 (neighbor k))) =
      (leftHom k).comp ((originalPencilOpenGraphHom 0).comp (Ideal.Quotient.mk _)) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, commonEval,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, originalPencilOpenGraphHom_coefficient, leftHom_coefficient]
  · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, commonEval,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact congrArg (leftHom k) (originalPencilOpenGraphHom_parameter 0).symm

theorem commonEval_right (k : Fin 4) :
    (commonEval k).comp (Polynomial.mapRingHom (originalPencilCommonFaceRight 0 (neighbor k))) =
      (rightHom k).comp ((originalPencilOpenGraphHom (neighbor k)).comp (Ideal.Quotient.mk _)) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, commonEval,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, originalPencilOpenGraphHom_coefficient, rightHom_coefficient]
  · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, commonEval,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [show Ideal.Quotient.mk _ (Polynomial.X : Polynomial (OriginalPencilConeAlgebra (neighbor k))) =
        originalPencilChartParameter (neighbor k) from rfl, originalPencilOpenGraphHom_parameter, original_parameter]

def overlapHom (k : Fin 4) : OriginalPencilOverlapAlgebra 0 (neighbor k) →+* Coefficients k :=
  Ideal.Quotient.lift _ (commonEval k) (by
    change Ideal.span {originalPencilCommonFaceLeftPolynomial 0 (neighbor k)} ≤ RingHom.ker (commonEval k)
    apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change ((commonEval k).comp (Polynomial.mapRingHom (originalPencilCommonFaceLeft 0 (neighbor k)))) _ = 0
    rw [commonEval_left]
    simp only [RingHom.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero, map_zero])

theorem overlap_left (k : Fin 4) :
    (overlapHom k).comp (originalPencilOverlapLeftHom 0 (neighbor k)) =
      (leftHom k).comp (originalPencilOpenGraphHom 0) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro p
  change overlapHom k (originalPencilOverlapLeftHom 0 (neighbor k) (Ideal.Quotient.mk _ p)) = _
  rw [originalPencilOverlapLeftHom_mk, overlapHom, Ideal.Quotient.lift_mk]
  exact RingHom.congr_fun (commonEval_left k) p

theorem overlap_right (k : Fin 4) :
    (overlapHom k).comp (originalPencilOverlapRightHom 0 (neighbor k)) =
      (rightHom k).comp (originalPencilOpenGraphHom (neighbor k)) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro p
  change overlapHom k (originalPencilOverlapRightHom 0 (neighbor k) (Ideal.Quotient.mk _ p)) = _
  rw [originalPencilOverlapRightHom_mk, overlapHom, Ideal.Quotient.lift_mk]
  exact RingHom.congr_fun (commonEval_right k) p

theorem graph_glued (k : Fin 4) :
    OriginalExceptionalCommonPrincipalOpen.toBase k ≫ originalPencilGlobalGraphOpen 0 =
    Spec.map (CommRingCat.ofHom (rightHom k)) ≫ originalPencilGlobalGraphOpen (neighbor k) := by
  let q : Spec (CommRingCat.of (Coefficients k)) ⟶ OriginalPencilSchemeOverlap 0 (neighbor k) :=
    Spec.map (CommRingCat.ofHom (R := OriginalPencilOverlapAlgebra 0 (neighbor k))
      (S := Coefficients k) (overlapHom k))
  have hl : q ≫ originalPencilSchemeLeft 0 (neighbor k) =
      OriginalExceptionalCommonPrincipalOpen.toBase k ≫ originalPencilOpenGraphSpec 0 := by
    unfold q originalPencilSchemeLeft OriginalExceptionalCommonPrincipalOpen.toBase originalPencilOpenGraphSpec
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, overlap_left] <;> rfl
  have hr : q ≫ originalPencilSchemeRight 0 (neighbor k) =
      Spec.map (CommRingCat.ofHom (rightHom k)) ≫ originalPencilOpenGraphSpec (neighbor k) := by
    unfold q originalPencilSchemeRight originalPencilOpenGraphSpec
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, overlap_right] <;> rfl
  have h := (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing 0 (neighbor k)).w
  have he := congrArg (fun m => q ≫ m) h
  calc
    _ = (OriginalExceptionalCommonPrincipalOpen.toBase k ≫ originalPencilOpenGraphSpec 0) ≫
        originalPencilGlobalFamilyChart 0 := (Category.assoc _ _ _).symm
    _ = (q ≫ originalPencilSchemeLeft 0 (neighbor k)) ≫ originalPencilGlobalFamilyChart 0 :=
      congrArg (fun m => m ≫ originalPencilGlobalFamilyChart 0) hl.symm
    _ = (q ≫ originalPencilSchemeRight 0 (neighbor k)) ≫ originalPencilGlobalFamilyChart (neighbor k) :=
      (Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _).symm)
    _ = (Spec.map (CommRingCat.ofHom (rightHom k)) ≫ originalPencilOpenGraphSpec (neighbor k)) ≫
        originalPencilGlobalFamilyChart (neighbor k) :=
      congrArg (fun m => m ≫ originalPencilGlobalFamilyChart (neighbor k)) hr
    _ = _ := Category.assoc _ _ _

def chartCoefficient (a : Fin 11) : OriginalPencilSchemeChart a ⟶ Spec (CommRingCat.of (OriginalPencilConeAlgebra a)) :=
  Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp Polynomial.C))

theorem chartCoefficient_graph (a : Fin 11) : originalPencilOpenGraphSpec a ≫ chartCoefficient a =
    localizationAwaySpecι (OriginalPencilConeAlgebra a) (originalPencilSparseSection a) := by
  have hh : (originalPencilOpenGraphHom a).comp ((Ideal.Quotient.mk _).comp Polynomial.C) =
    algebraMap (OriginalPencilConeAlgebra a) (OriginalPencilOpenCoefficients a) :=
    RingHom.ext (originalPencilOpenGraphHom_coefficient a)
  unfold originalPencilOpenGraphSpec chartCoefficient localizationAwaySpecι
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hh]

theorem original_chart_coefficient (k f : Fin 4) :
    OriginalSectorCharts.toOriginal (i k) (OriginalSmoothActualFacePresentation.selectedChart f) ≫ chartCoefficient (i k).succ =
      Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)) ≫
      Spec.map (CommRingCat.ofHom (originalPencilSmoothCoefficientEquiv (i k)).toRingHom) := by
  have hm : (originalPencilSmoothChartEquiv (i k)).toRingHom.comp ((Ideal.Quotient.mk _).comp Polynomial.C) =
      ((Ideal.Quotient.mk _).comp Polynomial.C).comp (originalPencilSmoothCoefficientEquiv (i k)).toRingHom :=
    RingHom.ext (originalPencilSmoothChartEquiv_coefficient (i k))
  change Spec.map (CommRingCat.ofHom (OriginalSectorCharts.rawPencilHom (i k) _)) ≫
    Spec.map (CommRingCat.ofHom (originalPencilSmoothChartEquiv (i k)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp Polynomial.C)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hm, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem right_coefficient (k : Fin 4) :
    baseMap k ≫ Spec.map (CommRingCat.ofHom (originalPencilSmoothCoefficientEquiv (i k)).toRingHom) =
    Spec.map (CommRingCat.ofHom (rightHom k)) ≫ localizationAwaySpecι (OriginalPencilConeAlgebra (neighbor k))
      (originalPencilSparseSection (neighbor k)) := by
  have he : (baseHom k).comp (originalPencilSmoothCoefficientEquiv (i k)).toRingHom =
      (rightHom k).comp (algebraMap (OriginalPencilConeAlgebra (neighbor k)) (OriginalPencilOpenCoefficients (neighbor k))) := by
    apply RingHom.ext
    intro a
    change algebraMap (Face k) (Coefficients k) (originalPencilCommonFaceRight 0 (neighbor k)
      ((originalPencilSmoothCoefficientEquiv (i k)).symm ((originalPencilSmoothCoefficientEquiv (i k)) a))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact (rightHom_coefficient k a).symm
  change Spec.map (CommRingCat.ofHom (baseHom k)) ≫
    Spec.map (CommRingCat.ofHom (originalPencilSmoothCoefficientEquiv (i k)).toRingHom) =
    Spec.map (CommRingCat.ofHom (rightHom k)) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (OriginalPencilConeAlgebra (neighbor k)) (OriginalPencilOpenCoefficients (neighbor k))))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, he] <;> rfl

theorem down_original_graph (k f : Fin 4) :
    downToFinal k f ≫ OriginalSectorFinal.toOriginal (i k) =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (rightHom k)) ≫ originalPencilOpenGraphSpec (neighbor k) := by
  let a : SmoothDown k f ⟶ OriginalPencilSchemeChart (neighbor k) :=
    downToFinal k f ≫ OriginalSectorFinal.toOriginal (originalExceptionalNeighbor k)
  let b : SmoothDown k f ⟶ Spec (CommRingCat.of (OriginalPencilOpenCoefficients (neighbor k))) := pullback.snd
    (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f))) (baseMap k) ≫
    Spec.map (CommRingCat.ofHom (rightHom k))
  have h : a ≫ chartCoefficient (neighbor k) =
      b ≫ localizationAwaySpecι (OriginalPencilConeAlgebra (neighbor k)) (originalPencilSparseSection (neighbor k)) := by
    dsimp only [a,b]
    erw [Category.assoc, downToFinal_original_assoc k f]
    have ht := congrArg (fun v => pullback.fst
      (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f))) (baseMap k) ≫ v)
      (original_chart_coefficient k f)
    refine ht.trans ?_
    erw [← Category.assoc, pullback.condition, Category.assoc, right_coefficient]
    rfl
  have hr : Set.range a ⊆ Set.range (originalPencilOpenGraphSpec (neighbor k)) := by
    rintro _ ⟨v,rfl⟩
    apply (Set.ext_iff.mp (originalPencilOpenGraphSpec_range (neighbor k)) (a v)).mpr
    have hv := congrArg (fun m => m v) h
    simp only [Scheme.Hom.comp_apply] at hv
    have hu := (show Set.range (localizationAwaySpecι (OriginalPencilConeAlgebra (neighbor k))
        (originalPencilSparseSection (neighbor k))) =
        (PrimeSpectrum.basicOpen (originalPencilSparseSection (neighbor k)) :
          Set (PrimeSpectrum (OriginalPencilConeAlgebra (neighbor k)))) from
          range_localizationAwaySpecι (originalPencilSparseSection (neighbor k)))
    have hmem : chartCoefficient (neighbor k) (a v) ∈ Set.range (localizationAwaySpecι
        (OriginalPencilConeAlgebra (neighbor k)) (originalPencilSparseSection (neighbor k))) :=
      ⟨b v,hv.symm⟩
    rw [hu] at hmem
    exact hmem
  letI := originalPencilOpenGraphSpec_isOpenImmersion (neighbor k)
  let c := IsOpenImmersion.lift (originalPencilOpenGraphSpec (neighbor k)) a hr
  have hc : c ≫ originalPencilOpenGraphSpec (neighbor k) = a := IsOpenImmersion.lift_fac _ _ _
  letI := localizationAwaySpecι_isOpenImmersion (OriginalPencilConeAlgebra (neighbor k))
    (originalPencilSparseSection (neighbor k))
  have hcb : c = b := by
    apply (cancel_mono (localizationAwaySpecι (OriginalPencilConeAlgebra (neighbor k))
      (originalPencilSparseSection (neighbor k)))).mp
    calc
      _ = c ≫ originalPencilOpenGraphSpec (neighbor k) ≫ chartCoefficient (neighbor k) :=
        congrArg (fun v => c ≫ v) (chartCoefficient_graph (neighbor k)).symm
      _ = a ≫ chartCoefficient (neighbor k) :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ chartCoefficient (neighbor k)) hc)
      _ = _ := h
  change a = b ≫ originalPencilOpenGraphSpec (neighbor k)
  rw [← hcb, hc]

theorem face_original (k f : Fin 4) :
    exceptionalToSmoothFinal k f ≫ OriginalSectorFinal.toOriginal (i k) ≫ originalPencilGlobalFamilyChart (i k).succ =
    descendedToFinal k f ≫ OriginalExceptionalFinal.toOriginal := by
  simp only [OriginalExceptionalSmoothSparse.exceptional_original,
    OriginalExceptionalNeighborWholeFaceCover.base_identification]
  rw [← Category.assoc (descendedToFinal k f), exceptional_coefficient, Category.assoc, graph_glued]
  unfold exceptionalToSmoothFinal
  simp only [Category.assoc]
  rw [← Category.assoc (downToFinal k f), down_original_graph]
  change ((actualDescendedComparison k f).hom ≫ pullback.snd _ _ ≫
      Spec.map (CommRingCat.ofHom (rightHom k)) ≫ originalPencilOpenGraphSpec (neighbor k)) ≫
      originalPencilGlobalFamilyChart (neighbor k) =
    commonBase k f ≫ Spec.map (CommRingCat.ofHom (rightHom k)) ≫ originalPencilGlobalGraphOpen (neighbor k)
  unfold originalPencilGlobalGraphOpen
  simp only [Category.assoc, OriginalCrossedFixedFinalOpenComparison.comparison_commonBase_assoc]

theorem forward_original (k : Fin 4) :
    forward k ≫ OriginalSectorFinal.toOriginal (i k) ≫ originalPencilGlobalFamilyChart (i k).succ =
      (commonOpen k).ι ≫ OriginalExceptionalFinal.toOriginal := by
  apply pieceGlue_hom_ext _ _ _ (cover k)
  intro f
  rw [← Category.assoc, forward_face]
  rw [← Category.assoc (opensLift (commonOpen k) (descendedToFinal k f) (face_range k f)), opensLift_ι]
  exact face_original k f

theorem forward_quadratic (k : Fin 4) :
    forward k ≫ OriginalSectorFinal.toGlobalQuadratic (i k) =
      (commonOpen k).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic := by
  apply pullback.hom_ext
  · change (forward k ≫ OriginalSectorFinal.toGlobalQuadratic (i k)) ≫ originalPencilGlobalQuadraticProjection =
      ((commonOpen k).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic) ≫ originalPencilGlobalQuadraticProjection
    simpa only [Category.assoc, OriginalSectorOriginalBase.toGlobalQuadratic_projection,
      OriginalExceptionalFinal.toOriginal] using forward_original k
  · change (forward k ≫ OriginalSectorFinal.toGlobalQuadratic (i k)) ≫ originalPencilGlobalQuadraticParameter =
      ((commonOpen k).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic) ≫ originalPencilGlobalQuadraticParameter
    simpa only [Category.assoc, OriginalSectorGlued.toGlobalQuadratic_parameter,
      OriginalExceptionalFinal.toGlobalQuadratic_parameter] using forward_parameter k

theorem wholeIso_quadratic (k : Fin 4) :
    (wholeIso k).hom ≫ (smoothUnion k).ι ≫ OriginalSectorFinal.toGlobalQuadratic (i k) =
      (commonOpen k).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic := by
  change forwardToUnion k ≫ (smoothUnion k).ι ≫ _ = _
  rw [← Category.assoc, forwardToUnion, opensLift_ι, forward_quadratic]

def literalZeroMap (k : Fin 4) :
    pullback ((commonOpen k).ι ≫ OriginalExceptionalFinal.parameter) (polynomialZeroLocusι ℂ) ⟶
    pullback ((smoothUnion k).ι ≫ OriginalSectorFinal.parameter (i k)) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ (wholeIso k).hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using (wholeIso_parameter k).symm) (by simp)

instance (k : Fin 4) : IsIso (literalZeroMap k) := by
  unfold literalZeroMap
  infer_instance

def literalZeroIso (k : Fin 4) :
    pullback ((commonOpen k).ι ≫ OriginalExceptionalFinal.parameter) (polynomialZeroLocusι ℂ) ≅
    pullback ((smoothUnion k).ι ≫ OriginalSectorFinal.parameter (i k)) (polynomialZeroLocusι ℂ) :=
  asIso (literalZeroMap k)

theorem literalZeroIso_fst (k : Fin 4) :
    (literalZeroIso k).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (wholeIso k).hom := by
  simp only [literalZeroIso, asIso_hom, literalZeroMap, pullback.map, pullback.lift_fst]

theorem correspondence_in_union (j : Fin 10) (z : OriginalExceptionalSmoothSparse.Overlap j) :
    ∃ k : Fin 4, ∃ x : (commonOpen k).toScheme,
      (commonOpen k).ι x = OriginalExceptionalSmoothSparse.exceptional j z := by
  obtain ⟨k,hk⟩ := OriginalExceptionalNeighborReduction.actual_correspondence_neighbor_cover j z
  rw [← OriginalExceptionalNeighborWholeFaceCover.commonOpen_eq_neighbor] at hk
  exact ⟨k,⟨_,hk⟩,rfl⟩

end OriginalCrossedWholeTriangles
end
end E11Paper1
