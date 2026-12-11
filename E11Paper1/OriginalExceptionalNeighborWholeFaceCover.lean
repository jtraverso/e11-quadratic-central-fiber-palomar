module

public import E11Paper1.OriginalExceptionalDescendedWholeFaceCover

@[expose] public section

/-! Identification of the whole four-face cover with the ORIGINAL neighboring
pencil overlaps, and an unconditional cover of every actual correspondence. -/
namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalNeighborWholeFaceCover
open OriginalExceptionalFaceLattice OriginalExceptionalActualDescent
  OriginalExceptionalDescendedWholeFaceCover OriginalExceptionalCoveredWholeFaceCover
open OriginalExceptionalActualCommonBase
abbrev C0 := OriginalExceptionalFinal.Coefficients
abbrev U0 := QuadraticUnitCover OriginalExceptionalFinal.unit

theorem target_coefficient : OriginalExceptionalFinal.targetIso.hom ≫
    Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X^2 - C (originalPencilOpenParameter 0)))) =
    Spec.map (CommRingCat.ofHom (algebraMap C0 (QuadraticEquationAlgebra OriginalExceptionalFinal.q))) := by
  change Spec.map (CommRingCat.ofHom OriginalExceptionalFinal.targetEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro a
  exact OriginalExceptionalFinal.targetEquiv.commutes a

theorem normalized_family_base : quadraticUnitTrivializedFamilyMap OriginalExceptionalFinal.unit
    (OriginalExceptionalFinal.coefficientHom (e11BaseQuarticMonomial ℂ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap C0 (QuadraticEquationAlgebra OriginalExceptionalFinal.q))) =
    equationCoverCoefficients ≫ quadraticUnitCoverMap OriginalExceptionalFinal.unit := by
  change Spec.map (CommRingCat.ofHom (quadraticUnitBaseChangeEquiv OriginalExceptionalFinal.unit
      (OriginalExceptionalFinal.coefficientHom (e11BaseQuarticMonomial ℂ))).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (quadraticEquationBaseChangeHom (algebraMap C0 U0) OriginalExceptionalFinal.q)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap C0 (QuadraticEquationAlgebra OriginalExceptionalFinal.q))) =
    Spec.map (CommRingCat.ofHom (algebraMap U0 EquationCover)) ≫ Spec.map (CommRingCat.ofHom (algebraMap C0 U0))
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  change CommRingCat.ofHom
    ((quadraticUnitBaseChangeEquiv OriginalExceptionalFinal.unit
      (OriginalExceptionalFinal.coefficientHom (e11BaseQuarticMonomial ℂ))).toRingEquiv.toRingHom.comp
       ((quadraticEquationBaseChangeHom (algebraMap C0 U0) OriginalExceptionalFinal.q).comp
         (algebraMap C0 (QuadraticEquationAlgebra OriginalExceptionalFinal.q)))) = _
  congr 1
  apply RingHom.ext
  intro a
  change quadraticUnitBaseChangeEquiv OriginalExceptionalFinal.unit _
    (quadraticEquationBaseChangeHom (algebraMap C0 U0) OriginalExceptionalFinal.q (AdjoinRoot.of _ a)) = _
  rw [quadraticEquationBaseChangeHom_of]
  exact (quadraticUnitBaseChangeEquiv OriginalExceptionalFinal.unit
    (OriginalExceptionalFinal.coefficientHom (e11BaseQuarticMonomial ℂ))).commutes (algebraMap C0 U0 a)

/-- The base map used in the face cover is the ACTUAL original coefficient
projection of the fixed exceptional final model. -/
theorem base_identification : OriginalExceptionalSmoothSparse.exceptionalCoefficient = base := by
  apply (cancel_epi descent).mp
  let f := e11UnitDescendedExceptionalFamilyMap ℂ OriginalExceptionalFinal.unit
    OriginalExceptionalFinal.coefficientHom
  let t := OriginalExceptionalFinal.targetIso.hom
  let c := Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X^2 - C (originalPencilOpenParameter 0))))
  let c₀ := Spec.map (CommRingCat.ofHom (algebraMap C0 (QuadraticEquationAlgebra OriginalExceptionalFinal.q)))
  let g := quadraticUnitTrivializedFamilyMap OriginalExceptionalFinal.unit
    (OriginalExceptionalFinal.coefficientHom (e11BaseQuarticMonomial ℂ))
  let p := pullback.snd equationMap OriginalExceptionalActualFace.coverMap
  have hd : descent ≫ f = p ≫ g :=
    e11UnitExceptionalGlobalDescentMap_over_family ℂ OriginalExceptionalFinal.unit
      OriginalExceptionalFinal.coefficientHom
  change descent ≫ (f ≫ t) ≫ c = descent ≫ base
  exact (congrArg (fun m => descent ≫ m) (Category.assoc f t c)).trans
    ((congrArg (fun m => descent ≫ f ≫ m) target_coefficient).trans
      ((Category.assoc descent f c₀).symm.trans
        ((congrArg (fun m => m ≫ c₀) hd).trans
          ((Category.assoc p g c₀).trans
            ((congrArg (fun m => p ≫ m) normalized_family_base).trans
              ((Category.assoc _ _ _).symm.trans descent_square.symm))))))

theorem neighbor_overlap_iff (k : Fin 4) (x : OriginalExceptionalFinal.Model) :
    x ∈ OriginalExceptionalNeighborReduction.smoothOpen (originalExceptionalNeighbor k) ↔
      OriginalExceptionalNeighborReduction.toOriginalChart x ∈
        Set.range (originalPencilSchemeLeft 0 (originalExceptionalNeighbor k).succ) := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := hx
    have he : originalPencilGlobalFamilyChart 0 (OriginalExceptionalNeighborReduction.toOriginalChart x) =
        originalPencilGlobalFamilyChart (originalExceptionalNeighbor k).succ y :=
      (congrArg (fun m => m x) OriginalExceptionalNeighborReduction.toOriginalChart_global).trans hy.symm
    obtain ⟨u,hu,-⟩ := Scheme.exists_preimage_of_isPullback
      (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing 0 (originalExceptionalNeighbor k).succ)
      (OriginalExceptionalNeighborReduction.toOriginalChart x) y he
    exact ⟨u,hu⟩
  · rintro ⟨u,hu⟩
    refine ⟨originalPencilSchemeRight 0 (originalExceptionalNeighbor k).succ u,?_⟩
    have h := congrArg (fun m => m u)
      (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing 0 (originalExceptionalNeighbor k).succ).w
    exact h.symm.trans ((congrArg (originalPencilGlobalFamilyChart 0) hu).trans
      (congrArg (fun m => m x) OriginalExceptionalNeighborReduction.toOriginalChart_global))

/-- The gamma-open in the cover is exactly the required original overlap. -/
theorem commonOpen_eq_neighbor (k : Fin 4) : commonOpen k =
    OriginalExceptionalNeighborReduction.smoothOpen (originalExceptionalNeighbor k) := by
  ext x
  change x ∈ commonOpen k ↔ x ∈ OriginalExceptionalNeighborReduction.smoothOpen (originalExceptionalNeighbor k)
  rw [neighbor_overlap_iff, originalPencilSchemeLeft_range, originalExceptionalNeighbor_face]
  change OriginalExceptionalCommonPrincipalOpen.gammaBase k ∉ (base x).asIdeal ↔
    ∀ l ∉ ({k} : Finset (Fin 4))ᶜ,
      originalPencilChartCoordinate 0 l ∉ (OriginalExceptionalNeighborReduction.toOriginalChart x).asIdeal
  have hc : originalPencilChartCoordinate 0 k ∉ (OriginalExceptionalNeighborReduction.toOriginalChart x).asIdeal ↔
      OriginalExceptionalCommonPrincipalOpen.gammaBase k ∉ (base x).asIdeal := by
    unfold OriginalExceptionalNeighborReduction.toOriginalChart
    rw [base_identification]
    change originalPencilOpenGraphHom 0 (originalPencilChartCoordinate 0 k) ∉ (base x).asIdeal ↔ _
    rw [originalPencilChartCoordinate, originalPencilOpenGraphHom_coefficient]
    rfl
  constructor
  · intro h l hl
    have hlk : l = k := by simpa using hl
    subst l
    exact hc.mpr h
  · intro h
    exact hc.mp (h k (by simp))

theorem neighbor_whole_open_eq (k : Fin 4) :
    OriginalExceptionalNeighborReduction.smoothOpen (originalExceptionalNeighbor k) =
      ⨆ f : Fin 4, (descendedToFinal k f).opensRange := by
  rw [← commonOpen_eq_neighbor, whole_open_eq]

/-- No overlap point of either modified source is discarded. -/
theorem actual_correspondence_cover (j : Fin 10) (z : OriginalExceptionalSmoothSparse.Overlap j) :
    ∃ k f : Fin 4, ∃ v : DescendedFace k f,
      descendedToFinal k f v = OriginalExceptionalSmoothSparse.exceptional j z := by
  obtain ⟨k,hk⟩ := OriginalExceptionalNeighborReduction.actual_correspondence_neighbor_cover j z
  rw [← commonOpen_eq_neighbor] at hk
  obtain ⟨f,v,hv⟩ := OriginalExceptionalDescendedWholeFaceCover.whole_cover k _ hk
  exact ⟨k,f,v,hv⟩

/-- The same coverage on the literal original central correspondence. -/
theorem literal_zero_correspondence_cover (j : Fin 10)
    (z : OriginalExceptionalNeighborReduction.LiteralZeroOverlap j) :
    ∃ k f : Fin 4, ∃ v : DescendedFace k f,
      descendedToFinal k f v = OriginalExceptionalSmoothSparse.exceptional j
        ((pullback.fst (OriginalExceptionalSparseRestriction.parameter j) (polynomialZeroLocusι ℂ)) z) := by
  exact actual_correspondence_cover j _

theorem neighbor_literal_zero_cover (k : Fin 4) (z : OriginalExceptionalFinal.ZeroFiber)
    (hz : OriginalExceptionalFinal.fiberInclusion z ∈ OriginalExceptionalNeighborReduction.smoothOpen (originalExceptionalNeighbor k)) :
    ∃ f : Fin 4, ∃ v : pullback (C := Scheme) (OriginalExceptionalActualParameter.descendedParameter k f) (polynomialZeroLocusι ℂ),
      OriginalExceptionalActualParameter.zeroToFinal k f v = z := by
  rw [← commonOpen_eq_neighbor] at hz
  exact OriginalExceptionalDescendedWholeFaceCover.literal_zero_cover k z hz

end OriginalExceptionalNeighborWholeFaceCover
end
end E11Paper1
