module

public import E11Paper1.OriginalExceptionalCoveredWholeFaceCover

@[expose] public section

/-! Exact four-face cover of the ACTUAL descended exceptional final source
on the original common coefficient open, and its literal s=0 fibre. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalDescendedWholeFaceCover
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace OriginalExceptionalActualDescent
  OriginalExceptionalCoveredWholeFaceCover
abbrev descent := e11UnitExceptionalGlobalDescentMap ℂ OriginalExceptionalFinal.unit OriginalExceptionalFinal.coefficientHom
abbrev base := e11UnitDescendedExceptionalBaseMap ℂ OriginalExceptionalFinal.unit OriginalExceptionalFinal.coefficientHom
abbrev faceDescent (k f : Fin 4) := quadraticAffineSchemeDescentMap (normalizedDeck k f)

@[reassoc]
theorem descent_square : descent ≫ base = coefficientProjection ≫ quadraticUnitCoverMap OriginalExceptionalFinal.unit :=
  OriginalExceptionalFinal.actual_descent.w

@[reassoc]
theorem normalizedToWhole_chart (k f : Fin 4) : normalizedToWhole k f = normalizedToChart k f ≫
    e11UnitTwistedExceptionalChartInclusion OriginalExceptionalFinal.unit ℂ OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f) := by
  let j := exceptionalIndex k f
  let inclusion := e11UnitTwistedExceptionalChartInclusion OriginalExceptionalFinal.unit ℂ
    OriginalExceptionalFinal.coefficientHom j
  let h := (specializedIso k f).hom
  apply pullback.hom_ext
  · change (h ≫ coveredFaceMap k f) ≫ rawProjection =
      (normalizedToChart k f ≫ inclusion) ≫ rawProjection
    have hl := (Category.assoc h (coveredFaceMap k f) rawProjection).trans
      (congrArg (fun t => h ≫ t) (coveredFaceMap_fst k f))
    have hr := (Category.assoc (normalizedToChart k f) inclusion rawProjection).trans
      (congrArg (fun t => normalizedToChart k f ≫ t)
        (e11UnitTwistedExceptionalChartInclusion_fst OriginalExceptionalFinal.unit ℂ
          OriginalExceptionalFinal.coefficientHom j))
    refine hl.trans (Eq.trans ?_ hr.symm)
    unfold normalizedToChart chartFaceIso faceToChart OriginalExceptionalRawWholeFaceCover.faceToGlued
    erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      pullbackRightPullbackFstIso_inv_snd_fst_assoc]
    rfl
  · let p : Covered ⟶ _ := pullback.snd equationMap OriginalExceptionalActualFace.coverMap
    change (h ≫ coveredFaceMap k f) ≫ p = (normalizedToChart k f ≫ inclusion) ≫ p
    have hl := (Category.assoc h (coveredFaceMap k f) p).trans
      (congrArg (fun t => h ≫ t) (coveredFaceMap_snd k f))
    have hr := (Category.assoc (normalizedToChart k f) inclusion p).trans
      (congrArg (fun t => normalizedToChart k f ≫ t)
        (e11UnitTwistedExceptionalChartInclusion_snd OriginalExceptionalFinal.unit ℂ
          OriginalExceptionalFinal.coefficientHom j))
    refine hl.trans (Eq.trans ?_ hr.symm)
    have h₁ : h ≫ pullback.snd (faceToEquation k f) OriginalExceptionalActualFace.coverMap =
        pullback.snd (normalizedToEquation k f) OriginalExceptionalActualFace.coverMap :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    exact h₁.trans ((Category.assoc _ _ _).trans (chartFaceIso_cover k f)).symm

@[reassoc]
theorem global_descent_factor (k f : Fin 4) : normalizedToWhole k f ≫ descent =
    faceDescent k f ≫ descendedToFinal k f := by
  rw [normalizedToWhole_chart, Category.assoc, e11UnitExceptionalGlobalDescentMap_chart]
  change normalizedToChart k f ≫ e11UnitExceptionalChartDescentMap OriginalExceptionalFinal.unit ℂ
    OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f) ≫ OriginalExceptionalFinal.chart (exceptionalIndex k f) =
    faceDescent k f ≫ descendedToChart k f ≫ OriginalExceptionalFinal.chart (exceptionalIndex k f)
  rw [descent_factor_assoc]

@[reassoc]
theorem face_base (k f : Fin 4) : faceDescent k f ≫ descendedToFinal k f ≫ base =
    coverProjection k f ≫ quadraticUnitCoverMap OriginalExceptionalFinal.unit := by
  rw [← Category.assoc, ← global_descent_factor, Category.assoc, descent_square,
    ← Category.assoc, normalized_coefficient]

instance descent_surjective : Surjective descent :=
  (e11UnitExceptionalGlobalDescentMap_fpqc ℂ OriginalExceptionalFinal.unit OriginalExceptionalFinal.coefficientHom).1.1
instance faceDescent_surjective (k f : Fin 4) : Surjective (faceDescent k f) :=
  MorphismProperty.of_isPullback (OriginalExceptionalActualParameter.effective_descent k f).flip
    (quadraticUnitCoverMap_surjective_general OriginalExceptionalFinal.unit)

def commonOpen (k : Fin 4) : OriginalExceptionalFinal.Model.Opens :=
  base ⁻¹ᵁ PrimeSpectrum.basicOpen (OriginalExceptionalCommonPrincipalOpen.gammaBase k)

/-- All points of the FIXED descended final model on the common coefficient
open, including points in the original literal central fibre. -/
theorem whole_cover (k : Fin 4) (x : OriginalExceptionalFinal.Model) (hx : x ∈ commonOpen k) :
    ∃ f : Fin 4, ∃ y : DescendedFace k f, descendedToFinal k f y = x := by
  obtain ⟨z,hz⟩ := descent.surjective x
  have hr : coefficientProjection z ∈ Set.range (OriginalExceptionalCommonRootOpen.coverMap k) := by
    rw [OriginalExceptionalCommonRootOpen.whole_cover_range]
    have h := congrArg (fun m => m z) descent_square
    change base (descent z) = quadraticUnitCoverMap OriginalExceptionalFinal.unit (coefficientProjection z) at h
    change OriginalExceptionalCommonPrincipalOpen.gammaBase k ∉
      (quadraticUnitCoverMap OriginalExceptionalFinal.unit (coefficientProjection z)).asIdeal
    rw [← h, hz]
    exact hx
  obtain ⟨f,y,hy⟩ := OriginalExceptionalCoveredWholeFaceCover.whole_cover k z hr
  refine ⟨f,faceDescent k f y,?_⟩
  have h := congrArg (fun m => m y) (global_descent_factor k f)
  change descent (normalizedToWhole k f y) = descendedToFinal k f (faceDescent k f y) at h
  exact h.symm.trans ((congrArg descent hy).trans hz)

theorem face_in_commonOpen (k f : Fin 4) (v : DescendedFace k f) : descendedToFinal k f v ∈ commonOpen k := by
  obtain ⟨w,hw⟩ := (faceDescent k f).surjective v
  have hr : coverProjection k f w ∈ Set.range (coverProjection k f) := ⟨w,rfl⟩
  have hg := OriginalExceptionalActualCommonBase.cover_range k f hr
  rw [OriginalExceptionalCommonRootOpen.whole_cover_range] at hg
  have hb := congrArg (fun m => m w) (face_base k f)
  change base (descendedToFinal k f (faceDescent k f w)) =
    quadraticUnitCoverMap OriginalExceptionalFinal.unit (coverProjection k f w) at hb
  change OriginalExceptionalCommonPrincipalOpen.gammaBase k ∉ (base (descendedToFinal k f v)).asIdeal
  rw [← hw, hb]
  exact hg

/-- Equality of whole opens, not a statement only on a dense torus. -/
theorem whole_open_eq (k : Fin 4) : commonOpen k = ⨆ f : Fin 4, (descendedToFinal k f).opensRange := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f,y,hy⟩ := whole_cover k x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨f,⟨y,hy⟩⟩
  · intro x hx
    obtain ⟨f,y,hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    rw [← hy]
    exact face_in_commonOpen k f y

/-- Cover of the actual scheme-theoretic s=0 fibre of the SAME final source. -/
theorem literal_zero_cover (k : Fin 4) (z : OriginalExceptionalFinal.ZeroFiber)
    (hz : OriginalExceptionalFinal.fiberInclusion z ∈ commonOpen k) :
    ∃ f : Fin 4, ∃ y : pullback (C := Scheme) (OriginalExceptionalActualParameter.descendedParameter k f) (polynomialZeroLocusι ℂ),
      OriginalExceptionalActualParameter.zeroToFinal k f y = z := by
  obtain ⟨f,v,hv⟩ := whole_cover k (OriginalExceptionalFinal.fiberInclusion z) hz
  obtain ⟨u,_,hu⟩ := Scheme.Pullback.exists_preimage_pullback v z hv
  refine ⟨f,(OriginalExceptionalActualParameter.literalZeroIso k f).inv u,?_⟩
  change (pullback.snd (descendedToFinal k f) OriginalExceptionalFinal.fiberInclusion)
    ((OriginalExceptionalActualParameter.literalZeroIso k f).hom
      ((OriginalExceptionalActualParameter.literalZeroIso k f).inv u)) = z
  have he := congrArg (fun m => m u) (OriginalExceptionalActualParameter.literalZeroIso k f).inv_hom_id
  change (OriginalExceptionalActualParameter.literalZeroIso k f).hom
    ((OriginalExceptionalActualParameter.literalZeroIso k f).inv u) = u at he
  rw [he]
  exact hu

end OriginalExceptionalDescendedWholeFaceCover
end
end E11Paper1
