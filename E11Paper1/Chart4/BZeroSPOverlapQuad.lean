module

public import E11Paper1.Chart4.BZeroSPOverlapCharts

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP, SP1: the actual quadratic S/P overlap (ring level)

`T_S = A_S[s]/(s² - t)` and `T_P = A_P[s]/(s² - t)` are the ACTUAL sparse and second-slope
quadratic chart rings of `BZeroChart1QuadraticFamily` (`s` = `AdjoinRoot.root`, original `t`).
The raw overlap is the EXISTING `bZeroSPEquiv : S[1/k] ≃ P[1/h]` with RECIPROCAL slopes
(`k ↦ 1/h`, `x1 ↦ h b_P`; `h ↦ 1/k`, `b_P ↦ x1 k`), preserving the literal first relations
`x0 - B k` and `B(x0, h b_P, a_P, c_P) - x0 h` (`B` in the actual original coordinates).

We construct the quadratic transition maps (base change of the raw transitions, `s ↦ s`)
`Θ : T_P → T_S[1/k]` and `Θ' : T_S → T_P[1/h]`, and prove the glue conditions inside
`BZeroChart1QuadraticFamily`, using the EXISTING raw pullback square `bZeroChart1Raw_pullback_SP`.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- The actual sparse quadratic chart ring `A_S[s]/(s² - t)`. -/
abbrev SPQuadS := BZeroChart1QuadChartRing .sparse
/-- The actual second-slope quadratic chart ring `A_P[s]/(s² - t)`. -/
abbrev SPQuadP := BZeroChart1QuadChartRing .secondSlope

/-- `k` (raw coordinate 5 of `S`) in the quadratic chart. -/
abbrev spQk : SPQuadS := AdjoinRoot.of _ (chartX 5)
/-- `h` (raw coordinate 5 of `P`) in the quadratic chart. -/
abbrev spQh : SPQuadP := AdjoinRoot.of _ (chartX 5)

/-- `T_S[1/k]`. -/
abbrev SPQuadSLoc := Localization.Away spQk
/-- `T_P[1/h]`. -/
abbrev SPQuadPLoc := Localization.Away spQh

theorem spQk_unit : IsUnit (algebraMap SPQuadS SPQuadSLoc spQk) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem spQh_unit : IsUnit (algebraMap SPQuadP SPQuadPLoc spQh) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- `A_S → T_S → T_S[1/k]`. -/
def spOfS : BZeroIncidenceChartRing .sparse →ₐ[ℂ] SPQuadSLoc :=
  (IsScalarTower.toAlgHom ℂ SPQuadS SPQuadSLoc).comp
    (IsScalarTower.toAlgHom ℂ (BZeroRawChartRing (bZeroChart1ChartRels .sparse)) SPQuadS)

/-- `A_P → T_P → T_P[1/h]`. -/
def spOfP : BZeroSecondChartRing .slope →ₐ[ℂ] SPQuadPLoc :=
  (IsScalarTower.toAlgHom ℂ SPQuadP SPQuadPLoc).comp
    (IsScalarTower.toAlgHom ℂ (BZeroRawChartRing (bZeroChart1ChartRels .secondSlope)) SPQuadP)

theorem spOfS_apply (x : BZeroIncidenceChartRing .sparse) :
    spOfS x = algebraMap SPQuadS SPQuadSLoc (AdjoinRoot.of _ x) := rfl

theorem spOfP_apply (x : BZeroSecondChartRing .slope) :
    spOfP x = algebraMap SPQuadP SPQuadPLoc (AdjoinRoot.of _ x) := rfl

theorem spOfS_unit : ∀ y : Submonoid.powers bZeroSk, IsUnit (spOfS y) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow]
  exact spQk_unit.pow n

theorem spOfP_unit : ∀ y : Submonoid.powers bZeroPh, IsUnit (spOfP y) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow]
  exact spQh_unit.pow n

/-- `A_S[1/k] → T_S[1/k]`. -/
def spPsiS : BZeroIncidenceOverlapRing .sparse →ₐ[ℂ] SPQuadSLoc :=
  IsLocalization.liftAlgHom spOfS_unit

/-- `A_P[1/h] → T_P[1/h]`. -/
def spPsiP : BZeroPOverlapS →ₐ[ℂ] SPQuadPLoc := IsLocalization.liftAlgHom spOfP_unit

theorem spPsiS_algebraMap (x : BZeroIncidenceChartRing .sparse) :
    spPsiS (algebraMap _ _ x) = spOfS x := IsLocalization.lift_eq _ _

theorem spPsiP_algebraMap (x : BZeroSecondChartRing .slope) :
    spPsiP (algebraMap _ _ x) = spOfP x := IsLocalization.lift_eq _ _

/-! ## The quadratic transition maps -/

theorem spoTheta_root :
    (Polynomial.X ^ 2 - Polynomial.C (chartX 4 :
      BZeroRawChartRing (bZeroChart1ChartRels .secondSlope))).eval₂
      (spPsiS.comp bZeroPtoSk).toRingHom
      (algebraMap SPQuadS SPQuadSLoc (AdjoinRoot.root _)) = 0 := by
  erw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  rw [← map_pow, quadraticEquation_root_sq]
  erw [Polynomial.eval₂_C]
  change _ - spPsiS (bZeroPtoSk (chartX 4)) = 0
  rw [bZeroPtoSk_X]
  change _ - spPsiS (algebraMap _ _ (chartX 4)) = 0
  rw [spPsiS_algebraMap, spOfS_apply]; exact sub_self _

theorem spoTheta'_root :
    (Polynomial.X ^ 2 - Polynomial.C (chartX 4 :
      BZeroRawChartRing (bZeroChart1ChartRels .sparse))).eval₂
      (spPsiP.comp bZeroStoPh).toRingHom
      (algebraMap SPQuadP SPQuadPLoc (AdjoinRoot.root _)) = 0 := by
  erw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  rw [← map_pow, quadraticEquation_root_sq]
  erw [Polynomial.eval₂_C]
  change _ - spPsiP (bZeroStoPh (chartX 4)) = 0
  rw [bZeroStoPh_X]
  change _ - spPsiP (algebraMap _ _ (chartX 4)) = 0
  rw [spPsiP_algebraMap, spOfP_apply]; exact sub_self _

/-- **`Θ : T_P → T_S[1/k]`**: the reciprocal substitution `b_P ↦ x1 k`, `h ↦ 1/k` of
`bZeroPtoSk` (all other original coordinates, including the ORIGINAL `t`, fixed), and `s ↦ s`. -/
def spoTheta : SPQuadP →ₐ[ℂ] SPQuadSLoc :=
  AdjoinRoot.liftAlgHom _ (spPsiS.comp bZeroPtoSk) _ spoTheta_root

/-- **`Θ' : T_S → T_P[1/h]`**: `x1 ↦ h b_P`, `k ↦ 1/h`, and `s ↦ s`. -/
def spoTheta' : SPQuadS →ₐ[ℂ] SPQuadPLoc :=
  AdjoinRoot.liftAlgHom _ (spPsiP.comp bZeroStoPh) _ spoTheta'_root

theorem spoTheta_of (x : BZeroSecondChartRing .slope) :
    spoTheta (AdjoinRoot.of _ x) = spPsiS (bZeroPtoSk x) :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ x

theorem spoTheta_root_eq : spoTheta (AdjoinRoot.root _) =
    algebraMap SPQuadS SPQuadSLoc (AdjoinRoot.root _) := by
  simp [spoTheta, AdjoinRoot.liftAlgHom, AdjoinRoot.lift_root]

theorem spoTheta'_of (x : BZeroIncidenceChartRing .sparse) :
    spoTheta' (AdjoinRoot.of _ x) = spPsiP (bZeroStoPh x) :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ x

theorem spoTheta'_root_eq : spoTheta' (AdjoinRoot.root _) =
    algebraMap SPQuadP SPQuadPLoc (AdjoinRoot.root _) := by
  simp [spoTheta', AdjoinRoot.liftAlgHom, AdjoinRoot.lift_root]

/-! ## The glue conditions inside `BZeroChart1QuadraticFamily` -/

theorem spOfS_comp :
    (algebraMap SPQuadS SPQuadSLoc).comp (AdjoinRoot.of _) =
      spPsiS.toRingHom.comp (algebraMap (BZeroIncidenceChartRing .sparse)
        (BZeroIncidenceOverlapRing .sparse)) :=
  RingHom.ext fun x => (spPsiS_algebraMap x).symm

theorem spOfP_comp :
    (algebraMap SPQuadP SPQuadPLoc).comp (AdjoinRoot.of _) =
      spPsiP.toRingHom.comp (algebraMap (BZeroSecondChartRing .slope) BZeroPOverlapS) :=
  RingHom.ext fun x => (spPsiP_algebraMap x).symm

theorem spoTheta_comp_of : spoTheta.toRingHom.comp (AdjoinRoot.of _) =
    spPsiS.toRingHom.comp bZeroPtoSk.toRingHom :=
  RingHom.ext fun x => spoTheta_of x

theorem spoTheta'_comp_of : spoTheta'.toRingHom.comp (AdjoinRoot.of _) =
    spPsiP.toRingHom.comp bZeroStoPh.toRingHom :=
  RingHom.ext fun x => spoTheta'_of x

theorem bZeroSPOverlapIncl_S_eq : bZeroIncidenceOverlapInclusion .sparse =
    Spec.map (CommRingCat.ofHom (algebraMap (BZeroIncidenceChartRing .sparse)
      (BZeroIncidenceOverlapRing .sparse))) := rfl

private theorem spSpec_comp_factor {A B C D : Type} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] {Y : Scheme} (f : A →+* B) (g : B →+* C)
    (f' : A →+* D) (g' : D →+* C) (h : g.comp f = g'.comp f')
    (ι : Spec (CommRingCat.of A) ⟶ Y) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) ≫ ι =
      Spec.map (CommRingCat.ofHom g') ≫ Spec.map (CommRingCat.ofHom f') ≫ ι := by
  have hm : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom g') ≫ Spec.map (CommRingCat.ofHom f') :=
    (spec_map_comp_ofHom f g).trans
      ((congrArg (fun k => Spec.map (CommRingCat.ofHom k)) h).trans
        (spec_map_comp_ofHom f' g').symm)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ ι) hm).trans (Category.assoc _ _ _))

/-- **Glue condition (S side)**: on `Spec T_S[1/k]` the chart embedding of `T_S` agrees with
`Spec Θ` followed by the chart embedding of `T_P`, inside `BZeroChart1QuadraticFamily`. -/
theorem spoQuad_glueS :
    Spec.map (CommRingCat.ofHom (algebraMap SPQuadS SPQuadSLoc)) ≫
        bZeroChart1QuadChartι .sparse =
      Spec.map (CommRingCat.ofHom spoTheta.toRingHom) ≫ bZeroChart1QuadChartι .secondSlope := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, quadChartι_toModified', quadChartι_toModified']
    have h := bZeroChart1Raw_pullback_SP.w
    rw [bZeroSPInclP_eq] at h
    exact (spSpec_comp_factor _ _ _ _ spOfS_comp _).trans
      ((congrArg (fun k => Spec.map (CommRingCat.ofHom spPsiS.toRingHom) ≫ k) h).trans
        (spSpec_comp_factor _ _ _ _ spoTheta_comp_of _).symm)
  · rw [Category.assoc, Category.assoc, quadChartι_parameter', quadChartι_parameter',
      spec_map_comp_ofHom, spec_map_comp_ofHom]
    congr 2
    have h1 := principalParameterHom_comp_algHom (IsScalarTower.toAlgHom ℂ SPQuadS SPQuadSLoc)
      (AdjoinRoot.root _)
    have h2 := principalParameterHom_comp_algHom spoTheta (AdjoinRoot.root _)
    rw [spoTheta_root_eq] at h2
    exact h1.trans h2.symm

/-- **Glue condition (P side)**. -/
theorem spoQuad_glueP :
    Spec.map (CommRingCat.ofHom (algebraMap SPQuadP SPQuadPLoc)) ≫
        bZeroChart1QuadChartι .secondSlope =
      Spec.map (CommRingCat.ofHom spoTheta'.toRingHom) ≫ bZeroChart1QuadChartι .sparse := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, quadChartι_toModified', quadChartι_toModified']
    refine (spSpec_comp_factor _ _ _ _ spOfP_comp _).trans
      (Eq.trans ?_ (spSpec_comp_factor _ _ _ _ spoTheta'_comp_of _).symm)
    apply congrArg (fun k => Spec.map (CommRingCat.ofHom spPsiP.toRingHom) ≫ k)
    have h := bZeroChart1Raw_pullback_SP.w
    have e : Spec.map (CommRingCat.ofHom (algebraMap (BZeroSecondChartRing .slope) BZeroPOverlapS)) =
        Spec.map (CommRingCat.ofHom bZeroSPEquiv.toRingHom) ≫ bZeroSPInclP := by
      rw [bZeroSPInclP, ← Category.assoc, spec_map_ringEquiv_comp_symm', Category.id_comp]
    have eS : Spec.map (CommRingCat.ofHom bZeroSPEquiv.toRingHom) ≫
        bZeroIncidenceOverlapInclusion .sparse =
        Spec.map (CommRingCat.ofHom bZeroStoPh.toRingHom) := by
      rw [bZeroSPOverlapIncl_S_eq, spec_map_comp_ofHom]
      exact congrArg (fun k => Spec.map (CommRingCat.ofHom k))
        (RingHom.ext fun x => bZeroSPEquiv_algebraMap x)
    exact (congrArg (fun k => k ≫ bZeroChart1RawChartι .secondSlope) e).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => Spec.map (CommRingCat.ofHom bZeroSPEquiv.toRingHom) ≫ k) h.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun k => k ≫ bZeroChart1RawChartι .sparse) eS))))
  · rw [Category.assoc, Category.assoc, quadChartι_parameter', quadChartι_parameter',
      spec_map_comp_ofHom, spec_map_comp_ofHom]
    congr 2
    have h1 := principalParameterHom_comp_algHom (IsScalarTower.toAlgHom ℂ SPQuadP SPQuadPLoc)
      (AdjoinRoot.root _)
    have h2 := principalParameterHom_comp_algHom spoTheta' (AdjoinRoot.root _)
    rw [spoTheta'_root_eq] at h2
    exact h1.trans h2.symm

end
end E11Paper1.Chart4
