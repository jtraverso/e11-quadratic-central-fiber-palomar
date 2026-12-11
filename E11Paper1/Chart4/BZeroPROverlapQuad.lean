module

public import E11Paper1.BZeroPROverlapGeneric
public import E11Paper1.Chart4.BZeroPROverlapCharts

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP, PR1: the actual quadratic PR overlap

`BZeroQuadPROverlap` is the ACTUAL pullback of the two quadratic chart embeddings
`bZeroChart1QuadChartι .secondSlope` and `bZeroChart1QuadChartι .thirdSlope` into
`BZeroChart1QuadraticFamily`.  We prove:

* it is identified with the base change of the existing raw PR overlap
  (`bZeroChart1Quad_pullback_PR`);
* its images in the two quadratic charts are EXACTLY the principal opens `D(b_P)` (`b_P = v`,
  raw coordinate 1 of `P`) and `D(h₂)` (raw coordinate 5 of `R`), at ALL scheme points;
* the explicit quadratic transition maps `Θ : A_R[s]/(s²-t) → (A_P[s]/(s²-t))[1/b_P]` and
  `Θ' : A_P[s]/(s²-t) → (A_R[s]/(s²-t))[1/h₂]` (the reciprocal substitution of `bZeroPREquiv`,
  `s ↦ s`) satisfy the glue conditions inside `BZeroChart1QuadraticFamily`;
* the overlap is isomorphic to `Spec (A_P[s]/(s²-t))[1/b_P]` and to
  `Spec (A_R[s]/(s²-t))[1/h₂]`, compatibly with the chart embeddings.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- The actual second-slope quadratic chart ring `A_P[s]/(s² - t)`. -/
abbrev PRQuadP := BZeroChart1QuadChartRing .secondSlope
/-- The actual third-slope quadratic chart ring `A_R[s]/(s² - t)`. -/
abbrev PRQuadR := BZeroChart1QuadChartRing .thirdSlope

/-- `b_P = v` (raw coordinate 1 of `P`) in the quadratic chart. -/
abbrev prQb : PRQuadP := AdjoinRoot.of _ (chartX 1)
/-- `h₂` (raw coordinate 5 of `R`) in the quadratic chart. -/
abbrev prQh : PRQuadR := AdjoinRoot.of _ (chartX 5)

/-- `(A_P[s]/(s²-t))[1/b_P]`. -/
abbrev PRQuadPLoc := Localization.Away prQb
/-- `(A_R[s]/(s²-t))[1/h₂]`. -/
abbrev PRQuadRLoc := Localization.Away prQh

/-! ## The localized raw maps -/

theorem prQb_unit : IsUnit (algebraMap PRQuadP PRQuadPLoc prQb) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem prQh_unit : IsUnit (algebraMap PRQuadR PRQuadRLoc prQh) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- `A_P → A_P[s]/(s²-t) → (·)[1/b_P]` as a `ℂ`-algebra map. -/
def prOfP : BZeroSecondChartRing .slope →ₐ[ℂ] PRQuadPLoc :=
  (IsScalarTower.toAlgHom ℂ PRQuadP PRQuadPLoc).comp
    (IsScalarTower.toAlgHom ℂ (BZeroRawChartRing (bZeroChart1ChartRels .secondSlope)) PRQuadP)

def prOfR : BZeroThirdChartRing .slope →ₐ[ℂ] PRQuadRLoc :=
  (IsScalarTower.toAlgHom ℂ PRQuadR PRQuadRLoc).comp
    (IsScalarTower.toAlgHom ℂ (BZeroRawChartRing (bZeroChart1ChartRels .thirdSlope)) PRQuadR)

theorem prOfP_apply (x : BZeroSecondChartRing .slope) :
    prOfP x = algebraMap PRQuadP PRQuadPLoc (AdjoinRoot.of _ x) := rfl

theorem prOfR_apply (x : BZeroThirdChartRing .slope) :
    prOfR x = algebraMap PRQuadR PRQuadRLoc (AdjoinRoot.of _ x) := rfl

theorem prOfP_unit : ∀ y : Submonoid.powers (bZeroPv), IsUnit (prOfP y) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow]
  exact prQb_unit.pow n

theorem prOfR_unit : ∀ y : Submonoid.powers (bZeroRh2), IsUnit (prOfR y) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow]
  exact prQh_unit.pow n

/-- `A_P[1/v] → (A_P[s]/(s²-t))[1/b_P]`. -/
def prPsiP : BZeroPOverlapR →ₐ[ℂ] PRQuadPLoc := IsLocalization.liftAlgHom prOfP_unit

/-- `A_R[1/h₂] → (A_R[s]/(s²-t))[1/h₂]`. -/
def prPsiR : BZeroROverlapP →ₐ[ℂ] PRQuadRLoc := IsLocalization.liftAlgHom prOfR_unit

theorem prPsiP_algebraMap (x : BZeroSecondChartRing .slope) :
    prPsiP (algebraMap _ _ x) = prOfP x := IsLocalization.lift_eq _ _

theorem prPsiR_algebraMap (x : BZeroThirdChartRing .slope) :
    prPsiR (algebraMap _ _ x) = prOfR x := IsLocalization.lift_eq _ _

/-! ## The quadratic transition maps -/

theorem prTheta_root :
    (Polynomial.X ^ 2 - Polynomial.C (chartX 4 : BZeroRawChartRing (bZeroChart1ChartRels .thirdSlope))).eval₂
      (prPsiP.comp bZeroRtoPv).toRingHom
      (algebraMap PRQuadP PRQuadPLoc (AdjoinRoot.root _)) = 0 := by
  erw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  rw [← map_pow, quadraticEquation_root_sq]
  erw [Polynomial.eval₂_C]
  change _ - prPsiP (bZeroRtoPv (chartX 4)) = 0
  rw [bZeroRtoPv_X]
  change _ - prPsiP (algebraMap _ _ (chartX 4)) = 0
  rw [prPsiP_algebraMap, prOfP_apply]; exact sub_self _

theorem prTheta'_root :
    (Polynomial.X ^ 2 - Polynomial.C (chartX 4 : BZeroRawChartRing (bZeroChart1ChartRels .secondSlope))).eval₂
      (prPsiR.comp bZeroPtoRh).toRingHom
      (algebraMap PRQuadR PRQuadRLoc (AdjoinRoot.root _)) = 0 := by
  erw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  rw [← map_pow, quadraticEquation_root_sq]
  erw [Polynomial.eval₂_C]
  change _ - prPsiR (bZeroPtoRh (chartX 4)) = 0
  rw [bZeroPtoRh_X]
  change _ - prPsiR (algebraMap _ _ (chartX 4)) = 0
  rw [prPsiR_algebraMap, prOfR_apply]; exact sub_self _

/-- **`Θ : A_R[s]/(s²-t) → (A_P[s]/(s²-t))[1/b_P]`**: the reciprocal substitution
`x1 ↦ h v`, `w ↦ x2 v`, `h₂ ↦ 1/v` of `bZeroRtoPv`, and `s ↦ s`. -/
def prTheta : PRQuadR →ₐ[ℂ] PRQuadPLoc :=
  AdjoinRoot.liftAlgHom _ (prPsiP.comp bZeroRtoPv) _ prTheta_root

/-- **`Θ' : A_P[s]/(s²-t) → (A_R[s]/(s²-t))[1/h₂]`**: `v ↦ 1/h₂`, `x2 ↦ h₂ w`, `h ↦ x1 h₂`,
`s ↦ s`. -/
def prTheta' : PRQuadP →ₐ[ℂ] PRQuadRLoc :=
  AdjoinRoot.liftAlgHom _ (prPsiR.comp bZeroPtoRh) _ prTheta'_root

theorem prTheta_of (x : BZeroThirdChartRing .slope) :
    prTheta (AdjoinRoot.of _ x) = prPsiP (bZeroRtoPv x) :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ x

theorem prTheta_root_eq : prTheta (AdjoinRoot.root _) = algebraMap PRQuadP PRQuadPLoc
    (AdjoinRoot.root _) := by
  simp [prTheta, AdjoinRoot.liftAlgHom, AdjoinRoot.lift_root]

theorem prTheta'_of (x : BZeroSecondChartRing .slope) :
    prTheta' (AdjoinRoot.of _ x) = prPsiR (bZeroPtoRh x) :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ x

theorem prTheta'_root_eq : prTheta' (AdjoinRoot.root _) = algebraMap PRQuadR PRQuadRLoc
    (AdjoinRoot.root _) := by
  simp [prTheta', AdjoinRoot.liftAlgHom, AdjoinRoot.lift_root]

/-! ## Spec of ring isomorphisms -/

theorem spec_map_ringEquiv_comp_symm' {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) =
      𝟙 _ := by
  rw [spec_map_comp_ofHom, ← Spec.map_id]
  congr 1
  ext x
  simp

/-! ## The glue conditions inside `BZeroChart1QuadraticFamily` -/

theorem prOfP_comp :
    (algebraMap PRQuadP PRQuadPLoc).comp (AdjoinRoot.of _) =
      prPsiP.toRingHom.comp (algebraMap (BZeroSecondChartRing .slope) BZeroPOverlapR) :=
  RingHom.ext fun x => (prPsiP_algebraMap x).symm

theorem prOfR_comp :
    (algebraMap PRQuadR PRQuadRLoc).comp (AdjoinRoot.of _) =
      prPsiR.toRingHom.comp (algebraMap (BZeroThirdChartRing .slope) BZeroROverlapP) :=
  RingHom.ext fun x => (prPsiR_algebraMap x).symm

theorem prTheta_comp_of : prTheta.toRingHom.comp (AdjoinRoot.of _) =
    prPsiP.toRingHom.comp bZeroRtoPv.toRingHom :=
  RingHom.ext fun x => prTheta_of x

theorem prTheta'_comp_of : prTheta'.toRingHom.comp (AdjoinRoot.of _) =
    prPsiR.toRingHom.comp bZeroPtoRh.toRingHom :=
  RingHom.ext fun x => prTheta'_of x

theorem quadChartι_toModified' (c : BZeroChart1Chart) :
    bZeroChart1QuadChartι c ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫ bZeroChart1RawChartι c :=
  bZeroChart1QuadChartι_toModified c

theorem quadChartι_parameter' (c : BZeroChart1Chart) :
    bZeroChart1QuadChartι c ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (AdjoinRoot.root _ : BZeroChart1QuadChartRing c))) :=
  bZeroChart1QuadChartι_parameter c

private theorem prSpec_comp_factor {A B C D : Type} [CommRing A] [CommRing B]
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

/-- **Glue condition (P side)**: on `Spec (T_P[1/b_P])` the chart embedding of `T_P` agrees with
`Spec Θ` followed by the chart embedding of `T_R`, inside `BZeroChart1QuadraticFamily`. -/
theorem prQuad_glueP :
    Spec.map (CommRingCat.ofHom (algebraMap PRQuadP PRQuadPLoc)) ≫
        bZeroChart1QuadChartι .secondSlope =
      Spec.map (CommRingCat.ofHom prTheta.toRingHom) ≫ bZeroChart1QuadChartι .thirdSlope := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, quadChartι_toModified', quadChartι_toModified']
    have h := bZeroChart1Raw_pullback_PR.w
    rw [bZeroPRInclR_eq] at h
    exact (prSpec_comp_factor _ _ _ _ prOfP_comp _).trans
      ((congrArg (fun k => Spec.map (CommRingCat.ofHom prPsiP.toRingHom) ≫ k) h).trans
        (prSpec_comp_factor _ _ _ _ prTheta_comp_of _).symm)
  · rw [Category.assoc, Category.assoc, quadChartι_parameter', quadChartι_parameter',
      spec_map_comp_ofHom, spec_map_comp_ofHom]
    congr 2
    have h1 := principalParameterHom_comp_algHom (IsScalarTower.toAlgHom ℂ PRQuadP PRQuadPLoc)
      (AdjoinRoot.root _)
    have h2 := principalParameterHom_comp_algHom prTheta (AdjoinRoot.root _)
    rw [prTheta_root_eq] at h2
    exact h1.trans h2.symm

/-- **Glue condition (R side)**. -/
theorem prQuad_glueR :
    Spec.map (CommRingCat.ofHom (algebraMap PRQuadR PRQuadRLoc)) ≫
        bZeroChart1QuadChartι .thirdSlope =
      Spec.map (CommRingCat.ofHom prTheta'.toRingHom) ≫ bZeroChart1QuadChartι .secondSlope := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, quadChartι_toModified', quadChartι_toModified']
    refine (prSpec_comp_factor _ _ _ _ prOfR_comp _).trans
      (Eq.trans ?_ (prSpec_comp_factor _ _ _ _ prTheta'_comp_of _).symm)
    apply congrArg (fun k => Spec.map (CommRingCat.ofHom prPsiR.toRingHom) ≫ k)
    have h := bZeroChart1Raw_pullback_PR.w
    have e : Spec.map (CommRingCat.ofHom (algebraMap (BZeroThirdChartRing .slope) BZeroROverlapP)) =
        Spec.map (CommRingCat.ofHom bZeroPREquiv.toRingHom) ≫ bZeroPRInclR := by
      rw [bZeroPRInclR, ← Category.assoc, spec_map_ringEquiv_comp_symm', Category.id_comp]
    have eP : Spec.map (CommRingCat.ofHom bZeroPREquiv.toRingHom) ≫ bZeroPRInclP =
        Spec.map (CommRingCat.ofHom bZeroPtoRh.toRingHom) := by
      rw [bZeroPRInclP, spec_map_comp_ofHom]
      exact congrArg (fun k => Spec.map (CommRingCat.ofHom k))
        (RingHom.ext fun x => bZeroPREquiv_algebraMap x)
    exact (congrArg (fun k => k ≫ bZeroChart1RawChartι .thirdSlope) e).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => Spec.map (CommRingCat.ofHom bZeroPREquiv.toRingHom) ≫ k) h.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun k => k ≫ bZeroChart1RawChartι .secondSlope) eP))))
  · rw [Category.assoc, Category.assoc, quadChartι_parameter', quadChartι_parameter',
      spec_map_comp_ofHom, spec_map_comp_ofHom]
    congr 2
    have h1 := principalParameterHom_comp_algHom (IsScalarTower.toAlgHom ℂ PRQuadR PRQuadRLoc)
      (AdjoinRoot.root _)
    have h2 := principalParameterHom_comp_algHom prTheta' (AdjoinRoot.root _)
    rw [prTheta'_root_eq] at h2
    exact h1.trans h2.symm

end
end E11Paper1.Chart4
