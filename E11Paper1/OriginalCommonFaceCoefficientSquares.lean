module

public import E11Paper1.OriginalCommonFaceCoefficientCharacters

@[expose] public section

/-! Both specialized presentations are Cartesian over the SAME original
common face algebra and the SAME coefficient root cover. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalCommonFaceCoefficientSquares
open OriginalExceptionalFaceLattice OriginalExceptionalCartier OriginalExceptionalCommonRoot
open OriginalCommonFaceCoefficientCharacters

def smoothGenerator (k j : Fin 4) : OriginalPencilConeMonoid (neighbor k) :=
  (originalPencilSmoothExponentEquiv (originalExceptionalNeighbor k)).symm (Finsupp.single j 1)
def basis (j : Fin 4) : Fin 4 → ℤ := fun l => if j = l then 1 else 0

theorem generator_pairing (k j : Fin 4) : originalPencilSmoothPairingEquiv (originalExceptionalNeighbor k)
    (smoothGenerator k j).val = basis j := by
  rw [originalPencilSmoothPairingEquiv_apply]
  funext l
  erw [← originalPencilSmoothExponentEquiv_apply]
  change ((originalPencilSmoothExponentEquiv (originalExceptionalNeighbor k)
    ((originalPencilSmoothExponentEquiv (originalExceptionalNeighbor k)).symm (Finsupp.single j 1))) l : ℤ) = _
  rw [AddEquiv.apply_symm_apply]
  simp [basis, Finsupp.single_apply]

theorem basis_character (j : Fin 4) : sparseCoefficientMatrix.mulVec (basis j) =
    OriginalSmoothFaceNormalization.character j.castSucc := by
  fin_cases j <;> decide +kernel

theorem generator_coefficient (k j : Fin 4) : originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)
    (AddMonoidAlgebra.single (smoothGenerator k j) 1) = MvPolynomial.X j := by
  erw [originalPencilSmoothCoefficientEquiv_single]
  change MvPolynomial.monomial (originalPencilSmoothExponentEquiv (originalExceptionalNeighbor k)
    ((originalPencilSmoothExponentEquiv (originalExceptionalNeighbor k)).symm (Finsupp.single j 1))) 1 = _
  rw [AddEquiv.apply_symm_apply]
  rfl

def polynomialToCommon (k : Fin 4) : MvPolynomial (Fin 4) ℂ →+* CommonRing k :=
  (originalPencilCommonFaceRight 0 (neighbor k)).comp
    (originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)).symm.toRingHom

theorem polynomial_generator (k f j : Fin 4) : smoothHom k f (polynomialToCommon k (MvPolynomial.X j)) =
    AddMonoidAlgebra.single (OriginalSmoothFaceNormalization.faceCharacter f j.castSucc) 1 := by
  change smoothHom k f (originalPencilCommonFaceRight 0 (neighbor k)
    ((originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)).symm (MvPolynomial.X j))) = _
  rw [← generator_coefficient, AlgEquiv.symm_apply_apply, originalPencilCommonFaceRight]
  erw [originalPencilRayFaceRestriction_single, smoothHom_single]
  congr 1
  apply Subtype.ext
  rw [smoothCharacter_value]
  change sparseCoefficientMatrix.mulVec (originalPencilSmoothPairingEquiv (originalExceptionalNeighbor k)
    (smoothGenerator k j).val) = _
  rw [generator_pairing, basis_character]
  rfl

theorem right_square (k f : Fin 4) : (smoothHom k f).comp (polynomialToCommon k) =
    OriginalSmoothNormalizedCoefficientPullback.rawCoefficient f := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change smoothHom k f (originalPencilCommonFaceRight 0 (neighbor k)
      ((originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)).symm (algebraMap ℂ _ c))) = _
    rw [AlgEquiv.commutes, originalPencilCommonFaceRight]
    change smoothHom k f (originalPencilRayFaceRestriction (neighbor k)
      (originalPencilCommonRays 0 (neighbor k)) Finset.inter_subset_right
        (algebraMap ℂ (OriginalPencilConeAlgebra (neighbor k)) c)) = _
    erw [originalPencilRayFaceRestriction_coeff]
    change smoothHom k f (AddMonoidAlgebra.single 0 c) = _
    rw [smoothHom_single]
    change AddMonoidAlgebra.single (smoothCharacter k f 0) c =
      MonoidPolynomialCoefficientBaseChange.sourceBase (OriginalSmoothNormalizedCoefficientPullback.generators f) (MvPolynomial.C c)
    simp only [map_zero, MonoidPolynomialCoefficientBaseChange.sourceBase,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
    rfl
  · intro j
    rw [RingHom.comp_apply, polynomial_generator]
    change _ = MonoidPolynomialCoefficientBaseChange.sourceBase
      (OriginalSmoothNormalizedCoefficientPullback.generators f) (MvPolynomial.X j)
    simp only [MonoidPolynomialCoefficientBaseChange.sourceBase, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.aeval_X]

def scalar (k : Fin 4) : CommonRing k →+* OriginalSmoothFaceNormalization.D k :=
  (algebraMap (Coefficients k) (OriginalSmoothFaceNormalization.D k)).comp
    (algebraMap (Face k) (Coefficients k))

theorem left_base_square (k : Fin 4) : Spec.map (CommRingCat.ofHom (scalar k)) ≫
    Spec.map (CommRingCat.ofHom (originalPencilCommonFaceLeft 0 (neighbor k))) =
      OriginalExceptionalCoefficientPullback.commonCoefficient k := by
  simp only [OriginalExceptionalCoefficientPullback.commonCoefficient,
    OriginalExceptionalCoefficientPullback.oldCoefficient, OriginalExceptionalCommonRootOpen.coverMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro a
  change algebraMap (Coefficients k) (OriginalSmoothFaceNormalization.D k)
    (algebraMap (Face k) (Coefficients k) (originalPencilCommonFaceLeft 0 (neighbor k) a)) =
      OriginalExceptionalCommonRootOpen.coverHom k (algebraMap OriginalExceptionalActualCommonBase.C0
        OriginalExceptionalActualCommonBase.U0 (algebraMap _ OriginalExceptionalActualCommonBase.C0 a))
  rw [OriginalExceptionalCommonRootOpen.coverHom, QuadraticUnitCoefficientChange.coefficient,
    leftHom_coefficient]

theorem right_base_square (k : Fin 4) : (scalar k).comp (polynomialToCommon k) =
    (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom := by
  apply RingHom.ext
  intro p
  change algebraMap (Coefficients k) (OriginalSmoothFaceNormalization.D k)
    (algebraMap (Face k) (Coefficients k) (originalPencilCommonFaceRight 0 (neighbor k)
      ((originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)).symm p))) =
    algebraMap (Coefficients k) (OriginalSmoothFaceNormalization.D k)
      (rightHom k (algebraMap (OriginalPencilConeAlgebra (neighbor k)) (OriginalPencilOpenCoefficients (neighbor k))
        ((originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)).symm p)))
  let a : OriginalPencilConeAlgebra (neighbor k) :=
    (originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)).symm p
  exact congrArg (algebraMap (Coefficients k) (OriginalSmoothFaceNormalization.D k))
    (rightHom_coefficient k a).symm

instance left_open (k : Fin 4) : IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (originalPencilCommonFaceLeft 0 (neighbor k)))) :=
  originalPencilCommonFaceLeft_isOpenImmersion _ _

instance right_open (k : Fin 4) : IsOpenImmersion (Spec.map (CommRingCat.ofHom (polynomialToCommon k))) := by
  unfold polynomialToCommon
  erw [CommRingCat.ofHom_comp, Spec.map_comp]
  let e := Scheme.Spec.mapIso
    (originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)).symm.toRingEquiv.toCommRingCatIso.op
  letI : IsIso e.hom := e.isIso_hom
  change IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (originalPencilCommonFaceRight 0 (neighbor k))) ≫ e.hom)
  exact @IsOpenImmersion.comp _ _ _ _ e.hom
    (originalPencilCommonFaceRight_isOpenImmersion 0 (neighbor k)) inferInstance

/-- Cancel only an actual monomorphism of bases, retaining the given cone. -/
theorem pullback_factors {P X Y Z W : Scheme} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (i : W ⟶ Z) [Mono i] (u : X ⟶ W) (v : Y ⟶ W)
    (hu : u ≫ i = f) (hv : v ≫ i = g) : IsPullback a b u v :=
  IsPullback.of_isLimit (PullbackCone.isLimitOfFactors f g i u v hu hv h.cone h.isLimit)

theorem exceptional_isPullback (k f : Fin 4) :
    IsPullback (OriginalExceptionalCoefficientPullback.rawProjection k f)
      (OriginalExceptionalActualCommonBase.commonCoverProjection k f)
      (Spec.map (CommRingCat.ofHom (exceptionalHom k f))) (Spec.map (CommRingCat.ofHom (scalar k))) := by
  apply pullback_factors (OriginalExceptionalCoefficientPullback.common_isPullback k f)
    (Spec.map (CommRingCat.ofHom (originalPencilCommonFaceLeft 0 (neighbor k))))
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, original_left_square]
  · exact left_base_square k

theorem smooth_isPullback (k f : Fin 4) :
    IsPullback (Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f)))
      (Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.coefficient k f)))
      (Spec.map (CommRingCat.ofHom (smoothHom k f))) (Spec.map (CommRingCat.ofHom (scalar k))) := by
  apply pullback_factors (OriginalSmoothNormalizedCoefficientPullback.actual_isPullback k f)
    (Spec.map (CommRingCat.ofHom (polynomialToCommon k)))
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, right_square]
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, right_base_square]

end OriginalCommonFaceCoefficientSquares
end
end E11Paper1
