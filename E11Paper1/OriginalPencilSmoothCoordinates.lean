module

public import E11Paper1.OriginalPencilFacePencilOpen
public import E11Paper1.E11ToricLocalFamily

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/- Literal polynomial coordinates for the TEN smooth ORIGINAL cones.
These are charts of q+tB=0, not substitute quadratic charts or refinements. -/
theorem originalPencilSmooth_det_isUnit (i : Fin 10) :
    IsUnit (globalConeMatrix (originalPencilCone i.succ)).det := by
  exact (by decide : ∀ i : Fin 10,
    IsUnit (globalConeMatrix (originalPencilCone i.succ)).det) i

def originalPencilSmoothPairingEquiv (i : Fin 10) :
    GlobalLatticePoint ≃+ GlobalLatticePoint :=
  unimodularLatticeAddEquiv (globalConeMatrix (originalPencilCone i.succ)).transpose
    (Matrix.isUnit_det_transpose _ (originalPencilSmooth_det_isUnit i))

theorem originalPencilSmoothPairingEquiv_apply (i : Fin 10) (m : GlobalLatticePoint) :
    originalPencilSmoothPairingEquiv i m =
      Matrix.mulVec (globalConeMatrix (originalPencilCone i.succ)).transpose m :=
  unimodularLatticeAddEquiv_apply _ _ _

def originalPencilSmoothOrthantEquiv (i : Fin 10) :
    OriginalPencilConeMonoid i.succ ≃+ nonnegativeIntegralOrthant 4 where
  toFun m := ⟨originalPencilSmoothPairingEquiv i m.val, by
    rw [originalPencilSmoothPairingEquiv_apply]
    exact m.property⟩
  invFun n := ⟨(originalPencilSmoothPairingEquiv i).symm n.val, by
    intro k
    rw [← originalPencilSmoothPairingEquiv_apply, AddEquiv.apply_symm_apply]
    exact n.property k⟩
  left_inv m := Subtype.ext ((originalPencilSmoothPairingEquiv i).symm_apply_apply m.val)
  right_inv n := Subtype.ext ((originalPencilSmoothPairingEquiv i).apply_symm_apply n.val)
  map_add' m n := Subtype.ext (map_add (originalPencilSmoothPairingEquiv i) m.val n.val)

def originalPencilSmoothExponentEquiv (i : Fin 10) :
    OriginalPencilConeMonoid i.succ ≃+ (Fin 4 →₀ ℕ) :=
  (originalPencilSmoothOrthantEquiv i).trans (nonnegativeOrthantFinsuppEquiv 4)

theorem originalPencilSmoothExponentEquiv_apply (i : Fin 10)
    (m : OriginalPencilConeMonoid i.succ) (k : Fin 4) :
    (originalPencilSmoothExponentEquiv i m k : ℤ) =
      Matrix.mulVec (globalConeMatrix (originalPencilCone i.succ)).transpose m.val k := by
  change ((originalPencilSmoothPairingEquiv i m.val k).toNat : ℤ) = _
  rw [originalPencilSmoothPairingEquiv_apply]
  exact Int.toNat_of_nonneg (m.property k)

def originalPencilSmoothCoefficientEquiv (i : Fin 10) :
    OriginalPencilConeAlgebra i.succ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  AddMonoidAlgebra.domCongr ℂ ℂ (originalPencilSmoothExponentEquiv i)

theorem originalPencilSmoothCoefficientEquiv_single (i : Fin 10)
    (m : OriginalPencilConeMonoid i.succ) (c : ℂ) :
    originalPencilSmoothCoefficientEquiv i (AddMonoidAlgebra.single m c) =
      MvPolynomial.monomial (originalPencilSmoothExponentEquiv i m) c :=
  AddMonoidAlgebra.domCongr_single _ _ _

theorem originalPencilSmoothExponentEquiv_central (i : Fin 10) :
    originalPencilSmoothExponentEquiv i (originalPencilCentralExponent i.succ) =
      ∑ k : Fin 4, Finsupp.single k 1 := by
  apply Finsupp.ext
  intro k
  apply Int.ofNat_inj.mp
  rw [originalPencilSmoothExponentEquiv_apply]
  simp only [originalPencilCentralExponent, originalPencilCartierShift_pairing]
  simp

theorem originalPencilSmoothCoefficientEquiv_central (i : Fin 10) :
    originalPencilSmoothCoefficientEquiv i (originalPencilCentralSection i.succ) =
      ∏ k : Fin 4, MvPolynomial.X k := by
  rw [originalPencilCentralSection, originalPencilSmoothCoefficientEquiv_single,
    originalPencilSmoothExponentEquiv_central, MvPolynomial.monomial_sum_one]
  rfl

def originalPencilSmoothSparsePolynomial (i : Fin 10) : MvPolynomial (Fin 4) ℂ :=
  ∑ v : DeltaVertex,
    MvPolynomial.monomial (originalPencilSmoothExponentEquiv i
      (originalPencilSparseExponent i.succ v)) 1

theorem originalPencilSmoothCoefficientEquiv_sparse (i : Fin 10) :
    originalPencilSmoothCoefficientEquiv i (originalPencilSparseSection i.succ) =
      originalPencilSmoothSparsePolynomial i := by
  simp only [originalPencilSparseSection, map_sum,
    originalPencilSmoothCoefficientEquiv_single, originalPencilSmoothSparsePolynomial]

def originalPencilSmoothPolynomialEquiv (i : Fin 10) :
    Polynomial (OriginalPencilConeAlgebra i.succ) ≃ₐ[ℂ]
      Polynomial (MvPolynomial (Fin 4) ℂ) :=
  Polynomial.mapAlgEquiv (originalPencilSmoothCoefficientEquiv i)

theorem originalPencilSmoothPolynomialEquiv_equation (i : Fin 10) :
    originalPencilSmoothPolynomialEquiv i
      (rawAffinePencilPolynomial (originalPencilCentralSection i.succ)
        (originalPencilSparseSection i.succ)) =
      rawAffinePencilPolynomial (∏ k : Fin 4, MvPolynomial.X k)
        (originalPencilSmoothSparsePolynomial i) := by
  simp [originalPencilSmoothPolynomialEquiv, rawAffinePencilPolynomial,
    originalPencilSmoothCoefficientEquiv_central, originalPencilSmoothCoefficientEquiv_sparse]

abbrev OriginalPencilSmoothChartAlgebra (i : Fin 10) :=
  RawAffinePencilAlgebra (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ))
    (originalPencilSmoothSparsePolynomial i)

def originalPencilSmoothChartEquiv (i : Fin 10) :
    OriginalPencilChartAlgebra i.succ ≃ₐ[ℂ] OriginalPencilSmoothChartAlgebra i :=
  Ideal.quotientEquivAlg _ _ (originalPencilSmoothPolynomialEquiv i) (by
    rw [Ideal.map_span]
    apply congrArg Ideal.span
    exact (congrArg Set.singleton (originalPencilSmoothPolynomialEquiv_equation i).symm).trans
      Set.image_singleton.symm)

theorem originalPencilSmoothChartEquiv_mk (i : Fin 10)
    (f : Polynomial (OriginalPencilConeAlgebra i.succ)) :
    originalPencilSmoothChartEquiv i (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map (originalPencilSmoothCoefficientEquiv i).toRingHom) := rfl

theorem originalPencilSmoothChartEquiv_parameter (i : Fin 10) :
    originalPencilSmoothChartEquiv i (originalPencilChartParameter i.succ) =
      Ideal.Quotient.mk _ X := by
  rw [originalPencilChartParameter, originalPencilSmoothChartEquiv_mk, Polynomial.map_X]

theorem originalPencilSmoothChartEquiv_coefficient (i : Fin 10)
    (c : OriginalPencilConeAlgebra i.succ) :
    originalPencilSmoothChartEquiv i (Ideal.Quotient.mk _ (C c)) =
      Ideal.Quotient.mk _ (C (originalPencilSmoothCoefficientEquiv i c)) := by
  rw [originalPencilSmoothChartEquiv_mk, Polynomial.map_C]
  rfl

def originalPencilSmoothSpecIso (i : Fin 10) :
    Spec (CommRingCat.of (OriginalPencilSmoothChartAlgebra i)) ≅
      Spec (CommRingCat.of (OriginalPencilChartAlgebra i.succ)) :=
  Scheme.Spec.mapIso (originalPencilSmoothChartEquiv i).toCommRingCatIso.op

def originalPencilSmoothToParameterHom (i : Fin 10) :
    Polynomial ℂ →+* OriginalPencilSmoothChartAlgebra i :=
  (Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (MvPolynomial.C :
    ℂ →+* MvPolynomial (Fin 4) ℂ))

theorem originalPencilSmoothChartEquiv_over_complex_parameter (i : Fin 10) :
    (originalPencilSmoothChartEquiv i).toRingHom.comp
      (originalPencilChartToParameterHom i.succ) = originalPencilSmoothToParameterHom i := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, originalPencilChartToParameterHom,
      originalPencilSmoothToParameterHom, Polynomial.coe_mapRingHom, Polynomial.map_C]
    change originalPencilSmoothChartEquiv i
      (Ideal.Quotient.mk _ (C (algebraMap ℂ (OriginalPencilConeAlgebra i.succ) c))) =
      Ideal.Quotient.mk _ (C (MvPolynomial.C c))
    rw [originalPencilSmoothChartEquiv_coefficient, AlgEquiv.commutes]
    rfl
  · simp only [RingHom.comp_apply, originalPencilChartToParameterHom,
      originalPencilSmoothToParameterHom, Polynomial.coe_mapRingHom, Polynomial.map_X]
    exact originalPencilSmoothChartEquiv_parameter i

theorem originalPencilSmoothSpecIso_over_complex_parameter (i : Fin 10) :
    (originalPencilSmoothSpecIso i).hom ≫ originalPencilChartToParameterSpec i.succ =
      Spec.map (CommRingCat.ofHom (originalPencilSmoothToParameterHom i)) := by
  change Spec.map (CommRingCat.ofHom (originalPencilSmoothChartEquiv i).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (originalPencilChartToParameterHom i.succ)) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact originalPencilSmoothChartEquiv_over_complex_parameter i

theorem originalPencilSmoothSparseExponent_zero_iff (i : Fin 10) (v : DeltaVertex) :
    originalPencilSparseExponent i.succ v = 0 ↔
      v = originalPencilCartierVertex i.succ := by
  exact (by decide : ∀ (i : Fin 10) (v : DeltaVertex),
    originalPencilSparseExponent i.succ v = 0 ↔
      v = originalPencilCartierVertex i.succ) i v

theorem originalPencilSmoothSparsePolynomial_origin (i : Fin 10) :
    MvPolynomial.constantCoeff (originalPencilSmoothSparsePolynomial i) = 1 := by
  have hz (v : DeltaVertex) :
      originalPencilSmoothExponentEquiv i (originalPencilSparseExponent i.succ v) = 0 ↔
        v = originalPencilCartierVertex i.succ := by
    rw [← map_zero (originalPencilSmoothExponentEquiv i),
      (originalPencilSmoothExponentEquiv i).injective.eq_iff]
    exact originalPencilSmoothSparseExponent_zero_iff i v
  simp [originalPencilSmoothSparsePolynomial, map_sum,
    MvPolynomial.constantCoeff_monomial, hz]

abbrev OriginalPencilSmoothZeroFiber (i : Fin 10) :=
  CategoryTheory.Limits.pullback
    (Spec.map (CommRingCat.ofHom (originalPencilSmoothToParameterHom i)))
    (polynomialZeroLocusι ℂ)

def originalPencilSmoothZeroFiberComparison (i : Fin 10) :
    OriginalPencilSmoothZeroFiber i ⟶ CategoryTheory.Limits.pullback
      (originalPencilChartToParameterSpec i.succ) (polynomialZeroLocusι ℂ) :=
  CategoryTheory.Limits.pullback.map _ _ _ _ (originalPencilSmoothSpecIso i).hom
    (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, originalPencilSmoothSpecIso_over_complex_parameter])
    (by rw [Category.comp_id, Category.id_comp])

instance originalPencilSmoothZeroFiberComparison_isIso (i : Fin 10) :
    IsIso (originalPencilSmoothZeroFiberComparison i) := by
  unfold originalPencilSmoothZeroFiberComparison
  infer_instance

def originalPencilSmoothZeroFiberIso (i : Fin 10) :
    OriginalPencilSmoothZeroFiber i ≅ CategoryTheory.Limits.pullback
      (originalPencilChartToParameterSpec i.succ) (polynomialZeroLocusι ℂ) :=
  asIso (originalPencilSmoothZeroFiberComparison i)

theorem originalPencilSmoothZeroFiberComparison_fst (i : Fin 10) :
    originalPencilSmoothZeroFiberComparison i ≫
      CategoryTheory.Limits.pullback.fst (originalPencilChartToParameterSpec i.succ)
        (polynomialZeroLocusι ℂ) =
      CategoryTheory.Limits.pullback.fst
        (Spec.map (CommRingCat.ofHom (originalPencilSmoothToParameterHom i)))
        (polynomialZeroLocusι ℂ) ≫ (originalPencilSmoothSpecIso i).hom :=
  CategoryTheory.Limits.pullback.lift_fst _ _ _

theorem originalPencilSmoothZeroFiberComparison_snd (i : Fin 10) :
    originalPencilSmoothZeroFiberComparison i ≫
      CategoryTheory.Limits.pullback.snd (originalPencilChartToParameterSpec i.succ)
        (polynomialZeroLocusι ℂ) =
      CategoryTheory.Limits.pullback.snd
        (Spec.map (CommRingCat.ofHom (originalPencilSmoothToParameterHom i)))
        (polynomialZeroLocusι ℂ) := by
  rw [originalPencilSmoothZeroFiberComparison,
    CategoryTheory.Limits.pullback.lift_snd, Category.comp_id]

end
end E11Paper1
