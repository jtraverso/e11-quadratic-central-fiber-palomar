module

public import E11Paper1.OriginalPencilConeCharts

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial
open CategoryTheory AlgebraicGeometry

/-! The ORIGINAL E11 dual-cone chart, not an abstract replacement for it.
The equivalence below preserves both anticanonical coefficients and t.
It does not assert inclusion in a still-unconstructed global scheme. -/

def originalE11RayPairings (m : GlobalLatticePoint) : Fin 4 → ℤ :=
  ![m 0, m 0 + m 1, m 0 + m 2, m 0 + m 1 + m 2 + 2 * m 3]

theorem originalE11RayPairings_eq (m : GlobalLatticePoint) :
    originalE11RayPairings m =
      Matrix.mulVec (globalConeMatrix (originalPencilCone 0)).transpose m := by
  ext j
  fin_cases j
  all_goals simp [originalE11RayPairings, originalPencilCone_zero, globalConeMatrix,
    sigmaE, globalRayCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  all_goals ring

theorem originalE11RayPairings_nonnegative (m : OriginalPencilConeMonoid 0)
    (j : Fin 4) : 0 ≤ originalE11RayPairings m.val j := by
  rw [originalE11RayPairings_eq]
  exact m.property j

def originalE11EvenCoordinates (m : OriginalPencilConeMonoid 0) :
    e11EvenExponentSubmonoid :=
  ⟨fun j => (originalE11RayPairings m.val j).toNat, by
    have h0 := originalE11RayPairings_nonnegative m 0
    have h1 := originalE11RayPairings_nonnegative m 1
    have h2 := originalE11RayPairings_nonnegative m 2
    have h3 := originalE11RayPairings_nonnegative m 3
    change e11ExponentSum (fun j => (originalE11RayPairings m.val j).toNat) % 2 = 0
    simp [e11ExponentSum, originalE11RayPairings] at *
    omega⟩

def originalE11CharacterOfEven (a : e11EvenExponentSubmonoid) :
    GlobalLatticePoint :=
  ![(a.val 0 : ℤ), (a.val 1 : ℤ) - a.val 0,
    (a.val 2 : ℤ) - a.val 0,
    ((a.val 3 : ℤ) + a.val 0 - a.val 1 - a.val 2) / 2]

theorem originalE11CharacterOfEven_pairings (a : e11EvenExponentSubmonoid) :
    originalE11RayPairings (originalE11CharacterOfEven a) =
      fun j => (a.val j : ℤ) := by
  have h := a.property
  change e11ExponentSum a.val % 2 = 0 at h
  simp only [e11ExponentSum] at h
  ext j
  fin_cases j
  all_goals simp [originalE11RayPairings, originalE11CharacterOfEven]
  all_goals omega

def originalE11CharacterOfEvenInCone (a : e11EvenExponentSubmonoid) :
    OriginalPencilConeMonoid 0 :=
  ⟨originalE11CharacterOfEven a, by
    intro j
    rw [← originalE11RayPairings_eq, originalE11CharacterOfEven_pairings]
    exact Int.natCast_nonneg (a.val j)⟩

def originalE11ConeEvenEquiv :
    OriginalPencilConeMonoid 0 ≃+ e11EvenExponentSubmonoid where
  toFun := originalE11EvenCoordinates
  invFun := originalE11CharacterOfEvenInCone
  left_inv m := by
    apply Subtype.ext
    have h0 := originalE11RayPairings_nonnegative m 0
    have h1 := originalE11RayPairings_nonnegative m 1
    have h2 := originalE11RayPairings_nonnegative m 2
    have h3 := originalE11RayPairings_nonnegative m 3
    ext j
    fin_cases j <;>
      simp [originalE11CharacterOfEvenInCone, originalE11CharacterOfEven,
        originalE11EvenCoordinates, originalE11RayPairings] at * <;> omega
  right_inv a := by
    apply Subtype.ext
    ext j
    change (originalE11RayPairings (originalE11CharacterOfEven a) j).toNat = _
    rw [originalE11CharacterOfEven_pairings]
    simp
  map_add' m n := by
    apply Subtype.ext
    ext j
    have hm := originalE11RayPairings_nonnegative m j
    have hn := originalE11RayPairings_nonnegative n j
    change (originalE11RayPairings (m.val + n.val) j).toNat =
      (originalE11RayPairings m.val j).toNat + (originalE11RayPairings n.val j).toNat
    have hadd : originalE11RayPairings (m.val + n.val) j =
        originalE11RayPairings m.val j + originalE11RayPairings n.val j := by
      rw [originalE11RayPairings_eq, Matrix.mulVec_add]
      rw [← originalE11RayPairings_eq, ← originalE11RayPairings_eq]
      rfl
    rw [hadd]
    omega

def originalE11ConeAlgebraEquiv :
    OriginalPencilConeAlgebra 0 ≃ₐ[ℂ] E11EvenBaseAlgebra ℂ :=
  AddMonoidAlgebra.domCongr ℂ ℂ originalE11ConeEvenEquiv

theorem originalE11ConeEvenEquiv_central :
    originalE11ConeEvenEquiv (originalPencilCentralExponent 0) = e11EvenAllOne := by
  apply Subtype.ext
  ext j
  fin_cases j <;> decide

theorem originalE11ConeEvenEquiv_sparse (v : DeltaVertex) :
    originalE11ConeEvenEquiv (originalPencilSparseExponent 0 v) =
      e11RawSparseLocalExponent v := by
  apply Subtype.ext
  ext j
  fin_cases v <;> fin_cases j <;> decide

theorem originalE11ConeAlgebraEquiv_central :
    originalE11ConeAlgebraEquiv (originalPencilCentralSection 0) =
      e11BaseQuarticMonomial ℂ := by
  change AddMonoidAlgebra.mapDomain originalE11ConeEvenEquiv
    (AddMonoidAlgebra.single (originalPencilCentralExponent 0) (1 : ℂ)) =
      AddMonoidAlgebra.single e11EvenAllOne 1
  rw [AddMonoidAlgebra.mapDomain_single, originalE11ConeEvenEquiv_central]

theorem originalE11ConeAlgebraEquiv_sparse :
    originalE11ConeAlgebraEquiv (originalPencilSparseSection 0) =
      e11RawSparseLocalCoefficient := by
  rw [originalPencilSparseSection, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  change AddMonoidAlgebra.mapDomain originalE11ConeEvenEquiv
    (AddMonoidAlgebra.single (originalPencilSparseExponent 0 v) (1 : ℂ)) =
      AddMonoidAlgebra.single (e11RawSparseLocalExponent v) 1
  rw [AddMonoidAlgebra.mapDomain_single, originalE11ConeEvenEquiv_sparse]

def originalE11PencilPolynomialEquiv :
    Polynomial (OriginalPencilConeAlgebra 0) ≃ₐ[ℂ]
      Polynomial (E11EvenBaseAlgebra ℂ) :=
  Polynomial.mapAlgEquiv originalE11ConeAlgebraEquiv

theorem originalE11PencilPolynomialEquiv_equation :
    originalE11PencilPolynomialEquiv
      (rawAffinePencilPolynomial (originalPencilCentralSection 0)
        (originalPencilSparseSection 0)) =
      rawAffinePencilPolynomial (e11BaseQuarticMonomial ℂ)
        e11RawSparseLocalCoefficient := by
  simp [originalE11PencilPolynomialEquiv, rawAffinePencilPolynomial,
    originalE11ConeAlgebraEquiv_central, originalE11ConeAlgebraEquiv_sparse]

def originalE11PencilAlgebraEquiv :
    OriginalPencilChartAlgebra 0 ≃ₐ[ℂ]
      RawAffinePencilAlgebra (e11BaseQuarticMonomial ℂ) e11RawSparseLocalCoefficient :=
  Ideal.quotientEquivAlg _ _ originalE11PencilPolynomialEquiv (by
    rw [Ideal.map_span]
    apply congrArg Ideal.span
    exact (congrArg Set.singleton originalE11PencilPolynomialEquiv_equation.symm).trans
      Set.image_singleton.symm)

theorem originalE11PencilAlgebraEquiv_mk
    (f : Polynomial (OriginalPencilConeAlgebra 0)) :
    originalE11PencilAlgebraEquiv (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map originalE11ConeAlgebraEquiv.toRingHom) := by
  rfl

theorem originalE11PencilAlgebraEquiv_parameter :
    originalE11PencilAlgebraEquiv (originalPencilChartParameter 0) =
      Ideal.Quotient.mk _ X := by
  rw [originalPencilChartParameter, originalE11PencilAlgebraEquiv_mk, Polynomial.map_X]

theorem originalE11PencilAlgebraEquiv_coefficient (c : OriginalPencilConeAlgebra 0) :
    originalE11PencilAlgebraEquiv (Ideal.Quotient.mk _ (C c)) =
      Ideal.Quotient.mk _ (C (originalE11ConeAlgebraEquiv c)) := by
  rw [originalE11PencilAlgebraEquiv_mk, Polynomial.map_C]
  rfl

def originalE11PencilSpecIso :
    Spec (CommRingCat.of E11RawAffinePencilAlgebra) ≅
      Spec (CommRingCat.of (OriginalPencilChartAlgebra 0)) :=
  Scheme.Spec.mapIso originalE11PencilAlgebraEquiv.toCommRingCatIso.op

def originalE11PencilGraphOpen :
    Spec (CommRingCat.of E11RawSparsePencilChart) ⟶
      Spec (CommRingCat.of (OriginalPencilChartAlgebra 0)) :=
  e11RawAffinePencilGraphOpen ≫ originalE11PencilSpecIso.hom

instance originalE11PencilGraphOpen_isOpenImmersion :
    IsOpenImmersion originalE11PencilGraphOpen := by
  unfold originalE11PencilGraphOpen
  infer_instance

end
end E11Paper1
