module

public import E11Paper1.SmoothConeEquation

@[expose] public section

namespace E11Paper1

noncomputable section

open AlgebraicGeometry CategoryTheory

/-!
# Refinement maps out of the literal smooth quadratic cone

For each smooth refined cell `c` (four of the ten actual `SmoothRay`s), the
inclusion of dual cones `σ∨ ⊆ σ_c∨` is the literal exponent map
`smoothRefinementExponentHom c`, sending a character `m` to its four ray
pairings `⟨r_{c j}, m⟩`.  Composed with the literal identification
`smoothOriginalFourEquationEquiv`, this gives an `R`-algebra map

  `R[s, x₁, …, x₄]/(s² - x₁x₂x₃x₄) → R[X₀, X₁, X₂, X₃]`

sending `s` to `X₀X₁X₂X₃`.  Both rings are algebras over the same
parameter ring `R[t]` (with `t ↦ s`, resp. `t ↦ X₀X₁X₂X₃`), and the induced
`Spec` morphism lies over `Spec R[t]`.

No gluing of these charts into a global family is attempted here.
-/

variable (R : Type*) [CommRing R]

/-- The literal quotient ring `R[s, x₁, …, x₄]/(s² - x₁x₂x₃x₄)`. -/
abbrev SmoothFourEquationRing :=
  MvPolynomial (Option (Fin 4)) R ⧸ smoothChartEquationIdeal R 4

/-- The class of `s` in the literal quotient. -/
def smoothFourEquationS : SmoothFourEquationRing R :=
  Ideal.Quotient.mk (smoothChartEquationIdeal R 4) (MvPolynomial.X none)

/-- The class of `xᵢ` in the literal quotient. -/
def smoothFourEquationX (i : Fin 4) : SmoothFourEquationRing R :=
  Ideal.Quotient.mk (smoothChartEquationIdeal R 4) (MvPolynomial.X (some i))

/-! ## Monomials of the literal quotient as characters of the cone -/

set_option backward.isDefEq.respectTransparency false in
theorem smoothOriginalFourEquationEquiv_single_of_free
    (m : SmoothOriginalFourDualSemigroup) (u : SmoothQuadraticFreeMonoid 4)
    (hu : smoothFreeInvariantExponentHom u = smoothOriginalFourExponentEquiv m)
    (a : R) :
    smoothOriginalFourEquationEquiv R (AddMonoidAlgebra.single m a) =
      Ideal.Quotient.mk (smoothChartEquationIdeal R 4)
        (MvPolynomial.monomial (smoothFreeMonoidOptionFinsuppEquiv 4 u) a) := by
  have hsymm : (smoothQuadraticBinomialQuotientEquiv R).symm
      (AddMonoidAlgebra.single (smoothOriginalFourExponentEquiv m) a) =
      Ideal.Quotient.mk (smoothQuadraticBinomialIdeal R 4)
        (AddMonoidAlgebra.single u a) := by
    rw [AlgEquiv.symm_apply_eq, smoothQuadraticBinomialQuotientEquiv_mk_single, hu]
  unfold smoothOriginalFourEquationEquiv
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AddMonoidAlgebra.domCongr_single,
    hsymm]
  unfold smoothQuadraticEquationQuotientEquiv
  rw [Ideal.quotientEquivAlg_mk]
  congr 1
  change AddMonoidAlgebra.domCongr R R (smoothFreeMonoidOptionFinsuppEquiv 4)
    (AddMonoidAlgebra.single u a) = _
  rw [AddMonoidAlgebra.domCongr_single]
  rfl

/-- The characters of the original cone corresponding to `x₀, x₁, x₂, x₃`
(their ray-pairing vectors are `2eᵢ`). -/
def smoothOriginalFourXCharacterFun : Fin 4 → Fin 4 → ℤ :=
  ![![2, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem smoothOriginalFourXCharacterFun_mem (i : Fin 4) :
    smoothOriginalFourXCharacterFun i ∈ integralDualConeSemigroup
      (smoothRelativeCellMatrix smoothOriginalFourRayCell) := by
  rw [smoothOriginalFour_mem_iff]
  fin_cases i <;> simp [smoothOriginalFourXCharacterFun]

def smoothOriginalFourXCharacter (i : Fin 4) : SmoothOriginalFourDualSemigroup :=
  ⟨smoothOriginalFourXCharacterFun i, smoothOriginalFourXCharacterFun_mem i⟩

theorem smoothOriginalFourEquationEquiv_xCharacter (i : Fin 4) :
    smoothOriginalFourEquationEquiv R
        (AddMonoidAlgebra.single (smoothOriginalFourXCharacter i) 1) =
      smoothFourEquationX R i := by
  rw [smoothOriginalFourEquationEquiv_single_of_free R _ (Pi.single i 1, 0)]
  · have hfin : smoothFreeMonoidOptionFinsuppEquiv 4
        ((Pi.single i 1 : Fin 4 → ℕ), 0) = Finsupp.single (some i) 1 := by
      apply Finsupp.ext
      intro o
      cases o with
      | none => simp [smoothFreeMonoidOptionFinsuppEquiv]
      | some j =>
          by_cases h : j = i
          · subst h; simp [smoothFreeMonoidOptionFinsuppEquiv]
          · simp [smoothFreeMonoidOptionFinsuppEquiv, h, Pi.single_apply]
    rw [hfin]
    rfl
  · apply Subtype.ext
    funext j
    change 2 * ((Pi.single i 1 : Fin 4 → ℕ) j + 0 / 2) + 0 % 2 =
      (smoothRayPairing (smoothOriginalFourRayCell j)
        (smoothOriginalFourXCharacterFun i)).toNat
    fin_cases i <;> fin_cases j <;>
      simp [smoothRayPairing, smoothOriginalFourRayCell, smoothRelativeRayCoord,
        smoothOriginalFourXCharacterFun, Fin.sum_univ_succ]

/-! ## The algebra maps of the refined cells -/

/-- The cone-algebra map of the refinement cell `c`, induced by the literal
inclusion of dual cones. -/
def smoothRefinementConeAlgHom (c : SmoothCell) :
    AddMonoidAlgebra R SmoothOriginalFourDualSemigroup →ₐ[R]
      MvPolynomial (Fin 4) R :=
  AddMonoidAlgebra.mapDomainAlgHom R R (smoothRefinementExponentHom c)

theorem smoothRefinementConeAlgHom_single (c : SmoothCell)
    (m : SmoothOriginalFourDualSemigroup) (a : R) :
    smoothRefinementConeAlgHom R c (AddMonoidAlgebra.single m a) =
      MvPolynomial.monomial (smoothRefinementExponentHom c m) a := by
  change AddMonoidAlgebra.mapDomain (smoothRefinementExponentHom c)
    (AddMonoidAlgebra.single m a) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

/-- The chart map of the refined cell `c` out of the literal quotient
`R[s, x]/(s² - x₁x₂x₃x₄)`. -/
def smoothRefinementChartHom (c : SmoothCell) :
    SmoothFourEquationRing R →ₐ[R] MvPolynomial (Fin 4) R :=
  (smoothRefinementConeAlgHom R c).comp
    (smoothOriginalFourEquationEquiv R).symm.toAlgHom

/-- Exact monomial formula: the monomial with character `m` goes to the
monomial `∏ⱼ Xⱼ^{⟨r_{c j}, m⟩}`. -/
theorem smoothRefinementChartHom_monomial (c : SmoothCell)
    (m : SmoothOriginalFourDualSemigroup) (a : R) :
    smoothRefinementChartHom R c
        (smoothOriginalFourEquationEquiv R (AddMonoidAlgebra.single m a)) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j =>
          (∑ k : Fin 4, smoothRelativeRayCoord (c j) k * m.val k).toNat) a := by
  unfold smoothRefinementChartHom
  rw [AlgHom.comp_apply]
  change smoothRefinementConeAlgHom R c ((smoothOriginalFourEquationEquiv R).symm
    (smoothOriginalFourEquationEquiv R (AddMonoidAlgebra.single m a))) = _
  rw [AlgEquiv.symm_apply_apply, smoothRefinementConeAlgHom_single]
  rfl

/-- `s` pulls back to the squarefree coordinate product. -/
theorem smoothRefinementChartHom_s (c : SmoothCell) :
    smoothRefinementChartHom R c (smoothFourEquationS R) =
      ∏ i : Fin 4, MvPolynomial.X i := by
  unfold smoothFourEquationS
  rw [← smoothOriginalFourEquationEquiv_height, smoothRefinementChartHom_monomial]
  have hprod : (∏ i : Fin 4, MvPolynomial.X i : MvPolynomial (Fin 4) R) =
      MvPolynomial.monomial (∑ i : Fin 4, Finsupp.single i 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [hprod]
  refine congrArg (fun f => MvPolynomial.monomial f (1 : R)) ?_
  apply Finsupp.ext
  intro j
  change (smoothRayPairing (c j) (fun _ => 1)).toNat = _
  rw [smoothRayPairing_height]
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

/-- Exact exponent formula for the generators `xᵢ`. -/
theorem smoothRefinementChartHom_x (c : SmoothCell) (i : Fin 4) :
    smoothRefinementChartHom R c (smoothFourEquationX R i) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j =>
          (∑ k : Fin 4, smoothRelativeRayCoord (c j) k *
            smoothOriginalFourXCharacterFun i k).toNat) 1 := by
  rw [← smoothOriginalFourEquationEquiv_xCharacter, smoothRefinementChartHom_monomial]
  rfl

/-- Coefficients are preserved. -/
theorem smoothRefinementChartHom_algebraMap (c : SmoothCell) (a : R) :
    smoothRefinementChartHom R c (algebraMap R (SmoothFourEquationRing R) a) =
      MvPolynomial.C a :=
  (smoothRefinementChartHom R c).commutes a

/-! ## The common parameter `R[t]` -/

/-- The parameter `t ↦ s` on the literal quotient. -/
def smoothParameterToEquationRing :
    Polynomial R →ₐ[R] SmoothFourEquationRing R :=
  Polynomial.aeval (smoothFourEquationS R)

/-- The parameter `t ↦ X₀X₁X₂X₃` on a smooth chart. -/
def smoothParameterToChart : Polynomial R →ₐ[R] MvPolynomial (Fin 4) R :=
  Polynomial.aeval (∏ i : Fin 4, MvPolynomial.X i)

theorem smoothRefinementChartHom_comp_parameter (c : SmoothCell) :
    (smoothRefinementChartHom R c).comp (smoothParameterToEquationRing R) =
      smoothParameterToChart R := by
  apply Polynomial.algHom_ext
  simp [smoothParameterToEquationRing, smoothParameterToChart,
    smoothRefinementChartHom_s]

/-- The structure morphism of the literal cone to `Spec R[t]`. -/
def smoothEquationToParameterSpec :
    Spec (CommRingCat.of (SmoothFourEquationRing R)) ⟶
      Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (smoothParameterToEquationRing R).toRingHom)

/-- The structure morphism of a smooth chart to `Spec R[t]`. -/
def smoothChartToParameterSpec :
    Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶
      Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (smoothParameterToChart R).toRingHom)

/-- The `Spec` morphism of the refined cell `c` to the literal cone. -/
def smoothRefinementSpecMap (c : SmoothCell) :
    Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶
      Spec (CommRingCat.of (SmoothFourEquationRing R)) :=
  Spec.map (CommRingCat.ofHom (smoothRefinementChartHom R c).toRingHom)

/-- The refinement morphism lies over the SAME parameter scheme `Spec R[t]`. -/
theorem smoothRefinementSpecMap_over_parameter (c : SmoothCell) :
    smoothRefinementSpecMap R c ≫ smoothEquationToParameterSpec R =
      smoothChartToParameterSpec R := by
  unfold smoothRefinementSpecMap smoothEquationToParameterSpec
    smoothChartToParameterSpec
  rw [← Spec.map_comp]
  congr 1
  ext1
  change ((smoothRefinementChartHom R c).comp
    (smoothParameterToEquationRing R)).toRingHom = _
  rw [smoothRefinementChartHom_comp_parameter]
  rfl

/-! ## Injectivity for unimodular cells -/

theorem smoothRefinementExponentHom_cast_mulVec (c : SmoothCell)
    (m : SmoothOriginalFourDualSemigroup) (j : Fin 4) :
    (smoothRefinementExponentHom c m j : ℤ) =
      Matrix.mulVec (smoothRelativeCellMatrix c).transpose m.val j := by
  rw [smoothRefinementExponentHom_cast]
  rfl

theorem smoothRefinementExponentHom_injective {c : SmoothCell}
    (hc : IsUnit (smoothRelativeCellMatrix c).det) :
    Function.Injective (smoothRefinementExponentHom c) := by
  intro m n hmn
  set A := (smoothRelativeCellMatrix c).transpose
  have hA : IsUnit A.det := by
    rw [Matrix.det_transpose]
    exact hc
  have hvec : Matrix.mulVec A m.val = Matrix.mulVec A n.val := by
    funext j
    rw [← smoothRefinementExponentHom_cast_mulVec,
      ← smoothRefinementExponentHom_cast_mulVec, hmn]
  apply Subtype.ext
  have h := congrArg (Matrix.mulVec A⁻¹) hvec
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA,
    Matrix.one_mulVec, Matrix.one_mulVec] at h

theorem smoothRefinementChartHom_injective {c : SmoothCell}
    (hc : IsUnit (smoothRelativeCellMatrix c).det) :
    Function.Injective (smoothRefinementChartHom R c) := by
  unfold smoothRefinementChartHom
  exact (AddMonoidAlgebra.mapDomain_injective
    (smoothRefinementExponentHom_injective hc)).comp
      (smoothOriginalFourEquationEquiv R).symm.injective

/-! ## Application to the seven certified smooth patterns -/

/-- The package of properties proved for a refined cell. -/
def SmoothRefinementCellProperties (c : SmoothCell) : Prop :=
  smoothRefinementSpecMap R c ≫ smoothEquationToParameterSpec R =
      smoothChartToParameterSpec R ∧
    smoothRefinementChartHom R c (smoothFourEquationS R) =
      ∏ i : Fin 4, MvPolynomial.X i ∧
    Function.Injective (smoothRefinementChartHom R c)

theorem smoothRefinementCellProperties_of_unimodular {c : SmoothCell}
    (hc : IsUnit (smoothRelativeCellMatrix c).det) :
    SmoothRefinementCellProperties R c :=
  ⟨smoothRefinementSpecMap_over_parameter R c, smoothRefinementChartHom_s R c,
    smoothRefinementChartHom_injective R hc⟩

theorem smoothDistinctPatternCell_isUnit_det {c : SmoothCell}
    (hc : c ∈ smoothDistinctPatternCells) :
    IsUnit (smoothRelativeCellMatrix c).det :=
  smoothRelativeCellMatrix_det_isUnit
    (List.forall_iff_forall_mem.mp
      smoothDistinctPatternCells_relative_unimodularity_certificate c hc)

/-- The `Spec` morphisms of a pattern, one for each occurrence (position) of
a cell in the pattern list. -/
def smoothPatternSpecMaps (P : List SmoothCell) (i : Fin P.length) :
    Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶
      Spec (CommRingCat.of (SmoothFourEquationRing R)) :=
  smoothRefinementSpecMap R (P.get i)

theorem smoothPattern_cellProperties {P : List SmoothCell}
    (hP : P ∈ smoothDistinctPatternCellLists) (i : Fin P.length) :
    SmoothRefinementCellProperties R (P.get i) :=
  smoothRefinementCellProperties_of_unimodular R
    (smoothDistinctPatternCell_isUnit_det
      (List.mem_flatten.mpr ⟨P, hP, List.get_mem P i⟩))

theorem smoothPatternA_cellProperties (i : Fin smoothPatternA.length) :
    SmoothRefinementCellProperties R (smoothPatternA.get i) :=
  smoothPattern_cellProperties R (by simp [smoothDistinctPatternCellLists]) i

theorem smoothPatternB_cellProperties (i : Fin smoothPatternB.length) :
    SmoothRefinementCellProperties R (smoothPatternB.get i) :=
  smoothPattern_cellProperties R (by simp [smoothDistinctPatternCellLists]) i

theorem smoothPatternC_cellProperties (i : Fin smoothPatternC.length) :
    SmoothRefinementCellProperties R (smoothPatternC.get i) :=
  smoothPattern_cellProperties R (by simp [smoothDistinctPatternCellLists]) i

theorem smoothPatternD_cellProperties (i : Fin smoothPatternD.length) :
    SmoothRefinementCellProperties R (smoothPatternD.get i) :=
  smoothPattern_cellProperties R (by simp [smoothDistinctPatternCellLists]) i

theorem smoothPatternE_cellProperties (i : Fin smoothPatternE.length) :
    SmoothRefinementCellProperties R (smoothPatternE.get i) :=
  smoothPattern_cellProperties R (by simp [smoothDistinctPatternCellLists]) i

theorem smoothPatternF_cellProperties (i : Fin smoothPatternF.length) :
    SmoothRefinementCellProperties R (smoothPatternF.get i) :=
  smoothPattern_cellProperties R (by simp [smoothDistinctPatternCellLists]) i

theorem smoothPatternG_cellProperties (i : Fin smoothPatternG.length) :
    SmoothRefinementCellProperties R (smoothPatternG.get i) :=
  smoothPattern_cellProperties R (by simp [smoothDistinctPatternCellLists]) i

end

end E11Paper1
