module

public import E11Paper1.OriginalExceptionalActualCommonBase
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section

/-! Cofinal face choices in the full sixteen-chart exceptional fan and
actual chart denominator control. The finite claims are kernel checked. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalFaceCoverData
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace OriginalExceptionalFaceCoefficients

def localCell (i : Fin 16) : Cell := localCells.get ⟨i.val, by rw [localCells_length]; exact i.isLt⟩
def selector : Fin 4 → Fin 16 → Fin 4 :=
  ![![0,0,0,0,0,0,1,1,1,2,2,2,0,0,1,3],
    ![0,0,0,0,0,0,1,1,1,2,2,2,0,0,3,1],
    ![0,0,0,1,1,1,0,0,0,2,2,2,0,3,0,1],
    ![0,0,0,1,1,1,2,2,2,0,0,0,3,0,0,1]]

def order (k : Fin 4) (i : Fin 16) (l : Fin 4) : ℤ :=
  spPair (exceptionalCoefficientMatrix.mulVec (originalPencilDualGenerator 0 k).val)
    (e11RelativeRayCoord (localCell i l))
def exponent (k : Fin 4) (i : Fin 16) : Fin 4 →₀ ℕ :=
  e11ExceptionalCharacterExponentHom i (actualCharacter (originalPencilDualGenerator 0 k))

theorem exponent_order (k : Fin 4) (i : Fin 16) (l : Fin 4) : exponent k i l = (order k i l).toNat := by
  change ((e11AffineChartPairingEquiv (e11ExceptionalChartIndex i))
    (e11LocalToGlobalCharacter (actualCharacter (originalPencilDualGenerator 0 k)).val) l).toNat = _
  congr 1
  rw [e11AffineChartPairingEquiv_apply, e11AffineChartMatrix_eq_globalCellMatrix]
  change refinedRayCharacterPairing (e11LocalToGlobalCharacter (actualCharacter (originalPencilDualGenerator 0 k)).val)
    (e11AffineChartGlobalCell (e11ExceptionalChartIndex i) l) = _
  rw [e11ExceptionalChart_localCell, e11LocalToGlobalCharacter_pairing, actualCharacter_value]
  change (∑ j : Fin 4, e11RelativeRayCoord (localCell i l) j *
    exceptionalCoefficientMatrix.mulVec (originalPencilDualGenerator 0 k).val j) = _
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem local_positive (k : Fin 4) (i : Fin 16) (l : Fin 4)
    (h : localCell i l ∉ Finset.univ.image (localCell (exceptionalIndex k (selector k i)))) : 0 < order k i l := by
  have hc : ∀ k : Fin 4, ∀ i : Fin 16, ∀ l : Fin 4,
      localCell i l ∉ Finset.univ.image (localCell (exceptionalIndex k (selector k i))) → 0 < order k i l := by
    decide +kernel
  exact hc k i l h

theorem overlap_positive (k : Fin 4) (i : Fin 16) (l : Fin 4)
    (hl : l ∉ e11AffineChartOverlapFace (e11ExceptionalChartIndex i)
      (e11ExceptionalChartIndex (exceptionalIndex k (selector k i)))) : 0 < exponent k i l := by
  have hn : localCell i l ∉ Finset.univ.image (localCell (exceptionalIndex k (selector k i))) := by
    intro h
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp h
    apply hl
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change e11AffineChartGlobalCell (e11ExceptionalChartIndex i) l ∈
      Finset.univ.image (e11AffineChartGlobalCell (e11ExceptionalChartIndex (exceptionalIndex k (selector k i))))
    refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
    rw [e11ExceptionalChart_localCell, e11ExceptionalChart_localCell]
    exact congrArg e11RayMap ht
  rw [exponent_order]
  have hp := local_positive k i l hn
  omega

theorem boundary_positive (k f l : Fin 4) (hl : l ∉ boundaryFace) :
    0 < exponent k (exceptionalIndex k f) l := by
  rw [exponent_order]
  fin_cases k <;> fin_cases f <;> fin_cases l <;> revert hl <;> decide +kernel

abbrev Ring (i : Fin 16) := UnimodularAffineToricCoordinateRing ℂ
  (e11AffineChartMatrix (e11ExceptionalChartIndex i)) (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex i))
def polynomialIso (i : Fin 16) := unimodularAffineToricCoordinateRingEquiv ℂ
  (e11AffineChartMatrix (e11ExceptionalChartIndex i)) (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex i))
def chartGamma (k : Fin 4) (i : Fin 16) : Ring i :=
  e11ExceptionalSubdivisionCoordinateHom ℂ i (AddMonoidAlgebra.single (actualCharacter (originalPencilDualGenerator 0 k)) 1)

theorem gamma_polynomial (k : Fin 4) (i : Fin 16) : polynomialIso i (chartGamma k i) =
    MvPolynomial.monomial (exponent k i) 1 := by
  rw [chartGamma, e11ExceptionalSubdivisionCoordinateHom_single]
  exact (polynomialIso i).apply_symm_apply _

theorem coordinate_dvd_gamma (k : Fin 4) (i : Fin 16) (l : Fin 4) (h : 0 < exponent k i l) :
    e11AffineChartCoordinate ℂ (e11ExceptionalChartIndex i) l ∣ chartGamma k i := by
  have hd : (MvPolynomial.X l : MvPolynomial (Fin 4) ℂ) ∣ MvPolynomial.monomial (exponent k i) 1 :=
    MvPolynomial.X_dvd_monomial.mpr (Or.inr (Nat.ne_of_gt h))
  obtain ⟨q,hq⟩ := hd
  refine ⟨(polynomialIso i).symm q, ?_⟩
  apply (polynomialIso i).injective
  rw [gamma_polynomial, map_mul, AlgEquiv.apply_symm_apply]
  change MvPolynomial.monomial (exponent k i) 1 =
    polynomialIso i ((polynomialIso i).symm (MvPolynomial.X l)) * q
  rw [AlgEquiv.apply_symm_apply]
  exact hq

theorem face_notMem (k : Fin 4) (i : Fin 16) (face : Finset (Fin 4))
    (hp : ∀ l ∉ face, 0 < exponent k i l) (a : Spec (CommRingCat.of (Ring i)))
    (hgamma : chartGamma k i ∉ a.asIdeal) :
    e11AffineChartFaceElement ℂ (e11ExceptionalChartIndex i) face ∉ a.asIdeal := by
  letI : a.asIdeal.IsPrime := a.isPrime
  intro h
  rw [e11AffineChartFaceElement, Ideal.IsPrime.prod_mem_iff] at h
  obtain ⟨l,hl,hc⟩ := h
  obtain ⟨q,hq⟩ := coordinate_dvd_gamma k i l (hp l (Finset.mem_compl.mp hl))
  exact hgamma (hq.symm ▸ a.asIdeal.mul_mem_right q hc)

end OriginalExceptionalFaceCoverData
end
end E11Paper1
