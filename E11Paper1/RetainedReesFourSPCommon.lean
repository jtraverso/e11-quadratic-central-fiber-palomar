module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourPRIntersection
public import E11Paper1.Chart4.BZeroSPOverlapMaps

@[expose] public section

/-! The four original S/P overlap maps in the actual graph comparison ring. -/
namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesSP
open OriginalSectorGraphEmbeddings
open RetainedReesR (χ χ_zero χ_mul)
attribute [local irreducible] RetainedReesR.χ

local instance pSelfAction (c : BZeroSSChart) :
    DistribMulAction (BZeroSSChartRing c) (BZeroSSChartRing c) :=
  (Semiring.toModule : Module (BZeroSSChartRing c) (BZeroSSChartRing c)).toDistribMulAction

def sIndex : BZeroSPPiece → Fin 8 | .p1 => 3 | .p2 => 1 | .p3 => 6 | .p4 => 2

def sChartIso (p : BZeroSPPiece) :
    OriginalSectorGlued.ChartRing 3 (OriginalSectorSparseLattice.index (sIndex p)) ≃ₐ[ℂ]
      BZeroSpChartRing (spoS p) := by
  cases p
  · exact RetainedReesSparse.chartIso 3
  · exact RetainedReesSparse.chartIso 1
  · exact RetainedReesSparse.chartIso 6
  · exact RetainedReesSparse.chartIso 2

def sLegacy (p : BZeroSPPiece) : BZeroSpChartRing (spoS p) →+* Common :=
  (embedding 3 (OriginalSectorSparseLattice.index (sIndex p))).comp (sChartIso p).symm.toRingHom

theorem sLegacy_scalar (p : BZeroSPPiece) (a : ℂ) :
    sLegacy p (algebraMap ℂ _ a) = algebraMap ℂ Common a := by
  cases p
  · exact RetainedReesSparse.legacyEmbedding_scalar 3 a
  · exact RetainedReesSparse.legacyEmbedding_scalar 1 a
  · exact RetainedReesSparse.legacyEmbedding_scalar 6 a
  · exact RetainedReesSparse.legacyEmbedding_scalar 2 a

def sExponent (p : BZeroSPPiece) (k : Fin 5) : UniversalSectorFan.Lattice :=
  if k = 0 then UniversalSectorFan.character 0 else
    UniversalSectorFan.dual (OriginalSectorSparseLattice.index (sIndex p)) k

theorem sLegacy_X (p : BZeroSPPiece) (k : Fin 5) :
    sLegacy p (spX k) = (χ (sExponent p k) : Common) := by
  rw [RetainedReesP.χ_value]
  cases p <;> fin_cases k
  · exact RetainedReesSparse.legacyEmbedding_x0 3
  · exact RetainedReesSparse.legacyEmbedding_coordinate 3 0
  · exact RetainedReesSparse.legacyEmbedding_coordinate 3 1
  · exact RetainedReesSparse.legacyEmbedding_coordinate 3 2
  · exact RetainedReesSparse.legacyEmbedding_coordinate 3 3
  · exact RetainedReesSparse.legacyEmbedding_x0 1
  · exact RetainedReesSparse.legacyEmbedding_coordinate 1 0
  · exact RetainedReesSparse.legacyEmbedding_coordinate 1 1
  · exact RetainedReesSparse.legacyEmbedding_coordinate 1 2
  · exact RetainedReesSparse.legacyEmbedding_coordinate 1 3
  · exact RetainedReesSparse.legacyEmbedding_x0 6
  · exact RetainedReesSparse.legacyEmbedding_coordinate 6 0
  · exact RetainedReesSparse.legacyEmbedding_coordinate 6 1
  · exact RetainedReesSparse.legacyEmbedding_coordinate 6 2
  · exact RetainedReesSparse.legacyEmbedding_coordinate 6 3
  · exact RetainedReesSparse.legacyEmbedding_x0 2
  · exact RetainedReesSparse.legacyEmbedding_coordinate 2 0
  · exact RetainedReesSparse.legacyEmbedding_coordinate 2 1
  · exact RetainedReesSparse.legacyEmbedding_coordinate 2 2
  · exact RetainedReesSparse.legacyEmbedding_coordinate 2 3

def pieceEmbedding (p : BZeroSPPiece) : SPOP p →+* Common :=
  kLoc (RetainedReesP.legacyEmbedding (spoP p)) (ssX 4)
    (RetainedReesP.legacyEmbedding_X_unit (spoP p) 4)

theorem pieceEmbedding_base (p : BZeroSPPiece) (a : BZeroSSChartRing (spoP p)) :
    pieceEmbedding p (algebraMap _ (SPOP p) a) = RetainedReesP.legacyEmbedding (spoP p) a :=
  kLoc_algebraMap _ _ _ a

theorem pieceEmbedding_injective (p : BZeroSPPiece) : Function.Injective (pieceEmbedding p) :=
  kLoc_injective _ (RetainedReesP.legacyEmbedding_injective (spoP p)) _ _

theorem pieceEmbedding_scalar (p : BZeroSPPiece) (a : ℂ) :
    pieceEmbedding p (algebraMap ℂ (SPOP p) a) = algebraMap ℂ Common a := by
  rw [IsScalarTower.algebraMap_apply ℂ (BZeroSSChartRing (spoP p)) (SPOP p),
    pieceEmbedding_base, RetainedReesP.legacyEmbedding_scalar]

theorem pieceEmbedding_inv (p : BZeroSPPiece) : pieceEmbedding p (spoHinv p) =
    (χ (-UniversalSectorFan.dual (RetainedReesP.index (spoP p)) 4) : Common) := by
  apply (χ (UniversalSectorFan.dual (RetainedReesP.index (spoP p)) 4)).isUnit.mul_right_injective
  have h := congrArg (pieceEmbedding p) (spoH_mul_inv p)
  rw [map_mul, map_one, pieceEmbedding_base, RetainedReesP.legacyEmbedding_X,
    RetainedReesP.sign_four, map_one, one_mul] at h
  calc
    _ = 1 := h
    _ = _ := by
      change 1 = (χ (UniversalSectorFan.dual (RetainedReesP.index (spoP p)) 4) : Common) *
        (χ (-UniversalSectorFan.dual (RetainedReesP.index (spoP p)) 4) : Common)
      rw [χ_mul, add_neg_cancel, χ_zero]
      rfl

def pExponent : BZeroSPPiece → Fin 5 → UniversalSectorFan.Lattice
  | .p1 => ![UniversalSectorFan.dual 8 0, UniversalSectorFan.dual 8 3,
      -UniversalSectorFan.dual 8 4, UniversalSectorFan.dual 8 2 + UniversalSectorFan.dual 8 4,
      UniversalSectorFan.dual 8 1]
  | .p2 => ![UniversalSectorFan.dual 9 0, UniversalSectorFan.dual 9 2 + UniversalSectorFan.dual 9 4,
      -UniversalSectorFan.dual 9 4, UniversalSectorFan.dual 9 1, UniversalSectorFan.dual 9 3]
  | .p3 => ![UniversalSectorFan.dual 10 0, -UniversalSectorFan.dual 10 4,
      UniversalSectorFan.dual 10 2 + -UniversalSectorFan.dual 10 4,
      UniversalSectorFan.dual 10 3 + UniversalSectorFan.dual 10 4,
      UniversalSectorFan.dual 10 1 + UniversalSectorFan.dual 10 4]
  | .p4 => ![UniversalSectorFan.dual 11 0, UniversalSectorFan.dual 11 2,
      -UniversalSectorFan.dual 11 4, UniversalSectorFan.dual 11 1 + UniversalSectorFan.dual 11 4,
      UniversalSectorFan.dual 11 3]

theorem exponent_bridge (p : BZeroSPPiece) (k : Fin 5) : sExponent p k = pExponent p k := by
  cases p <;> fin_cases k <;> decide +kernel

private theorem cancelNegative {T : Type} [Ring T] (x : T) : -(-1 * x) = x := by
  rw [neg_one_mul, neg_neg]

theorem pieceEmbedding_spoG (p : BZeroSPPiece) :
    (pieceEmbedding p).comp (spoG p).toRingHom = sLegacy p := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change pieceEmbedding p (spoG p (algebraMap ℂ _ a)) = sLegacy p (algebraMap ℂ _ a)
    rw [(spoG p).commutes, pieceEmbedding_scalar, sLegacy_scalar]
  · intro k
    change pieceEmbedding p (spoG p (spX k)) = sLegacy p (spX k)
    rw [spoG_X, sLegacy_X, exponent_bridge]
    cases p <;> fin_cases k <;>
      simp [spoGVals, pieceEmbedding_base, pieceEmbedding_inv, spoP,
        RetainedReesP.index, pExponent]
    all_goals
      repeat' erw [RetainedReesP.legacyEmbedding_X]
      simp [RetainedReesP.index, UniversalSectorFan.coordinateSign, χ_mul, cancelNegative]

end RetainedReesSP
end
end E11Paper1.Chart4
