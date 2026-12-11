module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourRCharts

@[expose] public section

/-! The actual R reciprocal overlap embedded in the common graph quotient. -/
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
namespace RetainedReesR
open OriginalSectorGraphEmbeddings

def χ (m : UniversalSectorFan.Lattice) : Commonˣ :=
  Units.map (quotientLocal 3).toMonoidHom (OriginalSectorOriginalBase.characterUnit m)

theorem χ_zero : χ 0 = 1 := by
  apply Units.ext
  change quotientLocal 3 (AddMonoidAlgebra.single 0 1) = 1
  rw [← AddMonoidAlgebra.one_def, map_one]

theorem χ_add (m n : UniversalSectorFan.Lattice) : χ (m + n) = χ m * χ n := by
  apply Units.ext
  change quotientLocal 3 (AddMonoidAlgebra.single (m + n) 1) =
    quotientLocal 3 (AddMonoidAlgebra.single m 1) * quotientLocal 3 (AddMonoidAlgebra.single n 1)
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem χ_mul (m n : UniversalSectorFan.Lattice) :
    (χ m : Common) * (χ n : Common) = (χ (m + n) : Common) :=
  congrArg Units.val (χ_add m n).symm

def legacyEmbedding (c : BZeroResSide) : BZeroResChartRing c →+* Common :=
  (embedding 3 (index c)).comp (chartIso c).symm.toRingHom

theorem legacyEmbedding_injective (c : BZeroResSide) : Function.Injective (legacyEmbedding c) :=
  (embedding_injective 3 (index c)).comp (chartIso c).symm.injective

theorem legacyEmbedding_scalar (c : BZeroResSide) (a : ℂ) :
    legacyEmbedding c (algebraMap ℂ _ a) = algebraMap ℂ Common a := by
  change embedding 3 (index c) ((chartIso c).symm (algebraMap ℂ _ a)) = _
  rw [(chartIso c).symm.commutes]
  exact OriginalSectorOriginalBase.graph_embedding_scalar 3 (index c) a

theorem legacyEmbedding_signed (c : BZeroResSide) (l : Fin 5) :
    legacyEmbedding c (Ideal.Quotient.mk _ (C (UniversalSectorFan.coordinateSign (index c) l) * X l)) =
      (χ (UniversalSectorFan.dual (index c) l) : Common) := by
  rw [← chartIso_dual]
  change embedding 3 (index c) ((chartIso c).symm (chartIso c _)) = _
  rw [AlgEquiv.symm_apply_apply, embedding_mk, RetainedReesSparse.dualMonomial,
    UniversalSectorFan.embed_single]
  rfl

theorem legacyEmbedding_X (c : BZeroResSide) (l : Fin 5) :
    legacyEmbedding c (resX l) = algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) *
      (χ (UniversalSectorFan.dual (index c) l) : Common) := by
  have h := legacyEmbedding_signed c l
  simp only [map_mul] at h
  change legacyEmbedding c (algebraMap ℂ _ (UniversalSectorFan.coordinateSign (index c) l)) *
    legacyEmbedding c (resX l) = (χ (UniversalSectorFan.dual (index c) l) : Common) at h
  rw [legacyEmbedding_scalar] at h
  have hs : algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) *
      algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) = 1 := by
    rw [← map_mul, UniversalSectorFan.coordinateSign_sq, map_one]
  calc
    _ = 1 * legacyEmbedding c (resX l) := (one_mul _).symm
    _ = (algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) *
        algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l)) *
          legacyEmbedding c (resX l) := by rw [hs]
    _ = _ := by rw [mul_assoc, h]

theorem legacyEmbedding_X_unit (c : BZeroResSide) (l : Fin 5) :
    IsUnit (legacyEmbedding c (resX l)) := by
  rw [legacyEmbedding_X]
  apply IsUnit.mul
  · have hs : IsUnit (UniversalSectorFan.coordinateSign (index c) l) := by
      unfold UniversalSectorFan.coordinateSign
      split_ifs <;> norm_num
    exact hs.map (algebraMap ℂ Common)
  · exact (χ _).isUnit

def overlapEmbedding : BZeroResOverlap .w →+* Common :=
  kLoc (legacyEmbedding .w) (bZeroResSlope .w) (legacyEmbedding_X_unit .w 3)

theorem overlapEmbedding_injective : Function.Injective overlapEmbedding :=
  kLoc_injective _ (legacyEmbedding_injective .w) _ (legacyEmbedding_X_unit .w 3)

theorem overlapEmbedding_base (x : BZeroResChartRing .w) :
    overlapEmbedding (algebraMap _ (BZeroResOverlap .w) x) = legacyEmbedding .w x :=
  kLoc_algebraMap _ _ _ x

theorem overlapEmbedding_scalar (a : ℂ) :
    overlapEmbedding (algebraMap ℂ (BZeroResOverlap .w) a) = algebraMap ℂ Common a := by
  rw [IsScalarTower.algebraMap_apply ℂ (BZeroResChartRing .w) (BZeroResOverlap .w),
    overlapEmbedding_base, legacyEmbedding_scalar]

theorem overlapEmbedding_X (l : Fin 5) :
    overlapEmbedding (resLocX .w l) =
      (χ (UniversalSectorFan.dual 13 l) : Common) := by
  rw [overlapEmbedding_base, legacyEmbedding_X]
  simp [index, UniversalSectorFan.coordinateSign]

theorem overlapEmbedding_inv : overlapEmbedding (resLocInv .w) =
    (χ (-UniversalSectorFan.dual 13 3) : Common) := by
  apply (χ (UniversalSectorFan.dual 13 3)).isUnit.mul_right_injective
  have h := congrArg overlapEmbedding (resLoc_mul_inv .w)
  rw [map_mul, map_one, overlapEmbedding_X] at h
  calc
    _ = 1 := h
    _ = _ := by
      change 1 = (χ (UniversalSectorFan.dual 13 3) : Common) * (χ (-UniversalSectorFan.dual 13 3) : Common)
      rw [χ_mul, add_neg_cancel, χ_zero]
      rfl

theorem dual_transition :
    UniversalSectorFan.dual 14 0 = UniversalSectorFan.dual 13 0 ∧
    UniversalSectorFan.dual 14 1 = UniversalSectorFan.dual 13 1 ∧
    UniversalSectorFan.dual 14 2 = UniversalSectorFan.dual 13 2 +
      (UniversalSectorFan.dual 13 3 + UniversalSectorFan.dual 13 3) ∧
    UniversalSectorFan.dual 14 3 = -UniversalSectorFan.dual 13 3 ∧
    UniversalSectorFan.dual 14 4 = UniversalSectorFan.dual 13 4 := by decide +kernel

theorem overlapEmbedding_StoW : overlapEmbedding.comp bZeroResStoW.toRingHom = legacyEmbedding .s := by
  apply resQuot_ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      overlapEmbedding_scalar, legacyEmbedding_scalar]
  · intro l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [bZeroResStoW_X, legacyEmbedding_X]
    fin_cases l <;>
      simp [bZeroResStoWVals, overlapEmbedding_X, overlapEmbedding_inv,
        index, UniversalSectorFan.coordinateSign, pow_two, χ_mul,
        dual_transition.1, dual_transition.2.1, dual_transition.2.2.1,
        dual_transition.2.2.2.1, dual_transition.2.2.2.2]
    exact (neg_one_mul (χ (UniversalSectorFan.dual 13 2 +
      (UniversalSectorFan.dual 13 3 + UniversalSectorFan.dual 13 3)) : Common)).symm

end RetainedReesR
end
end E11Paper1.Chart4
