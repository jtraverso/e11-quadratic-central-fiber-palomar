module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.OriginalSectorWholeBaseTriangles

@[expose] public section

/-! Concrete comparison with the eight retained sparse Rees-chart rings.
The free-coordinate graph swap is used on the WHOLE charts, including k=0. -/
namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesSparse
open OriginalSectorSparseLattice OriginalSectorGraphEmbeddings

local instance legacyCommRing (c : Fin 8) : CommRing (BZeroSpChartRing (chart c)) :=
  Ideal.Quotient.commRing _
local instance legacySelfAction (c : Fin 8) :
    DistribMulAction (BZeroSpChartRing (chart c)) (BZeroSpChartRing (chart c)) :=
  (Semiring.toModule : Module (BZeroSpChartRing (chart c))
    (BZeroSpChartRing (chart c))).toDistribMulAction

theorem oldIndex_sparse (c : Fin 8) : OriginalSectorGraph.oldIndex (index c) = .inl (RetainedReesIndices.oldSparse (chart c)) := by
  fin_cases c <;> rfl

theorem relation_zero (c : BZeroSpChart) :
    OriginalSectorCharts.relation 3 (.inl (RetainedReesIndices.oldSparse c)) = bZeroSpRelation c := by
  rw [bZeroSpRelation_eq]
  change X 0 - opIncSparse 3 ![X 0,
    E11Paper1.bZeroSpSubst (RetainedReesIndices.oldSparse c) 1,
    E11Paper1.bZeroSpSubst (RetainedReesIndices.oldSparse c) 2,
    E11Paper1.bZeroSpSubst (RetainedReesIndices.oldSparse c) 3] *
    E11Paper1.bZeroSpSubst (RetainedReesIndices.oldSparse c) 5 = _
  rw [RetainedReesIndices.sparseSubst c 1, RetainedReesIndices.sparseSubst c 2,
    RetainedReesIndices.sparseSubst c 3, RetainedReesIndices.sparseSubst c 5]
  rw [RetainedReesIndices.sparse_three, bZeroIncidenceSparse_explicit]
  rfl

def hypersurfaceIso (c : Fin 8) :
    OriginalSectorCharts.Ring 3 (OriginalSectorGraph.oldIndex (index c)) ≃ₐ[ℂ]
      BZeroSpChartRing (chart c) :=
  Ideal.quotientEquivAlgOfEq ℂ (congrArg (fun F : HypAmbient => Ideal.span {F})
    (by rw [oldIndex_sparse, relation_zero]))

theorem hypersurfaceIso_mk (c : Fin 8) (f : HypAmbient) :
    hypersurfaceIso c (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f := rfl

def chartIso (c : Fin 8) : OriginalSectorGlued.ChartRing 3 (index c) ≃ₐ[ℂ]
    BZeroSpChartRing (chart c) :=
  (OriginalSectorGraph.ringIso 3 (index c)).trans (hypersurfaceIso c)

theorem chartIso_original (c : Fin 8) (k : Fin 4) :
    chartIso c (OriginalSectorGlued.originalX 3 (index c) k) =
      Ideal.Quotient.mk _ (bZeroSpSubst (chart c) k.castSucc.castSucc) := by
  change hypersurfaceIso c
    (OriginalSectorGraph.ringIso 3 (index c) (OriginalSectorGlued.originalX 3 (index c) k)) = _
  rw [OriginalSectorGraph.ringIso_originalX]
  change Ideal.Quotient.mk _ (OriginalSectorCharts.coordinates
    (OriginalSectorGraph.oldIndex (index c)) k) = _
  rw [oldIndex_sparse]
  fin_cases k
  · rfl
  · exact congrArg (Ideal.Quotient.mk _) (RetainedReesIndices.sparseSubst (chart c) 1)
  · exact congrArg (Ideal.Quotient.mk _) (RetainedReesIndices.sparseSubst (chart c) 2)
  · exact congrArg (Ideal.Quotient.mk _) (RetainedReesIndices.sparseSubst (chart c) 3)

theorem chartIso_root (c : Fin 8) :
    chartIso c (OriginalSectorGlued.root 3 (index c)) =
      Ideal.Quotient.mk _ (bZeroSpSubst (chart c) 4) := by
  change hypersurfaceIso c (OriginalSectorGraph.ringIso 3 (index c)
    (OriginalSectorGlued.root 3 (index c))) = _
  rw [OriginalSectorGraph.ringIso_root]
  change Ideal.Quotient.mk _ (OriginalSectorCharts.root (OriginalSectorGraph.oldIndex (index c))) = _
  rw [oldIndex_sparse]
  exact congrArg (Ideal.Quotient.mk _) (RetainedReesIndices.sparseSubst (chart c) 4)

def dualMonomial (c : Fin 15) (l : Fin 5) : UniversalSectorFan.A c :=
  AddMonoidAlgebra.single ⟨UniversalSectorFan.dual c l, by
    intro r hr
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
    rw [UniversalSectorFan.dual_pairing]
    split_ifs <;> norm_num⟩ 1

theorem coefficient_dual (c : Fin 15) (l : Fin 5) :
    UniversalSectorFan.coefficientEquiv c (dualMonomial c l) =
      C (UniversalSectorFan.coordinateSign c l) * X l := by
  let m : UniversalSectorFan.Cone c := ⟨UniversalSectorFan.dual c l, by
    intro r hr
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
    rw [UniversalSectorFan.dual_pairing]
    split_ifs <;> norm_num⟩
  have he : UniversalSectorFan.exponentEquiv c m = Finsupp.single l 1 := by
    ext k
    apply Int.ofNat_inj.mp
    rw [UniversalSectorFan.exponentEquiv_apply]
    change UniversalSectorFan.pair (UniversalSectorFan.ray c k) (UniversalSectorFan.dual c l) = _
    rw [UniversalSectorFan.dual_pairing]
    simp [Finsupp.single_apply]
  change UniversalSectorFan.signHom c
    (UniversalSectorFan.positiveCoefficientEquiv c (AddMonoidAlgebra.single m 1)) = _
  rw [UniversalSectorFan.positiveCoefficientEquiv_single, he]
  change UniversalSectorFan.signHom c (X l) = _
  exact aeval_X _ _

theorem sparse_sign (c : Fin 8) (l : Fin 5) :
    UniversalSectorFan.coordinateSign (index c) l = 1 := by
  fin_cases c <;> simp [index, UniversalSectorFan.coordinateSign]

theorem coefficient_sparse_dual (c : Fin 8) (l : Fin 5) :
    UniversalSectorFan.coefficientEquiv (index c) (dualMonomial (index c) l) = X l := by
  rw [coefficient_dual, sparse_sign, C_1, one_mul]

theorem chartIso_toric (c : Fin 8) (l : Fin 4) :
    chartIso c (Ideal.Quotient.mk _ (dualMonomial (index c) l.succ)) =
      (spX l.succ : BZeroSpChartRing (chart c)) := by
  change hypersurfaceIso c (OriginalSectorGraph.ringIso 3 (index c)
    (Ideal.Quotient.mk _ (dualMonomial (index c) l.succ))) = _
  rw [OriginalSectorGraph.ringIso_mk, if_pos (show (index c).val < 8 from c.isLt),
    coefficient_sparse_dual, PolynomialGraphSwap.subst_ne _ _ (Fin.succ_ne_zero l)]
  rfl

def legacyEmbedding (c : Fin 8) : BZeroSpChartRing (chart c) →+* Common :=
  (embedding 3 (index c)).comp (chartIso c).symm.toRingHom

theorem legacyEmbedding_injective (c : Fin 8) : Function.Injective (legacyEmbedding c) :=
  (embedding_injective 3 (index c)).comp (chartIso c).symm.injective

theorem legacyEmbedding_scalar (c : Fin 8) (a : ℂ) :
    legacyEmbedding c (algebraMap ℂ (BZeroSpChartRing (chart c)) a) = algebraMap ℂ Common a := by
  change embedding 3 (index c) ((chartIso c).symm (algebraMap ℂ _ a)) = _
  rw [(chartIso c).symm.commutes]
  exact OriginalSectorOriginalBase.graph_embedding_scalar 3 (index c) a

theorem legacyEmbedding_coordinate (c : Fin 8) (l : Fin 4) :
    legacyEmbedding c (spX l.succ) =
      quotientLocal 3 (AddMonoidAlgebra.single (UniversalSectorFan.dual (index c) l.succ) 1) := by
  change embedding 3 (index c) ((chartIso c).symm (spX l.succ)) = _
  rw [← chartIso_toric, AlgEquiv.symm_apply_apply, embedding_mk]
  rw [dualMonomial, UniversalSectorFan.embed_single]

theorem legacyEmbedding_coordinate_unit (c : Fin 8) (l : Fin 4) :
    IsUnit (legacyEmbedding c (spX l.succ)) := by
  rw [legacyEmbedding_coordinate]
  exact (OriginalSectorOriginalBase.characterUnit (UniversalSectorFan.dual (index c) l.succ)).isUnit.map
    (quotientLocal 3)

theorem legacyEmbedding_x0 (c : Fin 8) :
    legacyEmbedding c (spX 0) =
      quotientLocal 3 (AddMonoidAlgebra.single (UniversalSectorFan.character 0) 1) := by
  have h := chartIso_original c 0
  change chartIso c (OriginalSectorGlued.originalX 3 (index c) 0) = spX 0 at h
  change embedding 3 (index c) ((chartIso c).symm (spX 0)) = _
  rw [← h, AlgEquiv.symm_apply_apply]
  change embedding 3 (index c) (Ideal.Quotient.mk _ (UniversalSectorFan.charMonomial (index c) 0)) = _
  rw [embedding_mk, UniversalSectorFan.embed_character]

theorem legacyProd_unit (c : Fin 8) : IsUnit (legacyEmbedding c (spProdY (chart c))) := by
  simp only [spProdY, map_mul]
  exact (((legacyEmbedding_coordinate_unit c 0).mul (legacyEmbedding_coordinate_unit c 1)).mul
    (legacyEmbedding_coordinate_unit c 2)).mul (legacyEmbedding_coordinate_unit c 3)

def localizationEmbedding (c : Fin 8) : Localization.Away (spProdY (chart c)) →+* Common :=
  kLoc (legacyEmbedding c) (spProdY (chart c)) (legacyProd_unit c)

theorem localizationEmbedding_injective (c : Fin 8) : Function.Injective (localizationEmbedding c) :=
  kLoc_injective (legacyEmbedding c) (legacyEmbedding_injective c) _ (legacyProd_unit c)

end RetainedReesSparse
end
end E11Paper1.Chart4
