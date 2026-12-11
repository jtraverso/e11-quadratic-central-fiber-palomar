module

public import E11Paper1.OriginalSectorWholeGraphComparisons
public import E11Paper1.OriginalPencilLaurentIdentification

@[expose] public section

/-! Transport of the SAME original root parameter on the whole graph opens.
The original quadratic-base triangle is a separate required identity. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
  OriginalSectorWholeGraph.originalOverlapOpen
namespace OriginalSectorRootTransport
open OriginalSectorFaces OriginalSectorSigned OriginalSectorFaceChartMaps

theorem embedding_scalar (i j : Fin 10) (c : Fin 15) (a : ℂ) :
    embedding i j c (algebraMap ℂ (Piece i j c) a) = algebraMap ℂ UniversalSectorFan.K a := by
  have h := RingHom.congr_fun (embedding_base i j c) (algebraMap ℂ (UniversalSectorFan.A c) a)
  change embedding i j c
    (algebraMap (UniversalSectorFan.A c) (Piece i j c) (algebraMap ℂ (UniversalSectorFan.A c) a)) =
      toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
        (algebraMap ℂ (UniversalSectorFan.A c) a)) at h
  rw [← IsScalarTower.algebraMap_apply ℂ (UniversalSectorFan.A c) (Piece i j c),
    UniversalSectorFan.embed_scalar, (toGlobal i).commutes] at h
  exact h

theorem beta_scalar (i j : Fin 10) (c : Fin 15) (a : ℂ) :
    beta i j c (algebraMap ℂ (UniversalSectorFan.A (matchingChart i j c)) a) =
      algebraMap ℂ (Piece i j c) a := by
  apply embedding_injective i j c
  rw [embedding_scalar]
  have h := RingHom.congr_fun (beta_global i j c)
    (algebraMap ℂ (UniversalSectorFan.A (matchingChart i j c)) a)
  change embedding i j c (beta i j c (algebraMap ℂ (UniversalSectorFan.A (matchingChart i j c)) a)) =
    toGlobal j (UniversalSectorFan.embed (UniversalSectorFan.rays (matchingChart i j c))
      (algebraMap ℂ (UniversalSectorFan.A (matchingChart i j c)) a)) at h
  rw [UniversalSectorFan.embed_scalar, (toGlobal j).commutes] at h
  exact h

def betaAlg (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.A (matchingChart i j c) →ₐ[ℂ] Piece i j c where
  __ := beta i j c
  commutes' := beta_scalar i j c

theorem beta_parameter (i j : Fin 10) (c : Fin 15) :
    (beta i j c).comp (principalParameterHom (R := ℂ)
      (UniversalSectorFan.charMonomial (matchingChart i j c) 4)) =
      principalParameterHom (R := ℂ)
        (algebraMap (UniversalSectorFan.A c) (Piece i j c) (UniversalSectorFan.charMonomial c 4)) := by
  have h := OriginalSectorGlued.principal_naturality (betaAlg i j c)
    (UniversalSectorFan.charMonomial (matchingChart i j c) 4)
  have hr : betaAlg i j c (UniversalSectorFan.charMonomial (matchingChart i j c) 4) =
      algebraMap (UniversalSectorFan.A c) (Piece i j c) (UniversalSectorFan.charMonomial c 4) :=
    beta_root i j c
  rw [hr] at h
  exact h

theorem chart_rootMap (c : Fin 15) :
    UniversalSectorFan.chart c ≫ OriginalSectorGlued.rootMap =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (UniversalSectorFan.charMonomial c 4))) := by
  rw [OriginalSectorGlued.rootMap, UniversalSectorFan.chart_toAmbient_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun h => Spec.map (CommRingCat.ofHom h))
  simpa only [UniversalSectorFan.ambientHom, UniversalSectorFan.ambientAlg, MvPolynomial.aeval_X] using
    OriginalSectorGlued.principal_naturality (UniversalSectorFan.ambientAlg c)
      (MvPolynomial.X (4 : Fin 6))

theorem piece_rootMap (i j : Fin 10) (c : Fin 15) :
    OriginalSectorWholeAmbient.piece i j c ≫ OriginalSectorGlued.rootMap =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (algebraMap (UniversalSectorFan.A c) (Piece i j c) (UniversalSectorFan.charMonomial c 4)))) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (UniversalSectorFan.A c) (Piece i j c))) ≫
    UniversalSectorFan.chart c) ≫ OriginalSectorGlued.rootMap = _
  rw [Category.assoc, chart_rootMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    (OriginalSectorGlued.principal_naturality
      (IsScalarTower.toAlgHom ℂ (UniversalSectorFan.A c) (Piece i j c))
      (UniversalSectorFan.charMonomial c 4))

theorem ambient_homRaw_rootMap (i j : Fin 10) :
    OriginalSectorWholeAmbient.homRaw i j ≫ OriginalSectorGlued.rootMap =
      (OriginalSectorWholeAmbient.W i j).ι ≫ OriginalSectorGlued.rootMap := by
  apply pieceGlue_hom_ext (OriginalSectorWholeAmbient.W i j)
    (OriginalSectorWholeAmbient.piece i j) (OriginalSectorWholeAmbient.piece_range i j)
    (OriginalSectorWholeAmbient.cover i j)
  intro c
  rw [← Category.assoc, OriginalSectorWholeAmbient.homRaw_piece]
  conv_rhs => rw [← Category.assoc, opensLift_ι]
  rw [Category.assoc, chart_rootMap, piece_rootMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (beta_parameter i j c)

@[reassoc]
theorem ambient_hom_rootMap (i j : Fin 10) :
    OriginalSectorWholeAmbient.hom i j ≫ (OriginalSectorWholeAmbient.W j i).ι ≫
      OriginalSectorGlued.rootMap = (OriginalSectorWholeAmbient.W i j).ι ≫ OriginalSectorGlued.rootMap := by
  rw [OriginalSectorWholeAmbient.hom_ι_assoc, ambient_homRaw_rootMap]

@[reassoc]
theorem graph_hom_parameter (i j : Fin 10) :
    OriginalSectorWholeGraph.hom i j ≫ (OriginalSectorWholeGraph.W j i).ι ≫
      OriginalSectorGlued.parameter j =
      (OriginalSectorWholeGraph.W i j).ι ≫ OriginalSectorGlued.parameter i := by
  simp only [OriginalSectorGlued.parameter,
    ← OriginalSectorWholeGraph.ambientProjection_ι_assoc,
    OriginalSectorWholeGraph.hom_ambientProjection_assoc, ambient_hom_rootMap]

theorem opens_iso_over {X Y S : Scheme} (U U' : X.Opens) (V V' : Y.Opens)
    (hU : U = U') (hV : V = V') (e : U.toScheme ≅ V.toScheme)
    (f : X ⟶ S) (g : Y ⟶ S) (he : e.hom ≫ V.ι ≫ g = U.ι ≫ f) :
    (eqToIso (congrArg (fun A : X.Opens => A.toScheme) hU.symm) ≪≫ e ≪≫
      eqToIso (congrArg (fun B : Y.Opens => B.toScheme) hV)).hom ≫ V'.ι ≫ g = U'.ι ≫ f := by
  subst U'
  subst V'
  simpa using he

def originalParameter (i j : Fin 10) :
    (OriginalSectorWholeGraph.originalW i j).toScheme ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  (OriginalSectorWholeGraph.originalW i j).ι ≫ OriginalSectorGlued.parameter i

@[reassoc]
theorem originalIso_parameter (i j : Fin 10) :
    (OriginalSectorWholeGraph.originalIso i j).hom ≫ originalParameter j i = originalParameter i j := by
  exact opens_iso_over (OriginalSectorWholeGraph.W i j) (OriginalSectorWholeGraph.originalW i j)
    (OriginalSectorWholeGraph.W j i) (OriginalSectorWholeGraph.originalW j i)
    (OriginalSectorWholeGraph.W_eq_originalW i j) (OriginalSectorWholeGraph.W_eq_originalW j i)
    (OriginalSectorWholeGraph.iso i j) (OriginalSectorGlued.parameter i) (OriginalSectorGlued.parameter j)
    (graph_hom_parameter i j)

theorem originalIso_inv_parameter (i j : Fin 10) :
    (OriginalSectorWholeGraph.originalIso i j).inv ≫ originalParameter i j = originalParameter j i := by
  rw [← originalIso_parameter i j, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

abbrev OriginalZeroFiber (i j : Fin 10) :=
  pullback (originalParameter i j) (polynomialZeroLocusι ℂ)

def originalZeroMap (i j : Fin 10) : OriginalZeroFiber i j ⟶ OriginalZeroFiber j i :=
  pullback.map (originalParameter i j) (polynomialZeroLocusι ℂ)
    (originalParameter j i) (polynomialZeroLocusι ℂ)
    (OriginalSectorWholeGraph.originalIso i j).hom
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)}))))
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ))))
    ((Category.comp_id (originalParameter i j)).trans (originalIso_parameter i j).symm)
    ((Category.comp_id (polynomialZeroLocusι ℂ)).trans (Category.id_comp (polynomialZeroLocusι ℂ)).symm)

instance (i j : Fin 10) : IsIso (originalZeroMap i j) := by
  unfold originalZeroMap
  infer_instance

def originalZeroIso (i j : Fin 10) : OriginalZeroFiber i j ≅ OriginalZeroFiber j i :=
  asIso (originalZeroMap i j)

end OriginalSectorRootTransport
end
end E11Paper1

/-! The literal ORIGINAL Laurent pencil maps to the graph comparison
ring with t equal to the square of the SAME s. -/
namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
namespace OriginalSectorOriginalBase
open OriginalSectorFaces OriginalSectorSigned OriginalSectorFaceRings OriginalSectorGraphEmbeddings

def characterUnit (m : UniversalSectorFan.Lattice) : UniversalSectorFan.Kˣ where
  val := AddMonoidAlgebra.single m 1
  inv := AddMonoidAlgebra.single (-m) 1
  val_inv := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  inv_val := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

theorem commonGraph_zero : quotient commonGraph = 0 := by
  have he : emptyRing (graphFace 0 0 ∅ (Finset.empty_subset _)) =
      AddMonoidAlgebra.single (shift 0) 1 * commonGraph := by
    change emptyRing.toRingHom _ = _
    rw [emptyRing_embed]
    exact graphFace_embed 0 0 ∅ (Finset.empty_subset _)
  have hz : quotient (emptyRing (graphFace 0 0 ∅ (Finset.empty_subset _))) = 0 := by
    change Ideal.Quotient.mk _ (emptyRing.symm
      (emptyRing (graphFace 0 0 ∅ (Finset.empty_subset _)))) = 0
    rw [AlgEquiv.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [he, map_mul] at hz
  have hu : IsUnit (quotient (AddMonoidAlgebra.single (shift 0) 1)) :=
    (characterUnit (shift 0)).isUnit.map quotient
  apply hu.mul_right_injective
  simpa only [mul_zero] using hz

def coefficientHom : E11AnticanonicalLaurentPolynomial →+* Common :=
  quotient.comp (AddMonoidAlgebra.mapDomainRingHom ℂ extend)

theorem coefficient_single (m : GlobalLatticePoint) (a : ℂ) :
    coefficientHom (AddMonoidAlgebra.single m a) = quotient (AddMonoidAlgebra.single (extend m) a) := by
  change quotient (AddMonoidAlgebra.mapDomain extend (AddMonoidAlgebra.single m a)) = _
  rw [AddMonoidAlgebra.mapDomain_single]

theorem coefficient_sparse : coefficientHom e11SparseAnticanonicalSection = quotient sparse := by
  simp only [e11SparseAnticanonicalSection_eq_sum, map_sum, coefficient_single, sparse]

def rootValue : Common := quotient (AddMonoidAlgebra.single globalRoot 1)

theorem root_square : rootValue ^ 2 = quotient (AddMonoidAlgebra.single (2 • globalRoot) 1) := by
  rw [rootValue, ← map_pow, AddMonoidAlgebra.single_pow, one_pow]

theorem graph_equation :
    (-AddMonoidAlgebra.single (2 • globalRoot) (1 : ℂ)) * commonGraph =
      1 + AddMonoidAlgebra.single (2 • globalRoot) 1 * sparse := by
  simp only [commonGraph, mul_sub, neg_mul, mul_neg, neg_neg, sub_neg_eq_add,
    AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]

def baseEval : Polynomial E11AnticanonicalLaurentPolynomial →+* Common :=
  Polynomial.eval₂RingHom coefficientHom (rootValue ^ 2)

theorem baseEval_relation : baseEval e11LaurentPencilPolynomial = 0 := by
  change Polynomial.eval₂ coefficientHom (rootValue ^ 2)
    (Polynomial.C 1 + Polynomial.X * Polynomial.C e11SparseAnticanonicalSection) = 0
  rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C, map_one, coefficient_sparse, root_square]
  simpa only [map_mul, map_add, map_one, commonGraph_zero, mul_zero] using
    (congrArg quotient graph_equation).symm

def toCommon : E11LaurentPencilAlgebra →+* Common :=
  Ideal.Quotient.lift _ baseEval (by
    have h : Ideal.span {e11LaurentPencilPolynomial} ≤ RingHom.ker baseEval := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact baseEval_relation
    intro a ha
    exact h ha)

theorem toCommon_parameter : toCommon (Ideal.Quotient.mk _ Polynomial.X) = rootValue ^ 2 := by
  change baseEval Polynomial.X = _
  exact Polynomial.eval₂_X _ _

theorem toCommon_coefficient (m : GlobalLatticePoint) (a : ℂ) :
    toCommon (Ideal.Quotient.mk _ (Polynomial.C (AddMonoidAlgebra.single m a))) =
      quotient (AddMonoidAlgebra.single (extend m) a) := by
  change Polynomial.eval₂ coefficientHom (rootValue ^ 2)
    (Polynomial.C (AddMonoidAlgebra.single m a)) = _
  rw [Polynomial.eval₂_C]
  exact coefficient_single m a

end OriginalSectorOriginalBase
end
end E11Paper1
