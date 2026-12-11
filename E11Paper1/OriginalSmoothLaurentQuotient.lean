module

public import E11Paper1.OriginalSmoothLaurentEvaluation

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 75000

namespace OriginalSmoothLaurentQuotient
open OriginalSmoothLaurentEvaluation (coefficient scalar eval charValue basis_values signed_coordinate)
open OriginalSmoothTargetDenominator (coordinate root)
open OriginalSmoothTargetLocalization (Local localMap sparse)
open OriginalSectorGraphEmbeddings (Common emptyRing emptyRing_embed empty_face quotientLocal)
open OriginalSectorFaceRings (graphFace graphQuotientIso graphQuotientIso_mk)
open OriginalSectorSigned (toGlobal)

private def values (i : Fin 10) : Fin 6 → Local i :=
  ![localMap i (coordinate i 0), localMap i (coordinate i 1), localMap i (coordinate i 2),
    -localMap i (coordinate i 3), localMap i (root i), localMap i (sparse i)]

private theorem charValue_eq (i : Fin 10) (v : Fin 6) : charValue i v = values i v := by
  obtain ⟨h0, h1, h2, h4, h5⟩ := basis_values i
  fin_cases v
  · exact h0
  · exact h1
  · exact h2
  · exact signed_coordinate i
  · exact h4
  · exact h5

private theorem eval_ambient (i : Fin 10) :
    (eval i).comp UniversalSectorFan.commonHom = MvPolynomial.eval₂Hom (scalar i) (values i) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change eval i (UniversalSectorFan.commonAlg (MvPolynomial.C a)) = _
    rw [UniversalSectorFan.commonAlg, MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
    change eval i (AddMonoidAlgebra.single (0 : UniversalSectorFan.Lattice) a) = scalar i a
    unfold OriginalSmoothLaurentEvaluation.eval
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    change scalar i a * _ = scalar i a
    rw [show Multiplicative.ofAdd (0 : UniversalSectorFan.Lattice) = 1 from rfl, map_one, mul_one]
  · intro v
    change eval i (UniversalSectorFan.commonAlg (MvPolynomial.X v)) = _
    rw [UniversalSectorFan.commonAlg, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
    exact charValue_eq i v

private theorem evaluate_sparse (i : Fin 10) :
    MvPolynomial.eval₂Hom (scalar i) (values i)
      (opIncSparse i OriginalSectorGlued.ambientCoordinates) = localMap i (sparse i) := by
  have he : (MvPolynomial.eval₂Hom (scalar i) (values i)).comp
      OriginalSectorGlued.ambientCoefficientAlg.toRingHom = coefficient i := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.eval₂Hom (scalar i) (values i)
        (OriginalSectorGlued.ambientCoefficientAlg (MvPolynomial.C a)) = _
      rw [OriginalSectorGlued.ambientCoefficientAlg, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.eval₂Hom_C]
      rfl
    · intro k
      rw [OriginalSmoothLaurentEvaluation.coefficient_X]
      change MvPolynomial.eval₂Hom (scalar i) (values i)
        (OriginalSectorGlued.ambientCoefficientAlg (MvPolynomial.X k)) = _
      rw [OriginalSectorGlued.ambientCoefficientAlg, MvPolynomial.aeval_X]
      fin_cases k <;> simp [values, OriginalSectorGlued.ambientCoordinates]
  change ((MvPolynomial.eval₂Hom (scalar i) (values i)).comp OriginalSectorGlued.ambientCoefficientAlg.toRingHom)
    (originalPencilSmoothSparsePolynomial i) = _
  rw [he, OriginalSmoothLaurentEvaluation.coefficient_sparse]

theorem graph_vanishes (i : Fin 10) :
    eval i (UniversalSectorFan.commonAlg (OriginalSectorGlued.graphPolynomial i)) = 0 := by
  change ((eval i).comp UniversalSectorFan.commonHom) (OriginalSectorGlued.graphPolynomial i) = 0
  rw [eval_ambient, OriginalSectorGlued.graphPolynomial, map_sub, MvPolynomial.eval₂Hom_X', evaluate_sparse]
  exact sub_self _

def faceEval (i : Fin 10) : OriginalSectorCartier.FaceRing ∅ →+* Local i :=
  (eval i).comp ((toGlobal i).symm.toRingHom.comp emptyRing.toRingHom)

theorem face_vanishes (i : Fin 10) :
    faceEval i (graphFace i 0 ∅ (Finset.empty_subset _)) = 0 := by
  have h := RingHom.congr_fun (OriginalSectorFaceRings.embedding_comp i 0 ∅ (Finset.empty_subset _))
    (OriginalSectorGlued.graphEquation i 0)
  change UniversalSectorFan.embed (OriginalSectorFaces.globalRays ∅)
    (graphFace i 0 ∅ (Finset.empty_subset _)) =
      toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays 0) (OriginalSectorGlued.graphEquation i 0)) at h
  change eval i ((toGlobal i).symm (emptyRing.toRingHom
    (graphFace i 0 ∅ (Finset.empty_subset _)))) = 0
  rw [emptyRing_embed, h, AlgEquiv.symm_apply_apply, OriginalSectorGlued.graphEquation]
  have hm := RingHom.congr_fun (UniversalSectorFan.ambientHom_common 0)
    (OriginalSectorGlued.graphPolynomial i)
  change UniversalSectorFan.embed (UniversalSectorFan.rays 0)
    (UniversalSectorFan.ambientAlg 0 (OriginalSectorGlued.graphPolynomial i)) =
      UniversalSectorFan.commonAlg (OriginalSectorGlued.graphPolynomial i) at hm
  rw [hm, graph_vanishes]

def localQuotient (i : Fin 10) :
    OriginalSectorGraphFaces.Quotient i 0 ∅ (Finset.empty_subset _) →+* Local i :=
  Ideal.Quotient.lift (Ideal.span {graphFace i 0 ∅ (Finset.empty_subset _)}) (faceEval i)
    ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (face_vanishes i)))

/-- The actual common Laurent quotient maps to the principal localization
of the original quadratic chart. -/
def toLocal (i : Fin 10) : Common →+* Local i :=
  (localQuotient i).comp ((graphQuotientIso i 0 0 0 ∅ (Finset.empty_subset _)
    (Finset.empty_subset _) (empty_face i 0)).symm.toRingHom)

theorem toLocal_quotient (i : Fin 10) : (toLocal i).comp (quotientLocal i) = eval i := by
  apply RingHom.ext
  intro x
  let a := emptyRing.symm (toGlobal i x)
  have ha := graphQuotientIso_mk i 0 0 0 ∅ (Finset.empty_subset _)
    (Finset.empty_subset _) (empty_face i 0) a
  change toLocal i (Ideal.Quotient.mk _ a) = eval i x
  rw [← ha]
  let e := graphQuotientIso i 0 0 0 ∅ (Finset.empty_subset _)
    (Finset.empty_subset _) (empty_face i 0)
  change localQuotient i (e.symm (e (Ideal.Quotient.mk _ a))) = _
  rw [AlgEquiv.symm_apply_apply]
  have hm : localQuotient i (Ideal.Quotient.mk _ a) = faceEval i a := rfl
  refine hm.trans ?_
  change eval i ((toGlobal i).symm (emptyRing a)) = _
  rw [show emptyRing a = toGlobal i x from emptyRing.apply_symm_apply _, AlgEquiv.symm_apply_apply]

end OriginalSmoothLaurentQuotient
end
end E11Paper1
