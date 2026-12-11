module

public import E11Paper1.OriginalSmoothLaurentReverse
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

namespace OriginalSmoothLaurentIso
open UniversalSectorFan (K Lattice character)
open OriginalSmoothTargetDenominator (coordinate root)
open OriginalSmoothTargetLocalization (Local localMap sparse)
open OriginalSmoothLaurentEvaluation (eval scalar charValue basis_values)
open OriginalSmoothLaurentQuotient (toLocal toLocal_quotient)
open OriginalSmoothLaurentReverse (toQuotient fromLocal fromLocal_on_target)
open OriginalSectorGraphEmbeddings (Common quotientLocal embedding embedding_mk)

private abbrev chart (i : Fin 10) := OriginalSectorGlued.ChartRing i 0
private abbrev q (i : Fin 10) := originalPencilChartParameter i.succ

private def raw (i : Fin 10) : OriginalPencilChartAlgebra i.succ →+* chart i :=
  (OriginalSectorGlued.rawChartHom i 0).comp (originalPencilSmoothChartEquiv i).toRingHom

private theorem raw_parameter (i : Fin 10) : raw i (q i) = (OriginalSectorGlued.root i 0)^2 := by
  change OriginalSectorGlued.rawChartHom i 0
    (originalPencilSmoothChartEquiv i (originalPencilChartParameter i.succ)) = _
  rw [originalPencilSmoothChartEquiv_parameter]
  exact opIncPencilHom_parameter i _ _ _

private theorem quotient_of (i : Fin 10) (a : OriginalPencilChartAlgebra i.succ) :
    toQuotient i (AdjoinRoot.of (X^2 - C (q i)) a) = embedding i 0 (raw i a) := by
  let h : (X^2 - C (q i)).eval₂ (raw i) (OriginalSectorGlued.root i 0) = 0 := by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, raw_parameter, sub_self]
  change embedding i 0
    (AdjoinRoot.lift (raw i) (OriginalSectorGlued.root i 0) h (AdjoinRoot.of _ a)) = _
  exact congrArg (embedding i 0) (AdjoinRoot.lift_of h)

private theorem raw_sparse (i : Fin 10) :
    raw i (Ideal.Quotient.mk _ (C (originalPencilSparseSection i.succ))) =
      Ideal.Quotient.mk _ (UniversalSectorFan.charMonomial 0 5) := by
  change OriginalSectorGlued.rawChartHom i 0
    (originalPencilSmoothChartEquiv i (Ideal.Quotient.mk _ (C (originalPencilSparseSection i.succ)))) = _
  rw [originalPencilSmoothChartEquiv_coefficient, originalPencilSmoothCoefficientEquiv_sparse]
  exact (opIncPencilHom_coefficient i _ _ _ (originalPencilSmoothSparsePolynomial i)).trans
    (OriginalSectorGlued.graph_zero i 0).symm

private theorem sparse_image (i : Fin 10) :
    toQuotient i (sparse i) =
      quotientLocal i (AddMonoidAlgebra.single (character 5) 1) := by
  change toQuotient i (AdjoinRoot.of (X^2 - C (q i))
    (Ideal.Quotient.mk _ (C (originalPencilSparseSection i.succ)))) = _
  rw [quotient_of, raw_sparse, embedding_mk, UniversalSectorFan.embed_character]

private theorem eval_scalar (i : Fin 10) (a : ℂ) :
    eval i (AddMonoidAlgebra.single (0 : Lattice) a) = scalar i a := by
  unfold OriginalSmoothLaurentEvaluation.eval
  rw [AddMonoidAlgebra.liftNCRingHom_single,
    show Multiplicative.ofAdd (0 : Lattice) = 1 from rfl, map_one, mul_one]

private theorem scalar_image (i : Fin 10) (a : ℂ) :
    fromLocal i (scalar i a) = quotientLocal i (AddMonoidAlgebra.single (0 : Lattice) a) := by
  let b : OriginalPencilChartAlgebra i.succ :=
    Ideal.Quotient.mk _ (C ((originalPencilSmoothCoefficientEquiv i).symm (MvPolynomial.C a)))
  let z : OriginalFinalNormalizationCharts.ChartRing (some i) := AdjoinRoot.of (X ^ 2 - C (q i)) b
  change fromLocal i (localMap i z) = _
  refine (fromLocal_on_target i z).trans ((quotient_of i b).trans ?_)
  have hb : raw i b = algebraMap ℂ (chart i) a := by
    change OriginalSectorGlued.rawChartHom i 0 (originalPencilSmoothChartEquiv i
      (Ideal.Quotient.mk _ (C ((originalPencilSmoothCoefficientEquiv i).symm (MvPolynomial.C a))))) = _
    rw [originalPencilSmoothChartEquiv_coefficient, AlgEquiv.apply_symm_apply]
    exact (opIncPencilHom_coefficient i _ _ _ (MvPolynomial.C a)).trans (MvPolynomial.eval₂_C _ _ _)
  rw [hb]
  change embedding i 0 (Ideal.Quotient.mk _ (algebraMap ℂ (UniversalSectorFan.A 0) a)) = _
  rw [embedding_mk, UniversalSectorFan.embed_scalar]
  rfl

private def basisIndex : Fin 5 → Fin 6 := ![0, 1, 2, 4, 5]

private theorem basis_character (j : Fin 5) :
    character (basisIndex j) = Pi.single (M := fun _ : Fin 5 => ℤ) j 1 := by
  decide +revert

private theorem coordinate_image (i : Fin 10) (k : Fin 4) (hk : k ≠ 3) :
    toQuotient i (coordinate i k) =
      quotientLocal i (AddMonoidAlgebra.single (character k.castSucc.castSucc) 1) := by
  rw [OriginalSmoothLaurentReverse.quotient_coordinate_eq]
  fin_cases k
  · change quotientLocal i (UniversalSectorFan.commonAlg (MvPolynomial.X 0)) = _
    simp [UniversalSectorFan.commonAlg]
  · change quotientLocal i (UniversalSectorFan.commonAlg (MvPolynomial.X 1)) = _
    simp [UniversalSectorFan.commonAlg]
  · change quotientLocal i (UniversalSectorFan.commonAlg (MvPolynomial.X 2)) = _
    simp [UniversalSectorFan.commonAlg]
  · exact (hk rfl).elim

private theorem basis_image (i : Fin 10) (j : Fin 5) :
    fromLocal i (charValue i (basisIndex j)) =
      quotientLocal i (AddMonoidAlgebra.single (character (basisIndex j)) 1) := by
  obtain ⟨h0, h1, h2, h4, h5⟩ := basis_values i
  fin_cases j
  · change fromLocal i (charValue i 0) = _
    rw [h0, fromLocal_on_target]
    exact coordinate_image i 0 (by decide)
  · change fromLocal i (charValue i 1) = _
    rw [h1, fromLocal_on_target]
    exact coordinate_image i 1 (by decide)
  · change fromLocal i (charValue i 2) = _
    rw [h2, fromLocal_on_target]
    exact coordinate_image i 2 (by decide)
  · change fromLocal i (charValue i 4) = _
    rw [h4, fromLocal_on_target, OriginalSmoothLaurentReverse.quotient_root]
    rfl
  · change fromLocal i (charValue i 5) = _
    rw [h5, fromLocal_on_target, sparse_image]
    rfl

private theorem eval_back (i : Fin 10) : (fromLocal i).comp (eval i) = quotientLocal i := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro a
    change fromLocal i (eval i (AddMonoidAlgebra.single (0 : Lattice) a)) = _
    rw [eval_scalar, scalar_image]
  · intro m
    let g := ((fromLocal i).comp (eval i)).toMonoidHom.comp (AddMonoidAlgebra.of ℂ Lattice)
    let h := (quotientLocal i).toMonoidHom.comp (AddMonoidAlgebra.of ℂ Lattice)
    change g (.ofAdd m) = h (.ofAdd m)
    let G := g.toHomUnits
    let H := h.toHomUnits
    have hb (j : Fin 5) : G (.ofAdd (character (basisIndex j))) = H (.ofAdd (character (basisIndex j))) :=
      Units.ext (basis_image i j)
    have hm : Multiplicative.ofAdd m =
        ∏ j : Fin 5, (Multiplicative.ofAdd (character (basisIndex j))) ^ m j := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_prod, toAdd_zpow,
        toAdd_ofAdd, basis_character]
      exact pi_eq_sum_univ' m
    change (↑(G (.ofAdd m)) : Common) = ↑(H (.ofAdd m))
    apply congrArg (fun u : Commonˣ => (u : Common))
    rw [hm, map_prod, map_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [map_zpow, map_zpow, hb]

theorem fromLocal_toLocal (i : Fin 10) :
    (fromLocal i).comp (toLocal i) = RingHom.id Common := by
  have hsurj : Function.Surjective (quotientLocal i) :=
    Ideal.Quotient.mk_surjective.comp
      (OriginalSectorGraphEmbeddings.emptyRing.symm.surjective.comp (OriginalSectorSigned.toGlobal i).surjective)
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := hsurj x
  change fromLocal i (toLocal i (quotientLocal i p)) = quotientLocal i p
  have h := congrArg (fun f : K →+* Local i => f p) (toLocal_quotient i)
  change toLocal i (quotientLocal i p) = eval i p at h
  rw [h]
  exact congrArg (fun f : K →+* Common => f p) (eval_back i)

/-- The common Laurent chart is the original chart with its regular
denominator inverted. Both comparisons are the previously constructed maps. -/
def equiv (i : Fin 10) : Local i ≃+* Common :=
  RingEquiv.ofRingHom (fromLocal i) (toLocal i)
    (fromLocal_toLocal i) (OriginalSmoothLaurentReverse.toLocal_fromLocal i)

end OriginalSmoothLaurentIso
end
end E11Paper1
