module

public import E11Paper1.OriginalSmoothLaurentQuotient

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 35000

namespace OriginalSmoothLaurentReverse
open OriginalSmoothTargetDenominator (baseCoordinate coordinate root denominator)
open OriginalSmoothTargetLocalization (Local localMap)
open OriginalSectorGraphEmbeddings (Common embedding embedding_mk quotientLocal)

def raw (i : Fin 10) : OriginalPencilChartAlgebra i.succ →+* OriginalSectorGlued.ChartRing i 0 :=
  (OriginalSectorGlued.rawChartHom i 0).comp (originalPencilSmoothChartEquiv i).toRingHom

theorem raw_parameter (i : Fin 10) :
    raw i (originalPencilChartParameter i.succ) = (OriginalSectorGlued.root i 0)^2 := by
  change OriginalSectorGlued.rawChartHom i 0
    (originalPencilSmoothChartEquiv i (originalPencilChartParameter i.succ)) = _
  rw [originalPencilSmoothChartEquiv_parameter]
  exact opIncPencilHom_parameter i _ _ _

private theorem raw_coordinate (i : Fin 10) (k : Fin 4) :
    raw i (baseCoordinate i k) = OriginalSectorGlued.originalX i 0 k := by
  change OriginalSectorGlued.rawChartHom i 0 (originalPencilSmoothChartEquiv i (baseCoordinate i k)) = _
  rw [baseCoordinate, originalPencilSmoothChartEquiv_coefficient, AlgEquiv.apply_symm_apply]
  exact (opIncPencilHom_coefficient i _ _ _ (MvPolynomial.X k)).trans (MvPolynomial.eval₂_X _ _ _)

def toGraph (i : Fin 10) :
    OriginalFinalNormalizationCharts.ChartRing (some i) →+* OriginalSectorGlued.ChartRing i 0 :=
  AdjoinRoot.lift (raw i) (OriginalSectorGlued.root i 0)
    (by simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, raw_parameter, sub_self])

def toQuotient (i : Fin 10) : OriginalFinalNormalizationCharts.ChartRing (some i) →+* Common :=
  (embedding i 0).comp (toGraph i)

private theorem graph_root (i : Fin 10) : toGraph i (root i) = OriginalSectorGlued.root i 0 := by
  change toGraph i (quadraticRootParameterHom _ (originalPencilChartParameter i.succ) X) = _
  rw [quadraticRootParameterHom_X]
  exact AdjoinRoot.lift_root _

private theorem graph_coordinate (i : Fin 10) (k : Fin 4) :
    toGraph i (coordinate i k) = OriginalSectorGlued.originalX i 0 k := by
  change toGraph i (AdjoinRoot.of (X ^ 2 - C (originalPencilChartParameter i.succ)) (baseCoordinate i k)) = _
  exact (AdjoinRoot.lift_of _).trans (raw_coordinate i k)

private theorem laurent_unit (i : Fin 10) (v : Fin 6) :
    IsUnit (quotientLocal i (AddMonoidAlgebra.single (UniversalSectorFan.character v) 1)) := by
  apply IsUnit.map (quotientLocal i)
  let m := UniversalSectorFan.character v
  refine ⟨⟨AddMonoidAlgebra.single m 1, AddMonoidAlgebra.single (-m) 1, ?_, ?_⟩, rfl⟩
  · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
    rfl
  · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    rfl

theorem quotient_root (i : Fin 10) :
    toQuotient i (root i) = quotientLocal i (AddMonoidAlgebra.single (UniversalSectorFan.character 4) 1) := by
  change embedding i 0 (toGraph i (root i)) = _
  rw [graph_root, OriginalSectorGlued.root, embedding_mk, UniversalSectorFan.embed_character]

theorem quotient_coordinate_eq (i : Fin 10) (k : Fin 4) :
    toQuotient i (coordinate i k) =
      quotientLocal i (UniversalSectorFan.commonAlg (OriginalSectorGlued.ambientCoordinates k)) := by
  change embedding i 0 (toGraph i (coordinate i k)) = _
  rw [graph_coordinate, OriginalSectorGlued.originalX, embedding_mk,
    ← OriginalSectorGlued.ambient_coordinates]
  exact congrArg (quotientLocal i)
    (RingHom.congr_fun (UniversalSectorFan.ambientHom_common 0) (OriginalSectorGlued.ambientCoordinates k))

private theorem common_coordinate (k : Fin 4) :
    UniversalSectorFan.commonAlg (OriginalSectorGlued.ambientCoordinates k) =
      if k = 3 then -AddMonoidAlgebra.single (UniversalSectorFan.character 3) 1
      else AddMonoidAlgebra.single (UniversalSectorFan.character k.castSucc.castSucc) 1 := by
  fin_cases k
  · change UniversalSectorFan.commonAlg (MvPolynomial.X 0) = _
    simp [UniversalSectorFan.commonAlg]
  · change UniversalSectorFan.commonAlg (MvPolynomial.X 1) = _
    simp [UniversalSectorFan.commonAlg]
  · change UniversalSectorFan.commonAlg (MvPolynomial.X 2) = _
    simp [UniversalSectorFan.commonAlg]
  · change UniversalSectorFan.commonAlg (-MvPolynomial.X 3) = _
    simp [UniversalSectorFan.commonAlg]

theorem quotient_coordinate (i : Fin 10) (k : Fin 4) :
    IsUnit (toQuotient i (coordinate i k)) := by
  rw [quotient_coordinate_eq, common_coordinate]
  split
  · rw [map_neg]
    exact (laurent_unit i 3).neg
  · exact laurent_unit i k.castSucc.castSucc

theorem denominator_unit (i : Fin 10) : IsUnit (toQuotient i (denominator i)) := by
  rw [denominator, map_mul, map_prod, quotient_root]
  exact (laurent_unit i 4).mul (IsUnit.prod_univ_iff.mpr (quotient_coordinate i))

/-- The reverse map out of the actual principal localization. -/
def fromLocal (i : Fin 10) : Local i →+* Common :=
  IsLocalization.Away.lift (denominator i) (denominator_unit i)

theorem fromLocal_on_target (i : Fin 10)
    (x : OriginalFinalNormalizationCharts.ChartRing (some i)) :
    fromLocal i (localMap i x) = toQuotient i x := by
  exact IsLocalization.Away.lift_eq (S := Local i) (denominator i) (denominator_unit i) x

open OriginalSmoothLaurentQuotient (toLocal toLocal_quotient)
open OriginalSmoothLaurentEvaluation (eval charValue basis_values signed_coordinate)

private theorem toLocal_eval (i : Fin 10) (p : UniversalSectorFan.K) :
    toLocal i (quotientLocal i p) = eval i p :=
  congrArg (fun f : UniversalSectorFan.K →+* Local i => f p) (toLocal_quotient i)

theorem roundTrip_root (i : Fin 10) :
    toLocal i (fromLocal i (localMap i (root i))) = localMap i (root i) := by
  rw [fromLocal_on_target, quotient_root]
  rw [toLocal_eval i (AddMonoidAlgebra.single (UniversalSectorFan.character 4) 1)]
  exact (basis_values i).2.2.2.1

theorem roundTrip_coordinate (i : Fin 10) (k : Fin 4) :
    toLocal i (fromLocal i (localMap i (coordinate i k))) = localMap i (coordinate i k) := by
  rw [fromLocal_on_target, quotient_coordinate_eq]
  rw [toLocal_eval i (UniversalSectorFan.commonAlg (OriginalSectorGlued.ambientCoordinates k)),
    common_coordinate]
  obtain ⟨h0, h1, h2, _, _⟩ := basis_values i
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · change eval i (-AddMonoidAlgebra.single (UniversalSectorFan.character 3) 1) = _
    rw [map_neg]
    exact (congrArg Neg.neg (signed_coordinate i)).trans (neg_neg _)


private def constant (i : Fin 10) (a : ℂ) : OriginalPencilChartAlgebra i.succ :=
  Ideal.Quotient.mk _ (C ((originalPencilSmoothCoefficientEquiv i).symm (MvPolynomial.C a)))

private theorem raw_constant (i : Fin 10) (a : ℂ) :
    raw i (constant i a) = algebraMap ℂ (OriginalSectorGlued.ChartRing i 0) a := by
  change OriginalSectorGlued.rawChartHom i 0 (originalPencilSmoothChartEquiv i (constant i a)) = _
  rw [constant, originalPencilSmoothChartEquiv_coefficient, AlgEquiv.apply_symm_apply]
  exact (opIncPencilHom_coefficient i _ _ _ (MvPolynomial.C a)).trans (MvPolynomial.eval₂_C _ _ _)

private theorem roundTrip_constant (i : Fin 10) (a : ℂ) :
    toLocal i (fromLocal i (localMap i (AdjoinRoot.of _ (constant i a)))) =
      localMap i (AdjoinRoot.of _ (constant i a)) := by
  let z : OriginalFinalNormalizationCharts.ChartRing (some i) :=
    AdjoinRoot.of (X ^ 2 - C (originalPencilChartParameter i.succ)) (constant i a)
  refine (congrArg (toLocal i) (fromLocal_on_target i z)).trans ?_
  have h : toQuotient i (AdjoinRoot.of _ (constant i a)) =
      quotientLocal i (AddMonoidAlgebra.single (0 : UniversalSectorFan.Lattice) a) := by
    change embedding i 0 (toGraph i (AdjoinRoot.of _ (constant i a))) = _
    have he : toGraph i (AdjoinRoot.of _ (constant i a)) =
        algebraMap ℂ (OriginalSectorGlued.ChartRing i 0) a :=
      (AdjoinRoot.lift_of _).trans (raw_constant i a)
    rw [he]
    change embedding i 0 (Ideal.Quotient.mk _ (algebraMap ℂ (UniversalSectorFan.A 0) a)) = _
    rw [embedding_mk, UniversalSectorFan.embed_scalar]
    rfl
  rw [h, toLocal_eval]
  unfold OriginalSmoothLaurentEvaluation.eval
  rw [AddMonoidAlgebra.liftNCRingHom_single,
    show Multiplicative.ofAdd (0 : UniversalSectorFan.Lattice) = 1 from rfl, map_one, mul_one]
  rfl

/-- The composite back to the principal localization is the identity on the
whole localization. Coordinates, scalars and the adjoined root generate it. -/
theorem toLocal_fromLocal (i : Fin 10) :
    (toLocal i).comp (fromLocal i) = RingHom.id (Local i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator i))
  let f := ((toLocal i).comp (fromLocal i)).comp (localMap i)
  change f = localMap i
  apply AdjoinRoot.ringHom_ext
  · let q := originalPencilChartParameter i.succ
    let of := AdjoinRoot.of (X ^ 2 - C q)
    let e := (originalPencilSmoothChartEquiv i).symm
    have he : ((f.comp of).comp e.toRingHom) = ((localMap i).comp of).comp e.toRingHom := by
      apply opIncSmoothChart_hom_ext
      · intro a
        have h : e (Ideal.Quotient.mk _ (C (MvPolynomial.C a))) = constant i a := by
          apply (originalPencilSmoothChartEquiv i).injective
          rw [AlgEquiv.apply_symm_apply, constant, originalPencilSmoothChartEquiv_coefficient,
            AlgEquiv.apply_symm_apply]
        simp only [RingHom.comp_apply]
        change f (of (e (Ideal.Quotient.mk _ (C (MvPolynomial.C a))))) =
          localMap i (of (e (Ideal.Quotient.mk _ (C (MvPolynomial.C a)))))
        rw [h]
        exact roundTrip_constant i a
      · intro k
        have h : e (Ideal.Quotient.mk _ (C (MvPolynomial.X k))) = baseCoordinate i k := by
          apply (originalPencilSmoothChartEquiv i).injective
          rw [AlgEquiv.apply_symm_apply, baseCoordinate, originalPencilSmoothChartEquiv_coefficient,
            AlgEquiv.apply_symm_apply]
        simp only [RingHom.comp_apply]
        change f (of (e (Ideal.Quotient.mk _ (C (MvPolynomial.X k))))) =
          localMap i (of (e (Ideal.Quotient.mk _ (C (MvPolynomial.X k)))))
        rw [h]
        exact roundTrip_coordinate i k
      · have ht : e (Ideal.Quotient.mk _ X) = q := by
          apply (originalPencilSmoothChartEquiv i).injective
          rw [AlgEquiv.apply_symm_apply, originalPencilSmoothChartEquiv_parameter]
        simp only [RingHom.comp_apply]
        change f (of (e (Ideal.Quotient.mk _ X))) = localMap i (of (e (Ideal.Quotient.mk _ X)))
        rw [ht]
        have hs : of q = (root i)^2 := by
          change AdjoinRoot.of (X ^ 2 - C q) q =
            (quadraticRootParameterHom _ q X)^2
          rw [quadraticRootParameterHom_X]
          exact (quadraticEquation_root_sq q).symm
        calc
          _ = f (root i ^ 2) := congrArg f hs
          _ = f (root i) ^ 2 := map_pow f _ _
          _ = localMap i (root i) ^ 2 := congrArg (fun z : Local i => z ^ 2) (roundTrip_root i)
          _ = localMap i (root i ^ 2) := (map_pow (localMap i) _ _).symm
          _ = _ := congrArg (localMap i) hs.symm
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact congrArg (fun u : OriginalPencilSmoothChartAlgebra i →+* Local i => u y) he
  · have hs : root i = AdjoinRoot.root (X ^ 2 - C (originalPencilChartParameter i.succ)) :=
      quadraticRootParameterHom_X _ _
    rw [← hs]
    exact roundTrip_root i

end OriginalSmoothLaurentReverse
end
end E11Paper1
