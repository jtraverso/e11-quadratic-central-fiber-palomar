module

public import E11Paper1.OriginalSectorGraphCoordinates

@[expose] public section

/-! Identification of every canonical graph chart with the EXACT frozen
S/P/Q/R hypersurface. The S-chart change of free coordinate is an isomorphism
also at k=0. Original coordinates and the SAME s are retained. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorGraph

def P (i : Fin 10) (c : Fin 15) : HypAmbient :=
  opIncSparse i (OriginalSectorCharts.coordinates (oldIndex c))
def graphPolynomial (i : Fin 10) (c : Fin 15) : HypAmbient :=
  UniversalSectorFan.coefficientEquiv c (OriginalSectorGlued.graphEquation i c)

theorem oldEquation_rule (i : Fin 10) (c : Fin 15) :
    OriginalSectorCharts.relation i (oldIndex c) =
      if c.val < 8 then PolynomialGraphSwap.oldEquation (P i c) (toricDenominator c)
      else P i c - bPolynomial c := by
  fin_cases c <;> rfl

theorem graphPolynomial_eq (i : Fin 10) (c : Fin 15) :
    graphPolynomial i c = bPolynomial c - substitution c (P i c) := by
  rw [graphPolynomial, OriginalSectorGlued.graphEquation_eq, map_sub, coefficient_B]
  have h := opIncSparse_map i (UniversalSectorFan.coefficientEquiv c).toAlgHom
    (UniversalSectorFan.originalCoordinates c)
  have h' : UniversalSectorFan.coefficientEquiv c
      (opIncSparse i (UniversalSectorFan.originalCoordinates c)) =
        opIncSparse i (fun k => UniversalSectorFan.coefficientEquiv c
          (UniversalSectorFan.originalCoordinates c k)) := h
  rw [h']
  have he : (fun k => UniversalSectorFan.coefficientEquiv c (UniversalSectorFan.originalCoordinates c k)) =
      (fun k => substitution c (OriginalSectorCharts.coordinates (oldIndex c) k)) :=
    funext (coefficient_original c)
  rw [he]
  exact congrArg (fun f => bPolynomial c - f)
    (opIncSparse_map i (substitution c) (OriginalSectorCharts.coordinates (oldIndex c))).symm

theorem graphPolynomial_sparse (i : Fin 10) (c : Fin 15) (hc : c.val < 8) :
    graphPolynomial i c = PolynomialGraphSwap.newEquation (P i c) (toricDenominator c) := by
  rw [graphPolynomial_eq, bPolynomial, if_pos hc, substitution, if_pos hc]
  rfl

theorem graphPolynomial_other (i : Fin 10) (c : Fin 15) (hc : ¬ c.val < 8) :
    graphPolynomial i c = -OriginalSectorCharts.relation i (oldIndex c) := by
  rw [graphPolynomial_eq, oldEquation_rule, if_neg hc, substitution, if_neg hc, AlgHom.id_apply]
  ring

def coefficientQuotient (i : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.ChartRing i c ≃ₐ[ℂ] HypChartRing (graphPolynomial i c) :=
  Ideal.quotientEquivAlg _ _ (UniversalSectorFan.coefficientEquiv c) (by
    rw [Ideal.map_span]
    simp only [Set.image_singleton]
    rfl)

theorem coefficientQuotient_mk (i : Fin 10) (c : Fin 15) (f : UniversalSectorFan.A c) :
    coefficientQuotient i c (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) f) =
      Ideal.Quotient.mk (Ideal.span {graphPolynomial i c}) (UniversalSectorFan.coefficientEquiv c f) := rfl

def hypCongr {F G : HypAmbient} (h : F = G) : HypChartRing F ≃ₐ[ℂ] HypChartRing G :=
  Ideal.quotientEquivAlgOfEq ℂ (congrArg (fun f => Ideal.span {f}) h)

theorem hypCongr_mk {F G : HypAmbient} (h : F = G) (f : HypAmbient) :
    hypCongr h (Ideal.Quotient.mk (Ideal.span {F}) f) = Ideal.Quotient.mk (Ideal.span {G}) f := rfl

def quotientCongr {I J : Ideal HypAmbient} (h : I = J) :
    (HypAmbient ⧸ I) ≃ₐ[ℂ] (HypAmbient ⧸ J) := Ideal.quotientEquivAlgOfEq ℂ h

theorem quotientCongr_mk {I J : Ideal HypAmbient} (h : I = J) (f : HypAmbient) :
    quotientCongr h (Ideal.Quotient.mk I f) = Ideal.Quotient.mk J f := rfl

def ringIso (i : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.ChartRing i c ≃ₐ[ℂ] OriginalSectorCharts.Ring i (oldIndex c) := by
  classical
  by_cases hc : c.val < 8
  · have hf : OriginalSectorCharts.relation i (oldIndex c) =
        PolynomialGraphSwap.oldEquation (P i c) (toricDenominator c) := by
      simpa only [if_pos hc] using oldEquation_rule i c
    exact (coefficientQuotient i c).trans ((hypCongr (graphPolynomial_sparse i c hc)).trans
      ((PolynomialGraphSwap.equiv (P i c) (toricDenominator c) (denominator_free c)).symm.trans
        (hypCongr hf.symm)))
  · exact (coefficientQuotient i c).trans ((hypCongr (graphPolynomial_other i c hc)).trans
      (quotientCongr (Ideal.span_singleton_neg (OriginalSectorCharts.relation i (oldIndex c)))))

theorem ringIso_mk (i : Fin 10) (c : Fin 15) (f : UniversalSectorFan.A c) :
    ringIso i c (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) f) =
      if c.val < 8 then Ideal.Quotient.mk (Ideal.span {OriginalSectorCharts.relation i (oldIndex c)})
        (PolynomialGraphSwap.subst (P i c) (UniversalSectorFan.coefficientEquiv c f))
      else Ideal.Quotient.mk (Ideal.span {OriginalSectorCharts.relation i (oldIndex c)}) (UniversalSectorFan.coefficientEquiv c f) := by
  classical
  by_cases hc : c.val < 8
  · rw [if_pos hc]
    delta ringIso
    rw [dif_pos hc]
    simp only [AlgEquiv.trans_apply, coefficientQuotient_mk, hypCongr_mk,
      PolynomialGraphSwap.equiv_symm_mk]
  · rw [if_neg hc]
    delta ringIso
    rw [dif_neg hc]
    simp only [AlgEquiv.trans_apply]
    rw [coefficientQuotient_mk, hypCongr_mk]
    have hdone := quotientCongr_mk
      (I := Ideal.span {-OriginalSectorCharts.relation i (oldIndex c)})
      (J := Ideal.span {OriginalSectorCharts.relation i (oldIndex c)})
      (Ideal.span_singleton_neg (OriginalSectorCharts.relation i (oldIndex c)))
      (UniversalSectorFan.coefficientEquiv c f)
    exact hdone

theorem ringIso_generator (i : Fin 10) (c : Fin 15) (v : Fin 5) :
    ringIso i c (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) (universalFunction c v)) =
      Ideal.Quotient.mk (Ideal.span {OriginalSectorCharts.relation i (oldIndex c)}) (oldFunction c v) := by
  rw [ringIso_mk, coefficient_generator]
  split_ifs with hc
  · have hf : OriginalSectorCharts.relation i (oldIndex c) =
        PolynomialGraphSwap.oldEquation (P i c) (toricDenominator c) := by
      simpa only [if_pos hc] using oldEquation_rule i c
    have hh := AlgHom.congr_fun
      (PolynomialGraphSwap.compose_old (P i c) (toricDenominator c) (denominator_free c)) (oldFunction c v)
    change Ideal.Quotient.mk (Ideal.span {(PolynomialGraphSwap.oldEquation (P i c)
      (toricDenominator c))}) (PolynomialGraphSwap.subst (P i c)
        (PolynomialGraphSwap.subst (X 0 * toricDenominator c) (oldFunction c v))) =
      Ideal.Quotient.mk _ (oldFunction c v) at hh
    have hh' := congrArg (hypCongr hf.symm) hh
    rw [hypCongr_mk, hypCongr_mk] at hh'
    simpa only [substitution, if_pos hc] using hh'
  · simp only [substitution, if_neg hc, AlgHom.id_apply]

theorem ringIso_originalX (i : Fin 10) (c : Fin 15) (k : Fin 4) :
    ringIso i c (OriginalSectorGlued.originalX i c k) = OriginalSectorCharts.x i (oldIndex c) k := by
  fin_cases k
  · exact ringIso_generator i c 0
  · exact ringIso_generator i c 1
  · exact ringIso_generator i c 2
  · exact ringIso_generator i c 3

theorem ringIso_root (i : Fin 10) (c : Fin 15) :
    ringIso i c (OriginalSectorGlued.root i c) = OriginalSectorCharts.s i (oldIndex c) :=
  ringIso_generator i c 4

theorem ringIso_pencil (i : Fin 10) (c : Fin 15) :
    (ringIso i c).toRingHom.comp (OriginalSectorGlued.rawChartHom i c) =
      OriginalSectorCharts.rawPencilHom i (oldIndex c) := by
  apply opIncSmoothChart_hom_ext i
  · intro a
    simp only [RingHom.comp_apply, OriginalSectorGlued.rawChartHom, OriginalSectorCharts.rawPencilHom,
      opIncPencilHom_coefficient, MvPolynomial.eval₂_C]
    exact (ringIso i c).commutes a
  · intro k
    simp only [RingHom.comp_apply, OriginalSectorGlued.rawChartHom, OriginalSectorCharts.rawPencilHom,
      opIncPencilHom_coefficient, MvPolynomial.eval₂_X]
    exact ringIso_originalX i c k
  · simp only [RingHom.comp_apply, OriginalSectorGlued.rawChartHom, OriginalSectorCharts.rawPencilHom,
      opIncPencilHom_parameter, map_pow]
    change (ringIso i c (OriginalSectorGlued.root i c))^2 =
      (OriginalSectorCharts.s i (oldIndex c))^2
    rw [ringIso_root]

end OriginalSectorGraph
end
end E11Paper1
