module

public import E11Paper1.OriginalSectorGraphSmoothness
public import E11Paper1.OriginalFinalGlobalSmoothness

@[expose] public section

namespace E11Paper1
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace OriginalSectorCentralFiber
open UniversalSectorFan

/-- Changing the sign makes the constant coefficient equal to one. -/
def F (i : Fin 10) (c : Fin 15) : HypAmbient :=
  -OriginalSectorGraphSmoothness.equation i c

private theorem char_constantCoeff (c : Fin 15) (v : Fin 6) :
    constantCoeff (positiveCoefficientEquiv c (charMonomial c v)) = 0 := by
  let m : Cone c := ⟨character v, fun r hr => by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hr
    exact character_nonnegative c v l⟩
  have hn : m ≠ 0 := by
    intro h
    exact (by decide : ∀ v : Fin 6, character v ≠ 0) v
      (congrArg (fun x : Cone c => x.val) h)
  change constantCoeff (positiveCoefficientEquiv c (AddMonoidAlgebra.single m 1)) = 0
  rw [positiveCoefficientEquiv_single, constantCoeff_monomial,
    if_neg (fun h => hn ((exponentEquiv c).injective (h.trans (map_zero _).symm)))]

theorem constantCoeff_eq_one (i : Fin 10) (c : Fin 15) : constantCoeff (F i c) = 1 := by
  let f := positiveCoefficientEquiv c
  have he : (constantCoeff : HypAmbient →+* ℂ).comp
      (f.toRingEquiv.toRingHom.comp (aeval (originalCoordinates c)).toRingHom) =
        (constantCoeff : MvPolynomial (Fin 4) ℂ →+* ℂ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change constantCoeff (f (aeval (originalCoordinates c) (C a))) = constantCoeff (C a)
      rw [aeval_C, f.commutes, MvPolynomial.algebraMap_eq, constantCoeff_C, constantCoeff_C]
    · intro j
      change constantCoeff (f (aeval (originalCoordinates c) (X j))) = constantCoeff (X j)
      rw [aeval_X, constantCoeff_X]
      fin_cases j
      · exact char_constantCoeff c 0
      · exact char_constantCoeff c 1
      · exact char_constantCoeff c 2
      · change constantCoeff (f (-charMonomial c 3)) = 0
        rw [map_neg, map_neg, show constantCoeff (f (charMonomial c 3)) = 0 from char_constantCoeff c 3, neg_zero]
  have hb := RingHom.congr_fun he (originalPencilSmoothSparsePolynomial i)
  change constantCoeff (positiveCoefficientEquiv c (opIncSparse i (originalCoordinates c))) = _ at hb
  rw [F, map_neg, OriginalSectorGraphSmoothness.equation, OriginalSectorGlued.graphEquation_eq,
    map_sub, map_sub, char_constantCoeff c 5, hb,
    originalPencilSmoothSparsePolynomial_origin]
  ring

/-- Every point of every coordinate stratum has a nonzero tangential
Jacobian entry, even when any of the five coordinates vanish. -/
theorem tangential_jacobian {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (i : Fin 10) (c : Fin 15) (u : Fin 5 → D) (hu : aeval u (F i c) = 0) :
    ∃ l, u l ≠ 0 ∧ aeval u (pderiv l (F i c)) ≠ 0 := by
  have he : aeval u (OriginalSectorGraphSmoothness.equation i c) = 0 := by
    simpa only [F, map_neg, neg_eq_zero] using hu
  obtain ⟨l, hl⟩ := OriginalSectorGraphSmoothness.logarithmic_jacobian_nonvanishing i c u he
  refine ⟨l, ?_, ?_⟩
  · intro hz
    exact hl (by rw [hz, zero_mul])
  · intro hz
    have hz' : aeval u (pderiv l (OriginalSectorGraphSmoothness.equation i c)) = 0 := by
      simpa only [F, map_neg, neg_eq_zero] using hz
    exact hl (by rw [hz', mul_zero])

private theorem stratum_polynomial_smooth (i : Fin 10) (c : Fin 15) (T : Finset (Fin 5)) :
    Algebra.Smooth ℂ (HypAmbient ⧸ (Ideal.span {F i c} ⊔ Ideal.span (X '' (T : Set (Fin 5))))) := by
  let vs : Fin T.card → Fin 5 := fun j => (T.equivFin.symm j : Fin 5)
  have hinj : Function.Injective vs := fun a b h => T.equivFin.symm.injective (Subtype.ext h)
  let rel : Fin (T.card + 1) → HypAmbient := Fin.cons (F i c) (fun j => X (vs j))
  have hs : Algebra.Smooth ℂ (JacobianQuotient rel) := by
    refine jacobianQuotient_smooth_of_cover rel
      (fun k : {k : Fin 5 // ∀ j, vs j ≠ k} => (Fin.cons k.1 vs : Fin (T.card + 1) → Fin 5))
      (fun k => Fin.cons_injective_iff.mpr ⟨by rintro ⟨j, hj⟩; exact k.2 j hj, hinj⟩) ?_
    intro D _ _ _ u hrel
    obtain ⟨k, hk, hder⟩ := tangential_jacobian i c u (by simpa only [rel, Fin.cons_zero] using hrel 0)
    have havoid (j : Fin T.card) : vs j ≠ k := by
      intro he
      apply hk
      have h := hrel j.succ
      simpa only [rel, Fin.cons_succ, aeval_X, he] using h
    exact ⟨⟨k, havoid⟩, by simpa only [rel, jacobianMinor_cons_vars _ _ _ havoid hinj] using hder⟩
  have hrange : Set.range vs = (T : Set (Fin 5)) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (T.equivFin.symm j).2
    · intro hx
      exact ⟨T.equivFin ⟨x, hx⟩, by simp [vs]⟩
  have heq : Ideal.span (Set.range rel) = Ideal.span {F i c} ⊔ Ideal.span (X '' (T : Set (Fin 5))) := by
    dsimp only [rel]
    rw [hyp_span_range_cons, hrange]
  exact Algebra.Smooth.of_equiv (Ideal.quotientEquivAlgOfEq ℂ heq)

theorem stratum_smooth (i : Fin 10) (c : Fin 15) (T : Finset (Fin 5)) :
    Algebra.Smooth ℂ (HypChartRing (F i c) ⧸
      Ideal.span ((fun k => (hypX k : HypChartRing (F i c))) '' (T : Set (Fin 5)))) := by
  rw [hypChart_map_span]
  letI := stratum_polynomial_smooth i c T
  exact Algebra.Smooth.of_equiv (DoubleQuot.quotQuotEquivQuotSupₐ ℂ
    (Ideal.span {F i c}) (Ideal.span (X '' (T : Set (Fin 5))))).symm

def depth (c : Fin 15) (l : Fin 5) : ℕ :=
  (UniversalSectorFan.pair (ray c l) (character 4)).toNat

private theorem depth_le_one (c : Fin 15) (l : Fin 5) : depth c l ≤ 1 :=
  (by decide +kernel : ∀ c l, depth c l ≤ 1) c l

/-- The rays with positive exponent in the actual root. -/
def active (c : Fin 15) : Finset (Fin 5) := Finset.univ.filter (fun l => depth c l = 1)

def chartIso (i : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.ChartRing i c ≃ₐ[ℂ] HypChartRing (F i c) :=
  Ideal.quotientEquivAlg (Ideal.span {OriginalSectorGlued.graphEquation i c})
    (Ideal.span {F i c}) (positiveCoefficientEquiv c) (by
      rw [Ideal.map_span, Set.image_singleton, F, Ideal.span_singleton_neg]
      rfl)

theorem chartIso_root (i : Fin 10) (c : Fin 15) :
    chartIso i c (OriginalSectorGlued.root i c) =
      ∏ l ∈ active c, (hypX l : HypChartRing (F i c)) := by
  rw [OriginalSectorGlued.root, chartIso, Ideal.quotientEquivAlg_mk]
  change Ideal.Quotient.mk _ (positiveCoefficientEquiv c (charMonomial c 4)) = _
  rw [positiveCoefficientEquiv_character, polyMonomial, map_prod, active, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro l _
  change (hypX l : HypChartRing (F i c)) ^ depth c l =
    if depth c l = 1 then hypX l else 1
  have h := depth_le_one c l
  by_cases hl : depth c l = 1
  · simp [hl]
  · have hz : depth c l = 0 := by omega
    simp [hz]

private theorem span_product (G : HypAmbient) (hG : constantCoeff G = 1) (T : Finset (Fin 5)) :
    T.inf (fun l => Ideal.span {(hypX l : HypChartRing G)}) =
      Ideal.span {∏ l ∈ T, (hypX l : HypChartRing G)} := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert k T hk ih =>
    rw [Finset.inf_insert, Finset.prod_insert hk, ih]
    apply span_inf_span_of_nzd
    intro y hy
    simp only [← ih, Finset.inf_eq_iInf, Ideal.mem_iInf] at hy ⊢
    intro l hl
    exact hyp_nzd_single G hG k l (fun he => hk (he.symm ▸ hl)) _ (hy l hl)

theorem root_isRadical (i : Fin 10) (c : Fin 15) :
    (Ideal.span {chartIso i c (OriginalSectorGlued.root i c)}).IsRadical := by
  rw [chartIso_root, ← span_product _ (constantCoeff_eq_one i c), Finset.inf_eq_iInf]
  apply Ideal.isRadical_iInf
  intro l
  apply Ideal.isRadical_iInf
  intro _
  have h := stratum_smooth i c {l}
  rw [← hyp_span_single] at h
  let D := HypChartRing (F i c) ⧸ Ideal.span {(hypX l : HypChartRing (F i c))}
  letI : Algebra.Smooth ℂ D := h
  have hr : IsReduced D := isReduced_of_smooth D
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr hr

theorem chart_fiber_reduced (i : Fin 10) (c : Fin 15) :
    IsReduced (OriginalSectorGlued.ChartRing i c ⧸ Ideal.span {OriginalSectorGlued.root i c}) := by
  let e := chartIso i c
  let f := Ideal.quotientEquivAlg (Ideal.span {OriginalSectorGlued.root i c})
    (Ideal.span {e (OriginalSectorGlued.root i c)}) e (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  letI := (Ideal.isRadical_iff_quotient_reduced _).mp (root_isRadical i c)
  exact isReduced_of_injective f f.injective

/-- At every prime, the active rays satisfy strict normal crossings in
the whole generic chart. -/
theorem chart_strict_snc (i : Fin 10) (c : Fin 15) (p : Ideal (HypChartRing (F i c))) [p.IsPrime] :
    IsStrictNormalCrossingsAt (active c) (fun k => hypX k) p := by
  refine isStrictNormalCrossingsAt_of_smooth (algebraMap ℂ _)
    (RingHom.smooth_algebraMap.mpr ?_) _ _ ?_ ?_ p
  · haveI := OriginalSectorGraphSmoothness.polynomial_quotient_smooth i c
    exact Algebra.Smooth.of_equiv (Ideal.quotientEquivAlgOfEq ℂ (Ideal.span_singleton_neg _).symm)
  · intro S hS q _ _
    have hs := stratum_smooth i c S
    have he := hyp_labels_sup (F i c) (active c) (fun k => hypX k) id (fun _ _ => rfl) S hS
    rw [Finset.image_id] at he
    rw [← he] at hs
    exact RingHom.smooth_algebraMap.mpr hs
  · intro S hS q _ hq
    exact hyp_labels_dimDrop (F i c) (constantCoeff_eq_one i c) (active c) (fun k => hypX k)
      id (fun _ _ _ _ h => h) (fun _ _ => rfl) S hS q hq

end OriginalSectorCentralFiber
end
end E11Paper1
