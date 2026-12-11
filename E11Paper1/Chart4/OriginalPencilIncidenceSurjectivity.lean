module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1Gate

@[expose] public section

/-! Every scheme point of the ACTUAL original chart 1 lifts to the first
incidence modification. Residue fields, not just complex closed points.
This is a coverage bridge; it does not glue the other original charts. -/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000

/-- Rank-one incidence lift, including the zero matrix. -/
theorem pencil_incidence_field_lift {K : Type} [Field K] (x b m t : K)
    (heq : x * m + t * b = 0) :
    ∃ side : BZeroIncidenceSide, ∃ h : K,
      match side with
      | .x0 => b - x * h = 0 ∧ m + t * h = 0
      | .sparse => x - b * h = 0 ∧ h * m + t = 0 := by
  by_cases hx : x = 0
  · by_cases hb : b = 0
    · by_cases ht : t = 0
      · exact ⟨.sparse, 0, by simp [hx, ht]⟩
      · refine ⟨.x0, -m / t, ?_, ?_⟩
        · simp [hx, hb]
        · field_simp
          ring
    · have ht : t = 0 :=
        (mul_eq_zero.mp (by simpa [hx] using heq)).resolve_right hb
      exact ⟨.sparse, 0, by simp [hx, ht]⟩
  · refine ⟨.x0, b / x, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination heq

/-- Every field-valued point of the actual original polynomial quotient
lifts through one of the two FIXED incidence chart homomorphisms. -/
theorem bZeroIncidence_field_point_lift {K : Type} [Field K] [Algebra ℂ K]
    (π : OriginalPencilSmoothChartAlgebra 3 →ₐ[ℂ] K) :
    ∃ side, ∃ ρ : BZeroIncidenceChartRing side →ₐ[ℂ] K,
      ρ.toRingHom.comp (bZeroIncidenceChartPencilHom side) = π.toRingHom := by
  let J := Ideal.span {(rawAffinePencilPolynomial
    (∏ k : Fin 4, (X k : MvPolynomial (Fin 4) ℂ))
    (originalPencilSmoothSparsePolynomial 3))}
  let x : Fin 4 → K := fun i => π (Ideal.Quotient.mk J (Polynomial.C (X i)))
  let t := π (Ideal.Quotient.mk J Polynomial.X)
  let σ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] K :=
    π.comp ((Ideal.Quotient.mkₐ ℂ J).comp Polynomial.CAlgHom)
  have hσ : σ = aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (Ideal.Quotient.mk J (Polynomial.C (X i))) = (aeval x) (X i)
    rw [aeval_X]
  have hc (f : MvPolynomial (Fin 4) ℂ) :
      π (Ideal.Quotient.mk J (Polynomial.C f)) = aeval x f := by
    change σ f = _
    rw [hσ]
  have heq : x 0 * (x 1 * x 2 * x 3) + t * bZeroIncidenceSparse x = 0 := by
    have hz : π (Ideal.Quotient.mk J (rawAffinePencilPolynomial
        (∏ k : Fin 4, (X k : MvPolynomial (Fin 4) ℂ))
        (originalPencilSmoothSparsePolynomial 3))) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
    simp only [rawAffinePencilPolynomial, map_add, map_mul] at hz
    rw [hc, hc] at hz
    simpa [Fin.prod_univ_four, bZeroIncidenceSparse, MvPolynomial.aeval_def, mul_assoc, t] using hz
  obtain ⟨side, h, hh⟩ := pencil_incidence_field_lift (x 0)
    (bZeroIncidenceSparse x) (x 1 * x 2 * x 3) t heq
  let d : Fin 6 → K := ![x 0, x 1, x 2, x 3, t, h]
  have hB : aeval d bZeroIncidenceAmbientSparse = bZeroIncidenceSparse x := by
    simp [bZeroIncidenceAmbientSparse, bZeroIncidenceSparse_explicit,
      bZeroIncidenceAmbientCoordinates, d]
  have hd : ∀ j, aeval d (bZeroIncidenceRelations side j) = 0 := by
    intro j
    cases side <;> fin_cases j
    · simpa [bZeroIncidenceRelations, hB, d] using hh.1
    · simpa [bZeroIncidenceRelations, d, mul_assoc] using hh.2
    · simpa [bZeroIncidenceRelations, hB, d] using hh.1
    · simpa [bZeroIncidenceRelations, d, mul_assoc] using hh.2
  let ρ : BZeroIncidenceChartRing side →ₐ[ℂ] K :=
    chartQuotLift (bZeroIncidenceRelations side) d hd
  have hρx (i : Fin 4) : ρ (bZeroIncidenceChartCoordinates side i) = x i := by
    change chartQuotLift (bZeroIncidenceRelations side) d hd
      (Ideal.Quotient.mk _ (bZeroIncidenceAmbientCoordinates i)) = x i
    rw [chartQuotLift_mk]
    fin_cases i <;> simp [bZeroIncidenceAmbientCoordinates, d]
  have hρeval : ρ.comp (aeval (bZeroIncidenceChartCoordinates side)) = aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hρx]
  refine ⟨side, ρ, ?_⟩
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro f
    change ρ (bZeroIncidenceChartPencilHom side (Ideal.Quotient.mk J (Polynomial.C f))) =
      π (Ideal.Quotient.mk J (Polynomial.C f))
    rw [bZeroIncidenceChartPencilHom_coefficient, hc]
    change (ρ.comp (aeval (bZeroIncidenceChartCoordinates side))) f = _
    rw [hρeval]
  · change ρ (bZeroIncidenceChartPencilHom side (Ideal.Quotient.mk J Polynomial.X)) = t
    rw [bZeroIncidenceChartPencilHom_parameter]
    change chartQuotLift (bZeroIncidenceRelations side) d hd (Ideal.Quotient.mk _ (X 4)) = t
    rw [chartQuotLift_mk]
    simp [d]

/-- Every prime, including generic points, lifts under the actual chart map. -/
theorem bZeroIncidence_original_prime_lift
    (p : PrimeSpectrum (OriginalPencilSmoothChartAlgebra 3)) :
    ∃ side, ∃ q : PrimeSpectrum (BZeroIncidenceChartRing side),
      PrimeSpectrum.comap (bZeroIncidenceChartPencilHom side) q = p := by
  let Q := OriginalPencilSmoothChartAlgebra 3 ⧸ p.asIdeal
  let K := FractionRing Q
  let π : OriginalPencilSmoothChartAlgebra 3 →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ Q K).comp
      (Ideal.Quotient.mkₐ ℂ p.asIdeal)
  have hker : RingHom.ker π.toRingHom = p.asIdeal := by
    ext x
    rw [RingHom.mem_ker]
    let xq : Q := Ideal.Quotient.mk p.asIdeal x
    exact (IsFractionRing.to_map_eq_zero_iff (R := Q) (K := K) (x := xq)).trans
      Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨side, ρ, hρ⟩ := bZeroIncidence_field_point_lift π
  refine ⟨side, ⟨RingHom.ker ρ.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
  ext1
  change Ideal.comap (bZeroIncidenceChartPencilHom side) (RingHom.ker ρ.toRingHom) = _
  rw [RingHom.comap_ker, hρ, hker]

theorem bZeroIncidence_toOriginal_compatible (i j : BZeroIncidenceSide) :
    bZeroIncidenceGlueData.f i j ≫ bZeroIncidenceChartToOriginalScheme i =
      (bZeroIncidenceGlueData.t i j ≫ bZeroIncidenceGlueData.f j i) ≫
        bZeroIncidenceChartToOriginalScheme j := by
  apply (cancel_mono (originalPencilGlobalFamilyChart (3 : Fin 10).succ)).mp
  let v := originalPencilGlobalFamilyChart (3 : Fin 10).succ
  exact (Category.assoc _ _ v).trans <|
    (bZeroIncidenceGlueToGlobal_compatible i j).trans (Category.assoc _ _ v).symm

def bZeroIncidenceGluedToOriginal :
    BZeroIncidenceGluedFamily ⟶ OriginalPencilSchemeChart (3 : Fin 10).succ :=
  glueCompatibleMorphisms bZeroIncidenceGlueData bZeroIncidenceChartToOriginalScheme
    bZeroIncidence_toOriginal_compatible

@[reassoc]
theorem bZeroIncidenceGluedToOriginal_chart (side : BZeroIncidenceSide) :
    bZeroIncidenceGlueData.ι side ≫ bZeroIncidenceGluedToOriginal =
      bZeroIncidenceChartToOriginalScheme side :=
  ι_glueCompatibleMorphisms bZeroIncidenceGlueData _ _ side

theorem bZeroIncidenceGluedToOriginal_surjective_points
    (z : OriginalPencilSchemeChart (3 : Fin 10).succ) :
    ∃ y, bZeroIncidenceGluedToOriginal y = z := by
  obtain ⟨p, hp⟩ := (originalPencilSmoothSpecIso 3).hom.surjective z
  obtain ⟨side, q, hq⟩ := bZeroIncidence_original_prime_lift p
  refine ⟨bZeroIncidenceGlueData.ι side q, ?_⟩
  refine (Scheme.Hom.comp_apply (bZeroIncidenceGlueData.ι side)
    bZeroIncidenceGluedToOriginal q).symm.trans <|
    (congrArg (fun m => m q) (bZeroIncidenceGluedToOriginal_chart side)).trans ?_
  change PrimeSpectrum.comap (bZeroIncidenceChartToOriginalHom side) q = z
  change PrimeSpectrum.comap
    ((bZeroIncidenceChartPencilHom side).comp (originalPencilSmoothChartEquiv 3).toRingHom) q = z
  rw [PrimeSpectrum.comap_comp, Function.comp_apply, hq]
  exact hp

instance : Surjective bZeroIncidenceGluedToOriginal :=
  ⟨bZeroIncidenceGluedToOriginal_surjective_points⟩

theorem bZeroIncidence_original_baseChange_surjective {T : Scheme}
    (g : T ⟶ OriginalPencilSchemeChart (3 : Fin 10).succ) :
    Surjective (pullback.snd bZeroIncidenceGluedToOriginal g) := inferInstance

end
end E11Paper1.Chart4
