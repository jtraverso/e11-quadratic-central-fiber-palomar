module

public import E11Paper1.Chart4.BZeroRDenseOpenNormalization
public import E11Paper1.Chart4.BZeroResolvedSPQRFamily
public import E11Paper1.Chart4.BZeroSPOverlapPreimage
public import E11Paper1.Chart4.BZeroPROverlapPreimage
public import E11Paper1.QuadraticRootDivisor

@[expose] public section

/-!
# The smooth Q chart is dense in the WHOLE resolved SPQR family

`bZeroResolvedSPQRInclQ : BZeroChart1QuadChart .thirdX2 ⟶ BZeroResolvedSPQRFamily` has dense
range.  The proof goes through the actual gluing:

* in the R resolution the transported Q/R intersection is the dense w-open;
* in the P resolution the whole preimage `bZeroPRPreimageP` of the quadratic P/R overlap is dense
  (on every one of the four actual charts it is the basic open of a product of regular
  coordinates);
* in the S resolution the whole preimage `bZeroSPPreimageS` of the quadratic S/P overlap is dense
  (same argument on all eight actual charts).
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-! ## Generic density statements -/

/-- The basic open of a non-zero-divisor is dense. -/
theorem dense_basicOpen_of_isRegular {B : Type} [CommRing B] {a : B} (ha : IsRegular a) :
    Dense (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum B)) :=
  dense_iff_inter_open.mpr fun U hU hne => basicOpen_meets_of_isRegular ha U hU hne

/-- An open which, on every chart of an all-point chart cover, contains the basic open of a
non-zero-divisor, is dense. -/
theorem dense_of_chart_basicOpens {X : Scheme} (O : Set X) {J : Type} {A : J → Type}
    [∀ j, CommRing (A j)] (ι : ∀ j, Spec (CommRingCat.of (A j)) ⟶ X)
    (hcov : ∀ x, ∃ j y, ι j y = x) (f : ∀ j, A j) (hf : ∀ j, IsRegular (f j))
    (hO : ∀ j (y : Spec (CommRingCat.of (A j))),
      y ∈ (PrimeSpectrum.basicOpen (f j) : Set (PrimeSpectrum (A j))) → ι j y ∈ O) :
    Dense O := by
  intro x
  obtain ⟨j, y, rfl⟩ := hcov x
  have hy : y ∈ closure (PrimeSpectrum.basicOpen (f j) : Set (PrimeSpectrum (A j))) :=
    (dense_basicOpen_of_isRegular (hf j)) y
  have h := mem_closure_image (ι j).continuous.continuousAt hy
  apply closure_mono _ h
  rintro _ ⟨z, hz, rfl⟩
  exact hO j z hz

/-- Density of the FIRST piece makes the SECOND piece dense in the glued scheme. -/
theorem span_second_dominant_of_overlap_first_dominant
    {X Y U : Scheme.{0}} (i : U ⟶ X) (j : U ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] [IsDominant i] :
    IsDominant (spanι₂ i j) := by
  constructor
  intro z
  rcases span_jointly_surjective i j z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have h := mem_closure_image (spanι₁ i j).continuous.continuousAt (i.denseRange x)
    apply (closure_mono ?_) h
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨j u, ?_⟩
    exact (congrArg (fun f => f u) (span_glue_condition i j)).symm
  · exact subset_closure ⟨y, rfl⟩

theorem isDominant_opens_ι {X : Scheme} (U : X.Opens) (hU : Dense (U : Set X)) :
    IsDominant U.ι := by
  constructor
  rw [DenseRange, Scheme.Opens.range_ι]
  exact hU

/-! ## The whole P/R preimage is dense in the P resolution -/

theorem nzd_of_mem {B : Type} [CommRing B] {a : B} (h : a ∈ nonZeroDivisors B) : IsRegular a :=
  isRegular_iff_mem_nonZeroDivisors.mpr h

theorem neg_mem_nzd {B : Type} [CommRing B] {a : B} (h : a ∈ nonZeroDivisors B) :
    -a ∈ nonZeroDivisors B := by
  rw [neg_eq_neg_one_mul]
  exact mul_mem isUnit_one.neg.isRegular.mem_nonZeroDivisors h

theorem bZeroSSToric1_isRegular (c : BZeroSSChart) :
    IsRegular (Ideal.Quotient.mk _ (bZeroSSToric c 1) : BZeroSSChartRing c) := by
  have hX : ∀ a : Fin 5, (ssX a : BZeroSSChartRing c) ∈ nonZeroDivisors _ :=
    fun a => (ssX_isRegular c a).mem_nonZeroDivisors
  apply nzd_of_mem
  cases c <;> simp only [bZeroSSToric, Matrix.cons_val, Fin.isValue, map_mul, map_neg, map_pow]
  · exact hX 2
  · exact neg_mem_nzd (mul_mem (mul_mem (hX 1) (pow_mem (hX 2) 2)) (hX 3))
  · exact mul_mem (hX 3) (hX 1)
  · exact hX 1

theorem bZeroPRPreimageP_dense : Dense (bZeroPRPreimageP : Set BZeroSecondSlopeResolved) :=
  dense_of_chart_basicOpens _ bZeroSSι bZeroSS_chart_cover
    (fun c => Ideal.Quotient.mk _ (bZeroSSToric c 1)) bZeroSSToric1_isRegular
    (fun c y hy => (bZeroSSι_mem_preimage c y).mpr hy)

/-! ## The whole S/P preimage is dense in the S resolution -/

theorem bZeroSpSubst5_isRegular (c : BZeroSpChart) :
    IsRegular (Ideal.Quotient.mk _ (bZeroSpSubst c 5) : BZeroSpChartRing c) := by
  have hX : ∀ a : Fin 5, a ≠ 0 → (spX a : BZeroSpChartRing c) ∈ nonZeroDivisors _ :=
    fun a ha => (spX_isRegular c a ha).mem_nonZeroDivisors
  have h1 := hX 1 (by decide)
  have h2 := hX 2 (by decide)
  have h3 := hX 3 (by decide)
  have h4 := hX 4 (by decide)
  apply nzd_of_mem
  obtain ⟨eA, eB, eC, eD, e1, e2, e3, e4⟩ := bZeroSpSubst_explicit
  cases c
  · rw [eA]; simp only [Matrix.cons_val, map_mul, map_pow]
    exact mul_mem (mul_mem (mul_mem (pow_mem h1 2) h2) h3) h4
  · rw [eB]; simp only [Matrix.cons_val]; exact h2
  · rw [eC]; simp only [Matrix.cons_val]; exact h2
  · rw [eD]; simp only [Matrix.cons_val]; exact h2
  · rw [e1]; simp only [Matrix.cons_val, map_mul]
    exact mul_mem (mul_mem h1 h3) h4
  · rw [e2]; simp only [Matrix.cons_val, map_mul]
    exact mul_mem h1 h3
  · rw [e3]; simp only [Matrix.cons_val]; exact h1
  · rw [e4]; simp only [Matrix.cons_val, map_mul]
    exact mul_mem h1 h4

theorem bZeroSPPreimageS_dense : Dense (bZeroSPPreimageS : Set BZeroSparseResolved) :=
  dense_of_chart_basicOpens _ bZeroSpι bZeroSp_chart_cover
    (fun c => Ideal.Quotient.mk _ (bZeroSpSubst c 5)) bZeroSpSubst5_isRegular
    (fun c y hy => (bZeroSpι_mem_SPpreimage c y).mpr hy)

/-! ## The Q chart is dense in the whole resolved SPQR family -/

theorem bZeroQuadQRInclResolvedR_dominant : IsDominant bZeroQuadQRInclResolvedR := by
  letI := bZeroResolvedWOpen_dominant
  unfold bZeroQuadQRInclResolvedR
  infer_instance

theorem bZeroResolvedQRInclQ_dominant : IsDominant bZeroResolvedQRInclQ := by
  letI := bZeroQuadQRInclResolvedR_dominant
  exact span_first_dominant_of_overlap_second_dominant _ _

theorem bZeroResolvedPQRInclQR_dominant : IsDominant bZeroResolvedPQRInclQR := by
  letI := isDominant_opens_ι _ bZeroPRPreimageP_dense
  exact span_second_dominant_of_overlap_first_dominant _ _

theorem bZeroResolvedSPQRInclPQR_dominant : IsDominant bZeroResolvedSPQRInclPQR := by
  letI := isDominant_opens_ι _ bZeroSPPreimageS_dense
  exact span_second_dominant_of_overlap_first_dominant _ _

/-- **The actual smooth Q chart is dense in the WHOLE resolved SPQR family.** -/
theorem bZeroResolvedSPQRInclQ_dominant : IsDominant bZeroResolvedSPQRInclQ := by
  letI := bZeroResolvedQRInclQ_dominant
  letI := bZeroResolvedPQRInclQR_dominant
  letI := bZeroResolvedSPQRInclPQR_dominant
  unfold bZeroResolvedSPQRInclQ bZeroResolvedPQRInclQ
  infer_instance

end
end E11Paper1.Chart4
