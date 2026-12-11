module

public import E11Paper1.Chart4.HypersurfaceChartLogSNC

@[expose] public section

/-!
# Hypersurface charts with ONE free coordinate and FOUR toric coordinates

Generic commutative algebra for the BZERO-SPARSE resolution charts.  A chart is an actual
unlocalized hypersurface quotient `ℂ[y0,…,y4] ⧸ (F)` (the ambient `HypAmbient`), where `y0` is the
free coordinate (`x0`) and `y1, y2, y3, y4` are toric coordinates.

Unlike `HypersurfaceChartLogSNC`, we do NOT assume `F(0) = 1` (for the sparse charts the first
relation `x0 - B·k` VANISHES at the deepest point).  Instead we use:

* `SpLogNondeg F`: `F`, `∂₀F` and the logarithmic derivatives `yⱼ∂ⱼF` (`j = 1,…,4`) have no common
  zero with values in any domain over `ℂ`; certified by an explicit polynomial identity
  `1 = P₀ ∂₀F + Σ Pⱼ (yⱼ∂ⱼF) + Q F` (`spLogNondeg_of_certificate`);
* the transversal derivative condition `constantCoeff (∂₀F) = 1`, which gives the needed
  NON-MEMBERSHIP of `F` in every toric coordinate ideal `(y_t : t ∈ T)`, `T ⊆ {1,2,3,4}`
  (`sp_notMem_span_X`), because those ideals are stable under `∂₀`.

From these: smoothness of the chart and of EVERY coordinate stratum, regular sequences of
distinct toric coordinates, `(y1)∩(y2)∩(y3)∩(y4) = (y1 y2 y3 y4)`, reducedness of the
quadruple-product fibre, exact dimension drops and intrinsic `IsStrictNormalCrossingsAt` at
EVERY prime.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial IsLocalRing

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- **Logarithmic non-degeneracy with one free coordinate**: `F`, `∂₀F`, `y₁∂₁F`, …, `y₄∂₄F`
have no common zero with values in any domain over `ℂ`. -/
def SpLogNondeg (F : HypAmbient) : Prop :=
  ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra ℂ D] (u : Fin 5 → D),
    aeval u F = 0 → aeval u (pderiv 0 F) = 0 →
    (∀ j : Fin 5, j ≠ 0 → u j * aeval u (pderiv j F) = 0) → False

/-- An explicit polynomial certificate `1 = P₀ ∂₀F + Σⱼ Pⱼ (yⱼ ∂ⱼF) + Q F` implies
logarithmic non-degeneracy. -/
theorem spLogNondeg_of_certificate (F P0 P1 P2 P3 P4 Q : HypAmbient)
    (h : (1 : HypAmbient) = P0 * pderiv 0 F + P1 * (X 1 * pderiv 1 F) + P2 * (X 2 * pderiv 2 F) +
      P3 * (X 3 * pderiv 3 F) + P4 * (X 4 * pderiv 4 F) + Q * F) : SpLogNondeg F := by
  intro D _ _ _ u hF h0 hj
  have e := congrArg (aeval u) h
  simp only [map_add, map_mul, map_one, aeval_X] at e
  have h1 := hj 1 (by decide)
  have h2 := hj 2 (by decide)
  have h3 := hj 3 (by decide)
  have h4 := hj 4 (by decide)
  exact one_ne_zero (by
    linear_combination e + aeval u P0 * h0 + aeval u P1 * h1 + aeval u P2 * h2 +
      aeval u P3 * h3 + aeval u P4 * h4 + aeval u Q * hF : (1 : D) = 0)

/-- Smoothness of `ℂ[y] ⧸ (F, y_{v₁}, …, y_{vₙ})` for distinct toric coordinates `vⱼ ≠ 0`. -/
theorem sp_jacobian_smooth (F : HypAmbient) (hF : SpLogNondeg F) {n : ℕ} (vs : Fin n → Fin 5)
    (hinj : Function.Injective vs) (h0 : ∀ j, vs j ≠ 0) :
    Algebra.Smooth ℂ
      (JacobianQuotient (Fin.cons F (fun j => X (vs j)) : Fin (n + 1) → HypAmbient)) := by
  refine jacobianQuotient_smooth_of_cover _
    (fun k : {k : Fin 5 // ∀ j, vs j ≠ k} => (Fin.cons k.1 vs : Fin (n + 1) → Fin 5)) ?_ ?_
  · intro k
    exact Fin.cons_injective_iff.mpr ⟨by rintro ⟨j, hj⟩; exact k.2 j hj, hinj⟩
  · intro D _ _ _ u hrel
    by_contra hall
    push_neg at hall
    have hmin : ∀ k : Fin 5, (∀ j, vs j ≠ k) → aeval u (pderiv k F) = 0 := by
      intro k hk
      have := hall ⟨k, hk⟩
      rwa [jacobianMinor_cons_vars F k vs hk hinj] at this
    have hFu : aeval u F = 0 := by simpa using hrel 0
    have hvs : ∀ j, u (vs j) = 0 := by intro j; simpa using hrel j.succ
    refine hF D u hFu (hmin 0 h0) ?_
    intro j _
    by_cases hj : ∃ i, vs i = j
    · obtain ⟨i, rfl⟩ := hj; rw [hvs i, zero_mul]
    · push_neg at hj; rw [hmin j hj, mul_zero]

/-- **Smoothness of every coordinate stratum** `ℂ[y] ⧸ (F, y_t : t ∈ T)`, `T ⊆ {1,2,3,4}`. -/
theorem sp_quot_smooth (F : HypAmbient) (hF : SpLogNondeg F) (T : Finset (Fin 5))
    (h0 : (0 : Fin 5) ∉ T) :
    Algebra.Smooth ℂ (HypAmbient ⧸ (Ideal.span {F} ⊔ Ideal.span (X '' (T : Set (Fin 5))))) := by
  let vs : Fin T.card → Fin 5 := fun i => (T.equivFin.symm i : Fin 5)
  have hinj : Function.Injective vs := fun a b h => T.equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range vs = (T : Set (Fin 5)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (T.equivFin.symm i).2
    · intro hx; exact ⟨T.equivFin ⟨x, hx⟩, by simp [vs]⟩
  haveI := sp_jacobian_smooth F hF vs hinj (fun j h => h0 (h ▸ (T.equivFin.symm j).2))
  have heq : Ideal.span (Set.range (Fin.cons F (fun j => X (vs j)) :
      Fin (T.card + 1) → HypAmbient)) =
      Ideal.span {F} ⊔ Ideal.span (X '' (T : Set (Fin 5))) := by
    rw [hyp_span_range_cons, hrange]
  exact Algebra.Smooth.of_equiv (Ideal.quotientEquivAlgOfEq ℂ heq)

/-- **The hypersurface chart is smooth over `ℂ`.** -/
theorem spChart_smooth (F : HypAmbient) (hF : SpLogNondeg F) :
    Algebra.Smooth ℂ (HypChartRing F) := by
  haveI := sp_quot_smooth F hF ∅ (by simp)
  have heq : Ideal.span {F} ⊔ Ideal.span (X '' ((∅ : Finset (Fin 5)) : Set (Fin 5))) =
      Ideal.span {F} := by simp
  exact Algebra.Smooth.of_equiv (Ideal.quotientEquivAlgOfEq ℂ heq)

/-- Smoothness of every actual stratum quotient of the chart ring. -/
theorem spStratum_smooth (F : HypAmbient) (hF : SpLogNondeg F) (T : Finset (Fin 5))
    (h0 : (0 : Fin 5) ∉ T) :
    Algebra.Smooth ℂ (HypChartRing F ⧸
      Ideal.span ((fun k => (hypX k : HypChartRing F)) '' (T : Set (Fin 5)))) := by
  rw [hypChart_map_span]
  haveI := sp_quot_smooth F hF T h0
  exact Algebra.Smooth.of_equiv
    (DoubleQuot.quotQuotEquivQuotSupₐ ℂ (Ideal.span {F}) (Ideal.span (X '' (T : Set (Fin 5))))).symm

/-! ## Non-membership from the transversal derivative `constantCoeff (∂₀F) = 1` -/

/-- Toric coordinate ideals are stable under `∂₀`. -/
theorem pderiv_zero_mem_span_X (T : Set (Fin 5)) (h0 : (0 : Fin 5) ∉ T) (g : HypAmbient)
    (hg : g ∈ Ideal.span (X '' T)) : pderiv 0 g ∈ Ideal.span (X '' T) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    have : i ≠ 0 := fun h => h0 (h ▸ hi)
    rw [pderiv_X, Pi.single_apply, if_neg this]
    exact Ideal.zero_mem _
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx ihx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ihx) (Ideal.mul_mem_right _ _ hx)

/-- **Non-membership**: if `constantCoeff (∂₀F) = 1`, then `F ∉ (y_t : t ∈ T)` for every set `T`
of toric coordinates (`0 ∉ T`).  This replaces the hypothesis `F(0) = 1`. -/
theorem sp_notMem_span_X (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1)
    (T : Set (Fin 5)) (h0 : (0 : Fin 5) ∉ T) : F ∉ Ideal.span (X '' T) := by
  intro h
  have := span_X_le_ker_constantCoeff T (pderiv_zero_mem_span_X T h0 F h)
  rw [RingHom.mem_ker, h1] at this
  exact one_ne_zero this

theorem sp_nzd_poly (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1) (a : Fin 5)
    (T : Finset (Fin 5)) (ha : a ∉ T) (ha0 : a ≠ 0) (hT0 : (0 : Fin 5) ∉ T) (g : HypAmbient)
    (hg : X a * g ∈ Ideal.span {F} ⊔ Ideal.span (X '' (T : Set (Fin 5)))) :
    g ∈ Ideal.span {F} ⊔ Ideal.span (X '' (T : Set (Fin 5))) := by
  classical
  haveI := span_X_image_isPrime T
  have hins : Ideal.span (X '' (T : Set (Fin 5))) ⊔ Ideal.span {(X a : HypAmbient)} =
      Ideal.span (X '' ((insert a T : Finset (Fin 5)) : Set (Fin 5))) := by
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_comm]
  rw [sup_comm] at hg ⊢
  refine mem_sup_of_mul_mem _ _ _ ?_ ?_ ?_ g hg
  · rw [hins]; exact span_X_image_isPrime _
  · rw [hins]
    refine sp_notMem_span_X F h1 _ ?_
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, not_or]
    exact ⟨ha0.symm, hT0⟩
  · exact X_notMem_span_X_image a _ (by simpa using ha)

/-- Quotient-level non-zero-divisor: `y_a` is regular modulo `(y_t : t ∈ T)` for `a ∉ T`. -/
theorem sp_nzd_quot (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1) (a : Fin 5)
    (T : Finset (Fin 5)) (ha : a ∉ T) (ha0 : a ≠ 0) (hT0 : (0 : Fin 5) ∉ T) (y : HypChartRing F)
    (hy : hypX a * y ∈ Ideal.span ((fun k => (hypX k : HypChartRing F)) '' (T : Set (Fin 5)))) :
    y ∈ Ideal.span ((fun k => (hypX k : HypChartRing F)) '' (T : Set (Fin 5))) := by
  rw [hypChart_map_span] at hy ⊢
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, hyp_mem_map_iff] at hy
  rw [hyp_mem_map_iff]
  exact sp_nzd_poly F h1 a T ha ha0 hT0 g hy

/-- **Distinct toric coordinates form a weakly regular sequence** on the chart (any order). -/
theorem sp_weaklyRegular (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1) (l : List (Fin 5))
    (hl : l.Nodup) (hl0 : (0 : Fin 5) ∉ l) :
    RingTheory.Sequence.IsWeaklyRegular (HypChartRing F)
      (l.map fun k => (hypX k : HypChartRing F)) := by
  classical
  apply isWeaklyRegular_of_regular_quotient_prefixes
  intro n hn
  rw [List.length_map] at hn
  have htake : Ideal.ofList ((l.map fun k => (hypX k : HypChartRing F)).take n) =
      (Ideal.span (X '' (((l.take n).toFinset : Finset (Fin 5)) : Set (Fin 5)))).map
        (Ideal.Quotient.mk _) := by
    rw [← hypChart_map_span, Ideal.ofList]
    congr 1
    ext x
    simp [← List.map_take]
  rw [htake, List.getElem_map]
  refine isRegular_quotient_map_mk _ _ _ (fun g hg => sp_nzd_poly F h1 _ _ ?_ ?_ ?_ g hg)
  · rw [List.mem_toFinset]
    exact list_getElem_notMem_take l hl n hn
  · intro h; exact hl0 (h ▸ List.getElem_mem hn)
  · rw [List.mem_toFinset]
    intro h; exact hl0 (List.mem_of_mem_take h)

/-- A single toric coordinate is a non-zero-divisor on the chart. -/
theorem sp_isRegular_hypX (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1) (b : Fin 5)
    (hb0 : b ≠ 0) : IsRegular (hypX b : HypChartRing F) := by
  apply isLeftRegular_iff_isRegular.mp
  intro y z hyz
  have h : (hypX b : HypChartRing F) * (y - z) ∈
      Ideal.span ((fun k => (hypX k : HypChartRing F)) '' ((∅ : Finset (Fin 5)) : Set (Fin 5))) := by
    simp only at hyz
    rw [mul_sub, hyz, sub_self]; exact Ideal.zero_mem _
  have := sp_nzd_quot F h1 b ∅ (by simp) hb0 (by simp) _ h
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at this
  exact sub_eq_zero.mp this

/-! ## Intersections, radicality and the reduced quadruple-product fibre -/

theorem sp_nzd_single (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1) (a b : Fin 5)
    (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (y : HypChartRing F) (hy : hypX a * y ∈ Ideal.span {(hypX b : HypChartRing F)}) :
    y ∈ Ideal.span {(hypX b : HypChartRing F)} := by
  rw [hyp_span_single] at hy ⊢
  exact sp_nzd_quot F h1 a {b} (by simpa using hab) ha0 (by simpa using hb0.symm) y hy

theorem nzd_mod_mul {A : Type} [CommRing A] (u v z : A)
    (hu : ∀ y, u * y ∈ Ideal.span {z} → y ∈ Ideal.span {z})
    (hv : ∀ y, v * y ∈ Ideal.span {z} → y ∈ Ideal.span {z}) :
    ∀ y, (u * v) * y ∈ Ideal.span {z} → y ∈ Ideal.span {z} :=
  fun y hy => hv y (hu _ (by rw [← mul_assoc]; exact hy))

/-- `(ya) ∩ (yb) ∩ (yc) ∩ (yd) = (ya yb yc yd)` for distinct toric coordinates. -/
theorem sp_quad_inf (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1) (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) :
    Ideal.span {(hypX a : HypChartRing F)} ⊓ Ideal.span {hypX b} ⊓ Ideal.span {hypX c} ⊓
      Ideal.span {hypX d} = Ideal.span {hypX a * hypX b * hypX c * hypX d} := by
  rw [span_inf_span_of_nzd _ _ (sp_nzd_single F h1 a b hab ha0 hb0),
    span_inf_span_of_nzd _ _ (nzd_mod_mul _ _ _ (sp_nzd_single F h1 a c hac ha0 hc0)
      (sp_nzd_single F h1 b c hbc hb0 hc0)),
    span_inf_span_of_nzd _ _ (nzd_mod_mul _ _ _ (nzd_mod_mul _ _ _
      (sp_nzd_single F h1 a d had ha0 hd0) (sp_nzd_single F h1 b d hbd hb0 hd0))
      (sp_nzd_single F h1 c d hcd hc0 hd0))]

theorem sp_component_isRadical (F : HypAmbient) (hF : SpLogNondeg F) (a : Fin 5)
    (h0 : a ≠ 0) : (Ideal.span {(hypX a : HypChartRing F)}).IsRadical := by
  have h := spStratum_smooth F hF {a} (by simpa using h0.symm)
  rw [← hyp_span_single] at h
  haveI : Algebra.Smooth ℂ (HypChartRing F ⧸ Ideal.span {hypX a}) := h
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr
    (isReduced_of_smooth (HypChartRing F ⧸ Ideal.span {hypX a}))

/-- **The quadruple-product fibre `ℂ[y] ⧸ (F, y1 y2 y3 y4)` is reduced** (multiplicity one). -/
theorem sp_fiber_isReduced (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1)
    (hF : SpLogNondeg F) :
    IsReduced (HypChartRing F ⧸
      Ideal.span {(hypX 1 : HypChartRing F) * hypX 2 * hypX 3 * hypX 4}) := by
  rw [← sp_quad_inf F h1 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp
    ((((sp_component_isRadical F hF 1 (by decide)).inf
      (sp_component_isRadical F hF 2 (by decide))).inf
      (sp_component_isRadical F hF 3 (by decide))).inf
      (sp_component_isRadical F hF 4 (by decide)))

/-! ## Intrinsic strict normal crossings at every prime -/

theorem sp_labels_image_avoid {ι : Type} [DecidableEq ι] (L : Finset ι) (φ : ι → Fin 5)
    (h : ∀ r ∈ L, φ r ≠ 0) (S : Finset ι) (hS : S ⊆ L) : (0 : Fin 5) ∉ S.image φ := by
  intro h0
  obtain ⟨r, hr, hr0⟩ := Finset.mem_image.mp h0
  exact h r (hS hr) hr0

/-- **Every actual stratum quotient** `R ⧸ (g r : r ∈ S)`, `S ⊆ L`, is smooth over `ℂ`. -/
theorem sp_labels_stratum_smooth (F : HypAmbient) (hF : SpLogNondeg F) {ι : Type}
    [DecidableEq ι] (L : Finset ι) (g : ι → HypChartRing F) (φ : ι → Fin 5)
    (h0 : ∀ r ∈ L, φ r ≠ 0) (hg : ∀ r ∈ L, g r = hypX (φ r)) (S : Finset ι)
    (hS : S ⊆ L) :
    Algebra.Smooth ℂ (HypChartRing F ⧸ (S.sup fun r => Ideal.span {g r})) := by
  rw [hyp_labels_sup F L g φ hg S hS]
  exact spStratum_smooth F hF (S.image φ) (sp_labels_image_avoid L φ h0 S hS)

/-- **Exact dimension drop**: at every prime containing the stratum ideal of `S ⊆ L`, the local
dimension drops by exactly `|S|`. -/
theorem sp_labels_dimDrop (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1) {ι : Type}
    [DecidableEq ι] (L : Finset ι) (g : ι → HypChartRing F) (φ : ι → Fin 5)
    (hφ : Set.InjOn φ L) (h0 : ∀ r ∈ L, φ r ≠ 0) (hg : ∀ r ∈ L, g r = hypX (φ r))
    (S : Finset ι) (hS : S ⊆ L)
    (q : Ideal (HypChartRing F)) [q.IsPrime] (hq : (S.sup fun r => Ideal.span {g r}) ≤ q) :
    @ringKrullDim _ (Ideal.Quotient.commSemiring
        ((S.sup fun r => Ideal.span {g r}).map (algebraMap _ (Localization.AtPrime q)))) +
      S.card = ringKrullDim (Localization.AtPrime q) := by
  haveI : IsNoetherianRing (HypChartRing F) := Algebra.FiniteType.isNoetherianRing ℂ _
  rw [hyp_labels_sup F L g φ hg S hS] at hq ⊢
  have hl : Ideal.span ((fun k => (hypX k : HypChartRing F)) ''
      ((S.image φ : Finset (Fin 5)) : Set (Fin 5))) =
      Ideal.ofList ((S.image φ).toList.map fun k => (hypX k : HypChartRing F)) := by
    rw [Ideal.ofList]
    congr 1
    ext x
    simp
  have hcard : S.card = ((S.image φ).toList.map fun k => (hypX k : HypChartRing F)).length := by
    rw [List.length_map, Finset.length_toList, Finset.card_image_of_injOn (hφ.mono hS)]
  rw [hl] at hq ⊢
  rw [hcard]
  refine dimDrop_of_weaklyRegular _ (sp_weaklyRegular F h1 _ (Finset.nodup_toList _) ?_) q
    (fun r hr => hq (Ideal.subset_span hr))
  rw [Finset.mem_toList]
  exact sp_labels_image_avoid L φ h0 S hS

/-- **Strict SNC at EVERY prime** of a log-non-degenerate hypersurface chart with transversal
`∂₀`, for any labelled family of components whose local equations are distinct toric
coordinates. -/
theorem sp_isStrictNormalCrossingsAt (F : HypAmbient) (h1 : constantCoeff (pderiv 0 F) = 1)
    (hF : SpLogNondeg F) {ι : Type} [DecidableEq ι] (L : Finset ι) (g : ι → HypChartRing F)
    (φ : ι → Fin 5) (hφ : Set.InjOn φ L) (h0 : ∀ r ∈ L, φ r ≠ 0)
    (hg : ∀ r ∈ L, g r = hypX (φ r)) (p : Ideal (HypChartRing F)) [p.IsPrime] :
    IsStrictNormalCrossingsAt L g p := by
  haveI := spChart_smooth F hF
  refine isStrictNormalCrossingsAt_of_smooth (algebraMap ℂ _)
    (RingHom.smooth_algebraMap.mpr inferInstance) _ _ ?_ ?_ p
  · intro S hS q _ _
    haveI := sp_labels_stratum_smooth F hF L g φ h0 hg S hS
    exact RingHom.smooth_algebraMap.mpr inferInstance
  · intro S hS q _ hq
    exact sp_labels_dimDrop F h1 L g φ hφ h0 hg S hS q hq

end
end E11Paper1.Chart4
