module

public import E11Paper1.Chart4.BZeroThirdSlopeResolutionSNC

@[expose] public section

/-!
# Hypersurface charts `ℂ[y0,…,y4] ⧸ (F)` with a logarithmic non-degeneracy certificate

Generic commutative algebra for the BZERO-SECONDSLOPE resolution charts.  A chart is an actual
unlocalized hypersurface quotient `ℂ[y0,…,y4] ⧸ (F)`, where `y0, y4` are "free" coordinates and
`y1, y2, y3` are toric coordinates.  The hypothesis `HypLogNondeg F` says: at no point of
`F = 0` (with values in any domain over `ℂ`) do `∂₀F`, `∂₄F` and the logarithmic derivatives
`yⱼ ∂ⱼF` (`j = 1, 2, 3`) vanish simultaneously.  It is certified by an explicit polynomial
identity (`hypLogNondeg_of_identity`).

From it we derive, by the accepted Jacobian cover criterion:
* smoothness of the chart and of EVERY coordinate stratum `ℂ[y] ⧸ (F, y_t : t ∈ T)`,
  `T ⊆ {1,2,3}`;
* (using only `F(0) = 1`) regular sequences of distinct coordinates, the intersection formula
  `(ya) ∩ (yb) ∩ (yc) = (ya yb yc)`, reducedness of the triple-product fibre;
* intrinsic strict normal crossings `IsStrictNormalCrossingsAt` at EVERY prime for any labelled
  family of components given by distinct toric coordinates.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial IsLocalRing

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- The ambient polynomial ring `ℂ[y0,…,y4]`. -/
abbrev HypAmbient := MvPolynomial (Fin 5) ℂ

/-- The hypersurface chart algebra `ℂ[y0,…,y4] ⧸ (F)`. -/
abbrev HypChartRing (F : HypAmbient) := HypAmbient ⧸ Ideal.span {F}

/-- Coordinate `k` of a hypersurface chart. -/
abbrev hypX {F : HypAmbient} (k : Fin 5) : HypChartRing F := Ideal.Quotient.mk _ (X k)

/-- **Logarithmic non-degeneracy**: `F`, `∂₀F`, `∂₄F`, `y₁∂₁F`, `y₂∂₂F`, `y₃∂₃F` have no common
zero with values in any domain over `ℂ`. -/
def HypLogNondeg (F : HypAmbient) : Prop :=
  ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra ℂ D] (u : Fin 5 → D),
    aeval u F = 0 → aeval u (pderiv 0 F) = 0 → aeval u (pderiv 4 F) = 0 →
    (∀ j : Fin 5, j ≠ 0 → j ≠ 4 → u j * aeval u (pderiv j F) = 0) → False

theorem domain_eight_ne_zero {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] :
    (8 : D) ≠ 0 := by
  have : algebraMap ℂ D 8 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ D).injective).mpr (by norm_num)
  rwa [map_ofNat] at this

/-- An explicit polynomial certificate `8 = 8F + Σ cⱼ yⱼ∂ⱼF + 2 y₀∂₀F - 10 y₄∂₄F` implies
logarithmic non-degeneracy. -/
theorem hypLogNondeg_of_identity (F : HypAmbient) (c1 c2 c3 : ℤ)
    (h : (8 : HypAmbient) = 8 * F + (c1 : HypAmbient) * (X 1 * pderiv 1 F) +
      (c2 : HypAmbient) * (X 2 * pderiv 2 F) + (c3 : HypAmbient) * (X 3 * pderiv 3 F) +
      2 * (X 0 * pderiv 0 F) - 10 * (X 4 * pderiv 4 F)) : HypLogNondeg F := by
  intro D _ _ _ u hF h0 h4 hj
  have e := congrArg (aeval u) h
  simp only [map_add, map_sub, map_mul, map_ofNat, map_intCast, aeval_X] at e
  have h1 := hj 1 (by decide) (by decide)
  have h2 := hj 2 (by decide) (by decide)
  have h3 := hj 3 (by decide) (by decide)
  exact domain_eight_ne_zero (D := D) (by
    linear_combination e + 8 * hF + (c1 : D) * h1 + (c2 : D) * h2 + (c3 : D) * h3 +
      2 * u 0 * h0 - 10 * u 4 * h4)

/-- Log non-degeneracy from two weighted Euler identities: the first leaves `8 + 8·x0⁴·m`,
the second `8 - 8·m`, and `∂₄F = 4(x0⁴+1)·n - x0`.  (Used for the chart-4 sparse polynomial,
whose `B`-term `(x0⁴+1)·y1⁴` is not weighted-homogeneous.) -/
theorem hypLogNondeg_of_two_identities (F m n : HypAmbient) (c1 c2 c3 d1 d2 d3 : ℤ)
    (h : (8 : HypAmbient) + 8 * X 0 ^ 4 * m = 8 * F + (c1 : HypAmbient) * (X 1 * pderiv 1 F) +
      (c2 : HypAmbient) * (X 2 * pderiv 2 F) + (c3 : HypAmbient) * (X 3 * pderiv 3 F) +
      2 * (X 0 * pderiv 0 F) - 10 * (X 4 * pderiv 4 F))
    (h' : (8 : HypAmbient) - 8 * m = 8 * F + (d1 : HypAmbient) * (X 1 * pderiv 1 F) +
      (d2 : HypAmbient) * (X 2 * pderiv 2 F) + (d3 : HypAmbient) * (X 3 * pderiv 3 F) +
      2 * (X 0 * pderiv 0 F) - 10 * (X 4 * pderiv 4 F))
    (h4 : pderiv 4 F = 4 * (X 0 ^ 4 + 1) * n - X 0) : HypLogNondeg F := by
  intro D _ _ _ u hF h0 hp4 hj
  have e := congrArg (aeval u) h
  have e' := congrArg (aeval u) h'
  have e4 := congrArg (aeval u) h4
  simp only [map_add, map_sub, map_mul, map_ofNat, map_intCast, aeval_X, map_pow, map_one]
    at e e' e4
  have h1 := hj 1 (by decide) (by decide)
  have h2 := hj 2 (by decide) (by decide)
  have h3 := hj 3 (by decide) (by decide)
  have hx : (8 : D) * (u 0 ^ 4 + 1) = 0 := by
    linear_combination e + 8 * hF + (c1 : D) * h1 + (c2 : D) * h2 + (c3 : D) * h3 +
      2 * u 0 * h0 - 10 * u 4 * hp4 + u 0 ^ 4 * (e' + 8 * hF + (d1 : D) * h1 + (d2 : D) * h2 +
      (d3 : D) * h3 + 2 * u 0 * h0 - 10 * u 4 * hp4)
  have hx' : u 0 ^ 4 + 1 = 0 := (mul_eq_zero.mp hx).resolve_left domain_eight_ne_zero
  have hz : u 0 = 0 := by linear_combination 4 * aeval u n * hx' - hp4 + e4
  rw [hz] at hx'
  exact one_ne_zero (α := D) (by simpa using hx')

/-! ## Jacobian minors of `(F, y_{v₁}, …, y_{vₙ})` -/

theorem jacobianMinor_cons_vars {n : ℕ} (F : HypAmbient) (k : Fin 5) (vs : Fin n → Fin 5)
    (hk : ∀ j, vs j ≠ k) (hinj : Function.Injective vs) :
    jacobianMinor (Fin.cons F (fun j => X (vs j)) : Fin (n + 1) → HypAmbient)
      (Fin.cons k vs) = pderiv k F := by
  rw [jacobianMinor, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : (Matrix.of fun i j => pderiv ((Fin.cons k vs : Fin (n + 1) → Fin 5) i)
      ((Fin.cons F (fun j => X (vs j)) : Fin (n + 1) → HypAmbient) j)).submatrix Fin.succ
        (Fin.succAbove 0) = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.cons_succ,
      pderiv_X, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Pi.single_apply, if_neg (fun h => hij (hinj h).symm), if_neg hij]
  rw [hsub, Finset.sum_eq_zero]
  · simp
  · intro j _
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, pderiv_X, Pi.single_apply,
      if_neg (hk j), mul_zero, zero_mul]

/-- Smoothness of `ℂ[y] ⧸ (F, y_{v₁}, …, y_{vₙ})` for distinct toric coordinates `vⱼ`. -/
theorem hyp_jacobian_smooth (F : HypAmbient) (hF : HypLogNondeg F) {n : ℕ} (vs : Fin n → Fin 5)
    (hinj : Function.Injective vs) (h0 : ∀ j, vs j ≠ 0) (h4 : ∀ j, vs j ≠ 4) :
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
    refine hF D u hFu (hmin 0 h0) (hmin 4 h4) ?_
    intro j _ _
    by_cases hj : ∃ i, vs i = j
    · obtain ⟨i, rfl⟩ := hj; rw [hvs i, zero_mul]
    · push_neg at hj; rw [hmin j hj, mul_zero]

theorem hyp_span_range_cons {n : ℕ} (F : HypAmbient) (vs : Fin n → Fin 5) :
    Ideal.span (Set.range (Fin.cons F (fun j => X (vs j)) : Fin (n + 1) → HypAmbient)) =
      Ideal.span {F} ⊔ Ideal.span (X '' Set.range vs) := by
  rw [Fin.range_cons, Ideal.span_insert, ← Set.range_comp]
  rfl

/-- **Smoothness of every coordinate stratum** `ℂ[y] ⧸ (F, y_t : t ∈ T)`, `T ⊆ {1,2,3}`. -/
theorem hyp_quot_smooth (F : HypAmbient) (hF : HypLogNondeg F) (T : Finset (Fin 5))
    (h0 : (0 : Fin 5) ∉ T) (h4 : (4 : Fin 5) ∉ T) :
    Algebra.Smooth ℂ (HypAmbient ⧸ (Ideal.span {F} ⊔ Ideal.span (X '' (T : Set (Fin 5))))) := by
  let vs : Fin T.card → Fin 5 := fun i => (T.equivFin.symm i : Fin 5)
  have hinj : Function.Injective vs := fun a b h => T.equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range vs = (T : Set (Fin 5)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (T.equivFin.symm i).2
    · intro hx; exact ⟨T.equivFin ⟨x, hx⟩, by simp [vs]⟩
  haveI := hyp_jacobian_smooth F hF vs hinj
    (fun j h => h0 (h ▸ (T.equivFin.symm j).2)) (fun j h => h4 (h ▸ (T.equivFin.symm j).2))
  have heq : Ideal.span (Set.range (Fin.cons F (fun j => X (vs j)) :
      Fin (T.card + 1) → HypAmbient)) =
      Ideal.span {F} ⊔ Ideal.span (X '' (T : Set (Fin 5))) := by
    rw [hyp_span_range_cons, hrange]
  exact Algebra.Smooth.of_equiv (Ideal.quotientEquivAlgOfEq ℂ heq)

/-- **The hypersurface chart is smooth over `ℂ`.** -/
theorem hypChart_smooth (F : HypAmbient) (hF : HypLogNondeg F) :
    Algebra.Smooth ℂ (HypChartRing F) := by
  haveI := hyp_quot_smooth F hF ∅ (by simp) (by simp)
  have heq : Ideal.span {F} ⊔ Ideal.span (X '' ((∅ : Finset (Fin 5)) : Set (Fin 5))) =
      Ideal.span {F} := by simp
  exact Algebra.Smooth.of_equiv (Ideal.quotientEquivAlgOfEq ℂ heq)

theorem hypChart_map_span (F : HypAmbient) (T : Set (Fin 5)) :
    Ideal.span ((fun k => (hypX k : HypChartRing F)) '' T) =
      (Ideal.span (X '' T)).map (Ideal.Quotient.mk _) := by
  rw [Ideal.map_span, Set.image_image]

/-- Smoothness of every actual stratum quotient of the chart ring. -/
theorem hypStratum_smooth (F : HypAmbient) (hF : HypLogNondeg F) (T : Finset (Fin 5))
    (h0 : (0 : Fin 5) ∉ T) (h4 : (4 : Fin 5) ∉ T) :
    Algebra.Smooth ℂ (HypChartRing F ⧸
      Ideal.span ((fun k => (hypX k : HypChartRing F)) '' (T : Set (Fin 5)))) := by
  rw [hypChart_map_span]
  haveI := hyp_quot_smooth F hF T h0 h4
  exact Algebra.Smooth.of_equiv
    (DoubleQuot.quotQuotEquivQuotSupₐ ℂ (Ideal.span {F}) (Ideal.span (X '' (T : Set (Fin 5))))).symm

/-! ## Non-zero-divisors and regular sequences (from `F(0) = 1`) -/

theorem hyp_notMem_of_constantCoeff (F : HypAmbient) (h1 : constantCoeff F = 1)
    (J : Ideal HypAmbient) (hJ : J ≤ RingHom.ker (constantCoeff : HypAmbient →+* ℂ)) : F ∉ J :=
  fun h => by
    have := hJ h
    rw [RingHom.mem_ker, h1] at this
    exact one_ne_zero this

theorem X_notMem_span_X_image (a : Fin 5) (T : Set (Fin 5)) (ha : a ∉ T) :
    (X a : HypAmbient) ∉ Ideal.span (X '' T) := by
  intro h
  have hle : Ideal.span (X '' T) ≤
      RingHom.ker (MvPolynomial.eval (fun i : Fin 5 => if i = a then (1 : ℂ) else 0)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    simp [show i ≠ a from fun e => ha (e ▸ hi)]
  have := hle h
  simp at this

theorem hyp_nzd_poly (F : HypAmbient) (h1 : constantCoeff F = 1) (a : Fin 5) (T : Finset (Fin 5))
    (ha : a ∉ T) (g : HypAmbient)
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
  · rw [hins]; exact hyp_notMem_of_constantCoeff F h1 _ (span_X_le_ker_constantCoeff _)
  · exact X_notMem_span_X_image a _ (by simpa using ha)

theorem hyp_mem_map_iff (F : HypAmbient) (T : Set (Fin 5)) (g : HypAmbient) :
    Ideal.Quotient.mk (Ideal.span {F}) g ∈ (Ideal.span (X '' T)).map (Ideal.Quotient.mk _) ↔
      g ∈ Ideal.span {F} ⊔ Ideal.span (X '' T) := by
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]

/-- Quotient-level non-zero-divisor: `y_a` is regular modulo `(y_t : t ∈ T)` for `a ∉ T`. -/
theorem hyp_nzd_quot (F : HypAmbient) (h1 : constantCoeff F = 1) (a : Fin 5) (T : Finset (Fin 5))
    (ha : a ∉ T) (y : HypChartRing F)
    (hy : hypX a * y ∈ Ideal.span ((fun k => (hypX k : HypChartRing F)) '' (T : Set (Fin 5)))) :
    y ∈ Ideal.span ((fun k => (hypX k : HypChartRing F)) '' (T : Set (Fin 5))) := by
  rw [hypChart_map_span] at hy ⊢
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, hyp_mem_map_iff] at hy
  rw [hyp_mem_map_iff]
  exact hyp_nzd_poly F h1 a T ha g hy

theorem list_getElem_notMem_take {α : Type} (l : List α) (hl : l.Nodup) (n : ℕ)
    (hn : n < l.length) : l[n] ∉ l.take n := by
  intro h
  obtain ⟨m, hm, hmn⟩ := List.getElem_of_mem h
  rw [List.length_take] at hm
  rw [List.getElem_take] at hmn
  have := (List.Nodup.getElem_inj_iff hl).mp hmn
  omega

/-- **Distinct coordinates form a weakly regular sequence** on the chart (any order). -/
theorem hyp_weaklyRegular (F : HypAmbient) (h1 : constantCoeff F = 1) (l : List (Fin 5))
    (hl : l.Nodup) :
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
  refine isRegular_quotient_map_mk _ _ _ (fun g hg => hyp_nzd_poly F h1 _ _ ?_ g hg)
  rw [List.mem_toFinset]
  exact list_getElem_notMem_take l hl n hn

/-! ## Intersections, radicality and the reduced triple-product fibre -/

theorem span_inf_span_of_nzd {A : Type} [CommRing A] (u z : A)
    (h : ∀ y, u * y ∈ Ideal.span {z} → y ∈ Ideal.span {z}) :
    Ideal.span {u} ⊓ Ideal.span {z} = Ideal.span {u * z} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hxu, hxz⟩ := Ideal.mem_inf.mp hx
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hxu
    have hd : d ∈ Ideal.span {z} := h d (by rw [mul_comm]; exact hxz)
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hd
    exact Ideal.mem_span_singleton'.mpr ⟨e, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_inf]
    exact ⟨Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _),
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩

theorem hyp_span_single (F : HypAmbient) (b : Fin 5) :
    Ideal.span {(hypX b : HypChartRing F)} =
      Ideal.span ((fun k => (hypX k : HypChartRing F)) '' (({b} : Finset (Fin 5)) : Set (Fin 5))) := by
  simp

theorem hyp_nzd_single (F : HypAmbient) (h1 : constantCoeff F = 1) (a b : Fin 5) (hab : a ≠ b)
    (y : HypChartRing F) (hy : hypX a * y ∈ Ideal.span {(hypX b : HypChartRing F)}) :
    y ∈ Ideal.span {(hypX b : HypChartRing F)} := by
  rw [hyp_span_single] at hy ⊢
  exact hyp_nzd_quot F h1 a {b} (by simpa using hab) y hy

/-- `(ya) ∩ (yb) ∩ (yc) = (ya yb yc)` for distinct coordinates. -/
theorem hyp_triple_inf (F : HypAmbient) (h1 : constantCoeff F = 1) (a b c : Fin 5) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    Ideal.span {(hypX a : HypChartRing F)} ⊓ Ideal.span {hypX b} ⊓ Ideal.span {hypX c} =
      Ideal.span {hypX a * hypX b * hypX c} := by
  rw [span_inf_span_of_nzd _ _ (hyp_nzd_single F h1 a b hab)]
  apply span_inf_span_of_nzd
  intro y hy
  refine hyp_nzd_single F h1 b c hbc y (hyp_nzd_single F h1 a c hac _ ?_)
  rw [← mul_assoc]; exact hy

theorem hyp_component_isRadical (F : HypAmbient) (hF : HypLogNondeg F) (a : Fin 5)
    (h0 : a ≠ 0) (h4 : a ≠ 4) : (Ideal.span {(hypX a : HypChartRing F)}).IsRadical := by
  have h := hypStratum_smooth F hF {a} (by simpa using h0.symm) (by simpa using h4.symm)
  rw [← hyp_span_single] at h
  letI : Algebra.Smooth ℂ (HypChartRing F ⧸ Ideal.span {(hypX a : HypChartRing F)}) := h
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr
    (isReduced_of_smooth (HypChartRing F ⧸ Ideal.span {hypX a}))

/-- **The triple-product fibre `ℂ[y] ⧸ (F, ya yb yc)` is reduced** (multiplicity one). -/
theorem hyp_fiber_isReduced (F : HypAmbient) (h1 : constantCoeff F = 1) (hF : HypLogNondeg F)
    (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha0 : a ≠ 0) (ha4 : a ≠ 4)
    (hb0 : b ≠ 0) (hb4 : b ≠ 4) (hc0 : c ≠ 0) (hc4 : c ≠ 4) :
    IsReduced (HypChartRing F ⧸ Ideal.span {(hypX a : HypChartRing F) * hypX b * hypX c}) := by
  rw [← hyp_triple_inf F h1 a b c hab hac hbc]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp
    (((hyp_component_isRadical F hF a ha0 ha4).inf (hyp_component_isRadical F hF b hb0 hb4)).inf
      (hyp_component_isRadical F hF c hc0 hc4))

/-! ## Intrinsic strict normal crossings at every prime -/

/-- Labelled components given by distinct toric coordinates: the stratum ideal of `S ⊆ L`. -/
theorem hyp_labels_sup (F : HypAmbient) {ι : Type} [DecidableEq ι] (L : Finset ι)
    (g : ι → HypChartRing F) (φ : ι → Fin 5) (hg : ∀ r ∈ L, g r = hypX (φ r)) (S : Finset ι)
    (hS : S ⊆ L) :
    (S.sup fun r => Ideal.span {g r}) =
      Ideal.span ((fun k => (hypX k : HypChartRing F)) ''
        ((S.image φ : Finset (Fin 5)) : Set (Fin 5))) := by
  rw [finset_sup_span_singleton, Finset.coe_image, Set.image_image]
  congr 1
  exact Set.image_congr (fun r hr => hg r (hS hr))

theorem hyp_labels_image_avoid {ι : Type} [DecidableEq ι] (L : Finset ι) (φ : ι → Fin 5)
    (h : ∀ r ∈ L, φ r ≠ 0 ∧ φ r ≠ 4) (S : Finset ι) (hS : S ⊆ L) :
    (0 : Fin 5) ∉ S.image φ ∧ (4 : Fin 5) ∉ S.image φ := by
  constructor
  · intro h0
    obtain ⟨r, hr, hr0⟩ := Finset.mem_image.mp h0
    exact (h r (hS hr)).1 hr0
  · intro h4
    obtain ⟨r, hr, hr4⟩ := Finset.mem_image.mp h4
    exact (h r (hS hr)).2 hr4

/-- **Every actual stratum quotient** `R ⧸ (g r : r ∈ S)`, `S ⊆ L`, is smooth over `ℂ`. -/
theorem hyp_labels_stratum_smooth (F : HypAmbient) (hF : HypLogNondeg F) {ι : Type}
    [DecidableEq ι] (L : Finset ι) (g : ι → HypChartRing F) (φ : ι → Fin 5)
    (h04 : ∀ r ∈ L, φ r ≠ 0 ∧ φ r ≠ 4) (hg : ∀ r ∈ L, g r = hypX (φ r)) (S : Finset ι)
    (hS : S ⊆ L) :
    Algebra.Smooth ℂ (HypChartRing F ⧸ (S.sup fun r => Ideal.span {g r})) := by
  rw [hyp_labels_sup F L g φ hg S hS]
  obtain ⟨h0, h4⟩ := hyp_labels_image_avoid L φ h04 S hS
  exact hypStratum_smooth F hF (S.image φ) h0 h4

set_option backward.isDefEq.respectTransparency false in
/-- **Exact dimension drop**: at every prime containing the stratum ideal of `S ⊆ L`, the local
dimension drops by exactly `|S|`. -/
theorem hyp_labels_dimDrop (F : HypAmbient) (h1 : constantCoeff F = 1) {ι : Type}
    [DecidableEq ι] (L : Finset ι) (g : ι → HypChartRing F) (φ : ι → Fin 5)
    (hφ : Set.InjOn φ L) (hg : ∀ r ∈ L, g r = hypX (φ r)) (S : Finset ι) (hS : S ⊆ L)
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
  exact dimDrop_of_weaklyRegular _ (hyp_weaklyRegular F h1 _ (Finset.nodup_toList _)) q
    (fun r hr => hq (Ideal.subset_span hr))

/-- **Strict SNC at EVERY prime** of a log-non-degenerate hypersurface chart, for any labelled
family of components whose local equations are distinct toric coordinates. -/
theorem hyp_isStrictNormalCrossingsAt (F : HypAmbient) (h1 : constantCoeff F = 1)
    (hF : HypLogNondeg F) {ι : Type} [DecidableEq ι] (L : Finset ι) (g : ι → HypChartRing F)
    (φ : ι → Fin 5) (hφ : Set.InjOn φ L) (h04 : ∀ r ∈ L, φ r ≠ 0 ∧ φ r ≠ 4)
    (hg : ∀ r ∈ L, g r = hypX (φ r)) (p : Ideal (HypChartRing F)) [p.IsPrime] :
    IsStrictNormalCrossingsAt L g p := by
  haveI := hypChart_smooth F hF
  refine isStrictNormalCrossingsAt_of_smooth (algebraMap ℂ _)
    (RingHom.smooth_algebraMap.mpr inferInstance) _ _ ?_ ?_ p
  · intro S hS q _ _
    haveI := hyp_labels_stratum_smooth F hF L g φ h04 hg S hS
    exact RingHom.smooth_algebraMap.mpr inferInstance
  · intro S hS q _ hq
    exact hyp_labels_dimDrop F h1 L g φ hφ hg S hS q hq

/-- Reducedness of a scheme covered by open immersions from reduced schemes. -/
theorem isReduced_of_jointlyCovering {X : AlgebraicGeometry.Scheme} {ι : Type}
    (Y : ι → AlgebraicGeometry.Scheme) (f : ∀ i, Y i ⟶ X)
    [∀ i, AlgebraicGeometry.IsOpenImmersion (f i)] [∀ i, AlgebraicGeometry.IsReduced (Y i)]
    (h : ∀ x, ∃ i y, f i y = x) : AlgebraicGeometry.IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨i, y, rfl⟩ := h x
    exact isReduced_of_injective _
      (CategoryTheory.asIso <| (f i).stalkMap y).commRingCatIsoToRingEquiv.injective
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk _

end
end E11Paper1.Chart4
