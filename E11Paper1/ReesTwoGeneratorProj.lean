module

public import Mathlib

@[expose] public section

/-!
# R-REES-GEOMETRIC-IDENTIFICATION, part 1: the graded Rees algebra of a two-generated ideal

For a commutative ring `R` and an ideal `I`, mathlib's `reesAlgebra I ⊆ R[X]` is the genuine Rees
algebra `⊕ₙ Iⁿ Tⁿ`.  Mathlib does not equip it with its grading, so we do it here:
`reesGrade I n` is the submodule of elements of the form `c Tⁿ` (necessarily `c ∈ Iⁿ`), and we
prove it is an internal direct sum decomposition, giving a `GradedAlgebra` instance.  Hence
mathlib's actual `AlgebraicGeometry.Proj (reesGrade I)` is available.

When `I = (f, g)` we prove:

* `rees_adjoin_eq_top`: the Rees algebra is generated over its degree-zero part by `fT, gT`;
* `reesAway_mem_adjoin`: the degree-zero localization `A_(fT)` is generated over `A₀` by `gT/fT`;
* `reesChartHom`: the canonical ring map `A_(fT) → R[1/f]` (`a Tⁿ/(fT)ⁿ ↦ a/fⁿ`), which is
  injective (`reesChartHom_injective`) with range exactly `R[g/f]` (`reesChartHom_mem_range_iff`).

Everything here is generic (no choice of `R`), and is specialized to the third-slope chart in
`BZeroReesBlowupCharts`.
-/

namespace E11Paper1
noncomputable section
open Polynomial HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

section grading

variable {R : Type} [CommRing R] (I : Ideal R)

/-- The degree `n` part of the Rees algebra: the elements `c Tⁿ`. -/
def reesGrade (n : ℕ) : Submodule R (reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap
    (LinearMap.range (Polynomial.monomial n : R →ₗ[R] R[X]))

variable {I} in
theorem mem_reesGrade {n : ℕ} {x : reesAlgebra I} :
    x ∈ reesGrade I n ↔ ∃ c, monomial n c = (x : R[X]) := Iff.rfl

variable {I} in
theorem reesGrade_eq_monomial {n : ℕ} {x : reesAlgebra I} (hx : x ∈ reesGrade I n) :
    (x : R[X]) = monomial n ((x : R[X]).coeff n) := by
  obtain ⟨c, hc⟩ := mem_reesGrade.1 hx
  rw [← hc, coeff_monomial_same]

instance reesGrade_gradedMonoid : SetLike.GradedMonoid (reesGrade I) where
  one_mem := ⟨1, by simp⟩
  mul_mem := by
    intro i j a b ha hb
    obtain ⟨c, hc⟩ := mem_reesGrade.1 ha
    obtain ⟨d, hd⟩ := mem_reesGrade.1 hb
    refine mem_reesGrade.2 ⟨c * d, ?_⟩
    rw [Subalgebra.coe_mul, ← hc, ← hd, monomial_mul_monomial]

theorem reesGrade_coe_coeff (d : DirectSum ℕ (fun i => reesGrade I i)) (n : ℕ) :
    ((DirectSum.coeAddMonoidHom (reesGrade I) d : reesAlgebra I) : R[X]).coeff n =
      (((d n : reesGrade I n) : reesAlgebra I) : R[X]).coeff n := by
  classical
  induction d using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : i = n
    · subst h; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne (β := fun i => ↥(reesGrade I i)) i n x (Ne.symm h)]
      rw [reesGrade_eq_monomial x.2, coeff_monomial, if_neg h]
      simp
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply]
    simp only [Subalgebra.coe_add, Submodule.coe_add, coeff_add] at *
    rw [hx, hy]

/-- The grading is an internal direct sum decomposition of the Rees algebra. -/
theorem reesGrade_isInternal : DirectSum.IsInternal (reesGrade I) := by
  classical
  constructor
  · intro d e h
    ext n : 1
    apply Subtype.ext
    apply Subtype.ext
    rw [reesGrade_eq_monomial (d n).2, reesGrade_eq_monomial (e n).2,
      ← reesGrade_coe_coeff I d n, ← reesGrade_coe_coeff I e n, h]
  · intro x
    refine ⟨∑ n ∈ (x : R[X]).support, DirectSum.of (fun i => reesGrade I i) n
      ⟨⟨monomial n ((x : R[X]).coeff n), (reesAlgebra.monomial_mem).2
        ((mem_reesAlgebra_iff I _).1 x.2 n)⟩, ⟨_, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    push_cast
    exact (as_sum_support (x : R[X])).symm

/-- **The canonical grading of the Rees algebra** `⊕ₙ Iⁿ Tⁿ`. -/
instance reesGradedAlgebra : GradedAlgebra (reesGrade I) :=
  { (reesGrade_isInternal I).chooseDecomposition with }

variable {I}

/-- The degree-one element `x T` of the Rees algebra (`x ∈ I`). -/
def reesT (x : R) (hx : x ∈ I) : reesAlgebra I :=
  ⟨monomial 1 x, reesAlgebra.monomial_mem.2 (by simpa using hx)⟩

theorem reesT_mem (x : R) (hx : x ∈ I) : reesT x hx ∈ reesGrade I 1 :=
  mem_reesGrade.2 ⟨x, rfl⟩

/-- The degree-zero element `c` of the Rees algebra. -/
def reesC (c : R) : reesGrade I 0 :=
  ⟨⟨monomial 0 c, reesAlgebra.monomial_mem.2 (by rw [pow_zero, Ideal.one_eq_top]; trivial)⟩,
    mem_reesGrade.2 ⟨c, rfl⟩⟩

@[simp] theorem reesC_coe (c : R) : (((reesC c : reesGrade I 0) : reesAlgebra I) : R[X]) =
    monomial 0 c := rfl

@[simp] theorem reesT_coe (x : R) (hx : x ∈ I) : ((reesT x hx : reesAlgebra I) : R[X]) =
    monomial 1 x := rfl

theorem reesGrade_zero_eq (c : reesGrade I 0) :
    c = reesC (((c : reesAlgebra I) : R[X]).coeff 0) := by
  apply Subtype.ext; apply Subtype.ext
  exact reesGrade_eq_monomial c.2

end grading

section generators

variable {R : Type} [CommRing R] {I : Ideal R}

theorem rees_monomial_mem_adjoin {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I)
    (hg : g ∈ I) (n : ℕ) : ∀ c ∈ I ^ n, ∃ y ∈ Algebra.adjoin (reesGrade I 0)
      (Set.range ![reesT f hf, reesT g hg]), (y : R[X]) = monomial n c := by
  set B := Algebra.adjoin (reesGrade I 0) (Set.range ![reesT f hf, reesT g hg])
  induction n with
  | zero =>
    intro c _
    exact ⟨algebraMap _ _ (reesC (I := I) c), Subalgebra.algebraMap_mem _ _, rfl⟩
  | succ n ih =>
    intro c hc
    rw [pow_succ] at hc
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro p hp q hq
      obtain ⟨y, hy, hy'⟩ := ih p hp
      rw [hI] at hq
      obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 hq
      refine ⟨y * (algebraMap _ _ (reesC (I := I) u) * reesT f hf +
        algebraMap _ _ (reesC (I := I) v) * reesT g hg),
        ?_, ?_⟩
      · exact B.mul_mem hy (B.add_mem
          (B.mul_mem (B.algebraMap_mem _) (Algebra.subset_adjoin ⟨0, rfl⟩))
          (B.mul_mem (B.algebraMap_mem _) (Algebra.subset_adjoin ⟨1, rfl⟩)))
      · rw [Subalgebra.coe_mul, hy', Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul]
        change monomial n p * (monomial 0 u * monomial 1 f + monomial 0 v * monomial 1 g) = _
        simp only [monomial_mul_monomial, ← map_add, zero_add]
    · rintro x y ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
      exact ⟨a + b, B.add_mem ha hb, by rw [Subalgebra.coe_add, ha', hb', map_add]⟩

/-- **The Rees algebra of `(f, g)` is generated over its degree-zero part by `fT, gT`.** -/
theorem rees_adjoin_eq_top {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I) (hg : g ∈ I) :
    Algebra.adjoin (reesGrade I 0) (Set.range ![reesT f hf, reesT g hg]) = ⊤ := by
  classical
  set B := Algebra.adjoin (reesGrade I 0) (Set.range ![reesT f hf, reesT g hg])
  rw [eq_top_iff]
  rintro x -
  have key : ∀ s : Finset ℕ, ∃ y ∈ B, (y : R[X]) =
      ∑ n ∈ s, monomial n ((x : R[X]).coeff n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, B.zero_mem, by simp⟩
    | insert a s ha ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      obtain ⟨z, hz, hz'⟩ := rees_monomial_mem_adjoin hI hf hg a _
        ((mem_reesAlgebra_iff I _).1 x.2 a)
      exact ⟨z + y, B.add_mem hz hy, by rw [Finset.sum_insert ha, Subalgebra.coe_add, hz', hy']⟩
  obtain ⟨y, hy, hy'⟩ := key (x : R[X]).support
  have : y = x := Subtype.ext (hy'.trans (as_sum_support (x : R[X])).symm)
  exact this ▸ hy

end generators

section awayGenerators

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ}
  [GradedRing 𝒜]

omit [CommRing A] [AddSubgroupClass σ A] [GradedRing 𝒜] in
theorem one_smul_one_mem {g : A} (hg : g ∈ 𝒜 1) : g ∈ 𝒜 (1 • 1) := by simpa using hg

/-- **Degree-zero localization of a ring generated by two degree-one elements**: `A_(f)` is
generated over `A₀` by `g/f`. -/
theorem away_mem_adjoin_of_two {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (hgen : Algebra.adjoin (𝒜 0) (Set.range ![f, g]) = ⊤) (x : Away 𝒜 f) :
    x ∈ Algebra.adjoin (𝒜 0) {Away.mk 𝒜 hf 1 g (one_smul_one_mem hg)} := by
  have hd : ∀ i, ![f, g] i ∈ 𝒜 (![1, 1] i) := by
    intro i; fin_cases i
    · exact hf
    · exact hg
  have hx := (Away.span_mk_prod_pow_eq_top hf ![f, g] hgen ![1, 1] hd).ge
    (Submodule.mem_top (x := x))
  refine (Submodule.span_le (p := (Algebra.adjoin (𝒜 0) _).toSubmodule)).2 ?_ hx
  rintro _ ⟨a, ai, hai, rfl⟩
  have hai' : ai 0 + ai 1 = a := by simpa [Fin.sum_univ_two] using hai
  have key : ∀ hp, Away.mk 𝒜 hf a (∏ i, ![f, g] i ^ ai i) hp =
      Away.mk 𝒜 hf 1 g (one_smul_one_mem hg) ^ ai 1 := by
    intro hp
    apply val_injective
    rw [val_pow, Away.val_mk, Away.val_mk, Localization.mk_pow, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow]
    rw [← hai']
    ring
  rw [SetLike.mem_coe, key]
  exact Subalgebra.pow_mem (Algebra.adjoin (𝒜 0) _) (Algebra.subset_adjoin (Set.mem_singleton _)) _

/-- Ring maps out of `A_(f)` are determined by their values on `A₀` and on `g/f`. -/
theorem away_ringHom_ext_of_two {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (hgen : Algebra.adjoin (𝒜 0) (Set.range ![f, g]) = ⊤) {T : Type*} [CommRing T]
    (φ ψ : Away 𝒜 f →+* T)
    (h0 : ∀ c : 𝒜 0, φ (algebraMap _ _ c) = ψ (algebraMap _ _ c))
    (h1 : φ (Away.mk 𝒜 hf 1 g (one_smul_one_mem hg)) =
      ψ (Away.mk 𝒜 hf 1 g (one_smul_one_mem hg))) : φ = ψ := by
  ext x
  have hx := away_mem_adjoin_of_two hf hg hgen x
  induction hx using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact h1
  | algebraMap c => exact h0 c
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

/-- On `A_(fg)`, the images of `g/f ∈ A_(f)` and `f/g ∈ A_(g)` are mutually inverse. -/
theorem awayMap_mk_mul_awayMap_mk {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    awayMap 𝒜 hg (rfl : f * g = f * g) (Away.mk 𝒜 hf 1 g (one_smul_one_mem hg)) *
      awayMap 𝒜 hf (mul_comm f g) (Away.mk 𝒜 hg 1 f (one_smul_one_mem hf)) = 1 := by
  apply val_injective
  rw [val_mul, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one, Localization.mk_mul,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
  ring

end awayGenerators

section chart

variable {R : Type} [CommRing R] {I : Ideal R}

/-- Evaluation `T ↦ 1/f` of the Rees algebra into `R[1/f]`. -/
def reesEval (f : R) : reesAlgebra I →+* Localization.Away f :=
  (eval₂RingHom (algebraMap R _) (IsLocalization.Away.invSelf f)).comp
    ((reesAlgebra I).val : reesAlgebra I →+* R[X])

theorem reesEval_apply (f : R) (x : reesAlgebra I) :
    reesEval f x = (x : R[X]).eval₂ (algebraMap R _) (IsLocalization.Away.invSelf f) := rfl

theorem reesEval_T (f : R) (hf : f ∈ I) : reesEval f (reesT f hf) = 1 := by
  rw [reesEval_apply, reesT_coe, eval₂_monomial, pow_one]
  exact IsLocalization.Away.mul_invSelf f

theorem reesEval_T' (f g : R) (hg : g ∈ I) :
    reesEval f (reesT g hg) = algebraMap R _ g * IsLocalization.Away.invSelf f := by
  rw [reesEval_apply, reesT_coe, eval₂_monomial, pow_one]

theorem reesEval_C (f c : R) :
    reesEval f ((reesC c : reesGrade I 0) : reesAlgebra I) = algebraMap R _ c := by
  rw [reesEval_apply, reesC_coe, eval₂_monomial, pow_zero, mul_one]

/-- **The canonical chart map** `A_(fT) → R[1/f]`, `a Tⁿ / (fT)ⁿ ↦ a / fⁿ`. -/
def reesChartHom (f : R) (hf : f ∈ I) :
    Away (reesGrade I) (reesT f hf) →+* Localization.Away f :=
  (IsLocalization.Away.lift (reesT f hf) (g := reesEval f)
    (by rw [reesEval_T]; exact isUnit_one)).comp
    (algebraMap (Away (reesGrade I) (reesT f hf)) (Localization.Away (reesT f hf)))

theorem reesChartHom_mk (f : R) (hf : f ∈ I) (n : ℕ) (a : reesAlgebra I)
    (ha : a ∈ reesGrade I (n • 1)) :
    reesChartHom f hf (Away.mk (reesGrade I) (reesT_mem f hf) n a ha) = reesEval f a := by
  have hu : IsUnit (reesEval f (reesT f hf)) := by rw [reesEval_T]; exact isUnit_one
  rw [reesChartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have h := congrArg (IsLocalization.Away.lift (reesT f hf) (g := reesEval f) hu)
    (IsLocalization.mk'_spec (Localization.Away (reesT f hf)) a
      ⟨reesT f hf ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩)
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
  simpa [reesEval_T] using h

theorem reesAway_algebraMap_eq_mk (f : R) (hf : f ∈ I) (c : reesGrade I 0) :
    fromZeroRingHom (reesGrade I) (Submonoid.powers (reesT f hf)) c =
      Away.mk (reesGrade I) (reesT_mem f hf) 0 c (by simp) := by
  apply val_injective
  rw [Away.val_mk]
  simp [fromZeroRingHom]

theorem reesChartHom_algebraMap (f : R) (hf : f ∈ I) (c : reesGrade I 0) :
    reesChartHom f hf (fromZeroRingHom (reesGrade I) (Submonoid.powers (reesT f hf)) c) =
      algebraMap R _ (((c : reesAlgebra I) : R[X]).coeff 0) := by
  rw [reesAway_algebraMap_eq_mk, reesChartHom_mk, reesGrade_zero_eq c, reesEval_C]
  simp

theorem reesChartHom_reesC (f : R) (hf : f ∈ I) (c : R) :
    reesChartHom f hf (fromZeroRingHom (reesGrade I) (Submonoid.powers (reesT f hf))
      (reesC (I := I) c)) = algebraMap R _ c := by
  rw [reesChartHom_algebraMap, reesC_coe, coeff_monomial_same]

/-- The element `gT/fT` of `A_(fT)`. -/
abbrev reesRatio (f g : R) (hf : f ∈ I) (hg : g ∈ I) : Away (reesGrade I) (reesT f hf) :=
  Away.mk (reesGrade I) (reesT_mem f hf) 1 (reesT g hg) (one_smul_one_mem (reesT_mem g hg))

theorem reesChartHom_ratio (f g : R) (hf : f ∈ I) (hg : g ∈ I) :
    reesChartHom f hf (reesRatio f g hf hg) =
      algebraMap R _ g * IsLocalization.Away.invSelf f := by
  rw [reesChartHom_mk, reesEval_T']

/-- **Injectivity of the chart map.** -/
theorem reesChartHom_injective (f : R) (hf : f ∈ I) : Function.Injective (reesChartHom f hf) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (reesGrade I) (reesT_mem f hf) x
  rw [reesChartHom_mk] at hx
  rw [reesEval_apply, reesGrade_eq_monomial ha, eval₂_monomial] at hx
  have hc : algebraMap R (Localization.Away f) (((a : reesAlgebra I) : R[X]).coeff (n • 1)) = 0 := by
    have hu : IsUnit (IsLocalization.Away.invSelf (S := Localization.Away f) f ^ (n • 1)) :=
      (IsUnit.of_mul_eq_one (algebraMap R _ f)
        (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf f)).pow _
    exact (hu.mul_left_eq_zero).1 hx
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 hc
  apply val_injective
  rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨reesT f hf ^ k, ⟨k, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, reesT_coe, reesGrade_eq_monomial ha,
    monomial_pow, monomial_mul_monomial]
  simp only [Subalgebra.coe_zero]
  rw [show f ^ k * ((a : reesAlgebra I) : R[X]).coeff (n • 1) = 0 from hk]
  simp

/-- The affine blow-up algebra `R[g/f] ⊆ R[1/f]`. -/
def reesChartAlgebra (f g : R) : Subalgebra R (Localization.Away f) :=
  Algebra.adjoin R {algebraMap R _ g * IsLocalization.Away.invSelf f}

/-- **Range of the chart map**: exactly `R[g/f]`. -/
theorem reesChartHom_mem_range_iff {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I)
    (hg : g ∈ I) (y : Localization.Away f) :
    y ∈ RingHom.range (R := Away (reesGrade I) (reesT f hf)) (reesChartHom f hf) ↔
      y ∈ reesChartAlgebra f g := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx := away_mem_adjoin_of_two (reesT_mem f hf) (reesT_mem g hg)
      (rees_adjoin_eq_top hI hf hg) x
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      rw [show Away.mk (reesGrade I) (reesT_mem f hf) 1 (reesT g hg) _ = reesRatio f g hf hg
        from rfl, reesChartHom_ratio]
      exact Algebra.subset_adjoin rfl
    | algebraMap c =>
      change reesChartHom f hf (fromZeroRingHom (reesGrade I)
        (Submonoid.powers (reesT f hf)) c) ∈ _
      rw [reesChartHom_algebraMap]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact ⟨reesRatio f g hf hg, reesChartHom_ratio f g hf hg⟩
    | algebraMap r => exact ⟨_, reesChartHom_reesC f hf r⟩
    | add a b _ _ ha hb => exact Subring.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subring.mul_mem _ ha hb

end chart

/-- If homogeneous `fᵢ` generate `A` over `A₀`, they span the irrelevant ideal (the argument of
mathlib's `Proj.iSup_basicOpen_eq_top'`, extracted as an ideal statement). -/
theorem irrelevant_le_span_of_adjoin {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {ι : Type*} (f : ι → A)
    (hfn : ∀ i, ∃ n, f i ∈ 𝒜 n) (hf : Algebra.adjoin (𝒜 0) (Set.range f) = ⊤) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range f) := by
  classical
  intro x hx
  convert_to x - GradedRing.projZeroRingHom 𝒜 x ∈ _
  · rw [GradedRing.projZeroRingHom_apply, ← GradedRing.proj_apply,
      (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hx, sub_zero]
  clear hx
  have := (eq_iff_iff.mp congr(x ∈ $hf)).mpr trivial
  induction this using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨n, hn⟩ := hfn i
    rw [GradedRing.projZeroRingHom_apply]
    by_cases hn' : n = 0
    · rw [DirectSum.decompose_of_mem_same 𝒜 (hn' ▸ hn), sub_self]
      exact zero_mem _
    · rw [DirectSum.decompose_of_mem_ne 𝒜 hn hn', sub_zero]
      exact Ideal.subset_span ⟨_, rfl⟩
  | algebraMap r =>
    convert zero_mem (Ideal.span _)
    rw [sub_eq_zero]
    exact (DirectSum.decompose_of_mem_same 𝒜 r.2).symm
  | add x y hx hy _ _ =>
    rw [map_add, add_sub_add_comm]
    exact add_mem ‹_› ‹_›
  | mul x y hx hy hx' hy' =>
    convert add_mem (Ideal.mul_mem_left _ x hy')
      (Ideal.mul_mem_right (GradedRing.projZeroRingHom 𝒜 y) _ hx') using 1
    rw [map_mul]
    ring

section scheme

open AlgebraicGeometry CategoryTheory

variable {R : Type} [CommRing R] (I : Ideal R)

/-- **The blow-up `Proj (⊕ₙ Iⁿ)`**: mathlib's actual `Proj` of the graded Rees algebra. -/
abbrev ReesBlowup : Scheme := Proj (reesGrade I)

/-- **The canonical map** `Proj (Rees I) → Spec A₀ → Spec R`. -/
def reesBlowupMap : ReesBlowup I ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (reesGrade I) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (reesGrade I 0)))

variable {I}

/-- The degree-one standard open chart `Spec A_(xT) → Proj`. -/
noncomputable def reesAwayι (x : R) (hx : x ∈ I) :
    Spec (CommRingCat.of (Away (reesGrade I) (reesT x hx))) ⟶ ReesBlowup I :=
  Proj.awayι (reesGrade I) (reesT x hx) (reesT_mem x hx) Nat.one_pos

instance (x : R) (hx : x ∈ I) : IsOpenImmersion (reesAwayι x hx) := by
  unfold reesAwayι; infer_instance

theorem reesAwayι_opensRange (x : R) (hx : x ∈ I) :
    (reesAwayι x hx).opensRange = Proj.basicOpen (reesGrade I) (reesT x hx) :=
  Proj.opensRange_awayι _ _ _ _

/-- **All-point cover**: the two degree-one standard opens `D₊(fT)`, `D₊(gT)` cover `Proj`. -/
theorem rees_basicOpen_cover {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I) (hg : g ∈ I)
    (x : ReesBlowup I) :
    x ∈ Proj.basicOpen (reesGrade I) (reesT f hf) ∨ x ∈ Proj.basicOpen (reesGrade I) (reesT g hg) := by
  have h := Proj.iSup_basicOpen_eq_top' (reesGrade I) ![reesT f hf, reesT g hg]
    (by intro i; fin_cases i
        · exact ⟨1, reesT_mem f hf⟩
        · exact ⟨1, reesT_mem g hg⟩) (rees_adjoin_eq_top hI hf hg)
  have hx : x ∈ (⊤ : (ReesBlowup I).Opens) := trivial
  rw [← h, TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨i, hi⟩ := hx
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- The cover in terms of the two chart immersions. -/
theorem rees_chart_cover {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I) (hg : g ∈ I)
    (x : ReesBlowup I) :
    (∃ y, reesAwayι f hf y = x) ∨ (∃ y, reesAwayι g hg y = x) := by
  rcases rees_basicOpen_cover hI hf hg x with h | h
  · rw [← reesAwayι_opensRange] at h; exact Or.inl h
  · rw [← reesAwayι_opensRange] at h; exact Or.inr h

/-- The two standard opens meet exactly in `D₊(fT · gT)`. -/
theorem rees_basicOpen_inter (f g : R) (hf : f ∈ I) (hg : g ∈ I) :
    Proj.basicOpen (reesGrade I) (reesT f hf) ⊓ Proj.basicOpen (reesGrade I) (reesT g hg) =
      Proj.basicOpen (reesGrade I) (reesT f hf * reesT g hg) :=
  (Proj.basicOpen_mul _ _ _).symm

theorem reesT_deg_fin {f g : R} (hf : f ∈ I) (hg : g ∈ I) :
    ∀ i, ![reesT f hf, reesT g hg] i ∈ reesGrade I ((fun _ : Fin 2 => 1) i) := by
  intro i; fin_cases i
  · exact reesT_mem f hf
  · exact reesT_mem g hg

/-- **The two-chart open cover of the actual `Proj`** by `Spec A_(fT)`, `Spec A_(gT)`. -/
noncomputable def reesTwoCover {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I) (hg : g ∈ I) :
    (ReesBlowup I).OpenCover :=
  (Proj.affineOpenCoverOfIrrelevantLESpan (reesGrade I) ![reesT f hf, reesT g hg]
    (reesT_deg_fin hf hg) (fun _ => Nat.one_pos)
    (irrelevant_le_span_of_adjoin _ _ (fun i => ⟨1, reesT_deg_fin hf hg i⟩)
      (rees_adjoin_eq_top hI hf hg))).openCover

theorem reesTwoCover_f0 {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I) (hg : g ∈ I) :
    (reesTwoCover hI hf hg).f (0 : Fin 2) = reesAwayι f hf := rfl

theorem reesTwoCover_f1 {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I) (hg : g ∈ I) :
    (reesTwoCover hI hf hg).f (1 : Fin 2) = reesAwayι g hg := rfl

/-- Morphisms out of the actual `Proj` agreeing on both standard charts are equal. -/
theorem rees_hom_ext {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I) (hg : g ∈ I)
    {Y : Scheme} (a b : ReesBlowup I ⟶ Y) (h₁ : reesAwayι f hf ≫ a = reesAwayι f hf ≫ b)
    (h₂ : reesAwayι g hg ≫ a = reesAwayι g hg ≫ b) : a = b := by
  apply (reesTwoCover hI hf hg).hom_ext
  intro i
  change Fin 2 at i
  fin_cases i
  · exact h₁
  · exact h₂

/-- The chart transition `A_(fT) → A_((fT)(gT))`. -/
noncomputable abbrev reesAwayMapL (f g : R) (hf : f ∈ I) (hg : g ∈ I) :
    Away (reesGrade I) (reesT f hf) →+* Away (reesGrade I) (reesT f hf * reesT g hg) :=
  awayMap (reesGrade I) (reesT_mem g hg) rfl

/-- The chart transition `A_(gT) → A_((fT)(gT))`. -/
noncomputable abbrev reesAwayMapR (f g : R) (hf : f ∈ I) (hg : g ∈ I) :
    Away (reesGrade I) (reesT g hg) →+* Away (reesGrade I) (reesT f hf * reesT g hg) :=
  awayMap (reesGrade I) (reesT_mem f hf) (mul_comm _ _)

theorem rees_pullback_fst_eq_snd {x : R} (hx : x ∈ I) :
    Limits.pullback.fst (reesAwayι x hx) (reesAwayι x hx) =
      Limits.pullback.snd (reesAwayι x hx) (reesAwayι x hx) := by
  rw [← cancel_mono (reesAwayι x hx)]
  exact Limits.pullback.condition

/-- **Gluing morphisms out of the actual `Proj`** from the two standard charts, given agreement on
the actual intersection `Spec A_((fT)(gT))`. -/
noncomputable def reesGlueMorphisms {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I)
    (hg : g ∈ I) {Y : Scheme} (Gf : Spec (CommRingCat.of (Away (reesGrade I) (reesT f hf))) ⟶ Y)
    (Gg : Spec (CommRingCat.of (Away (reesGrade I) (reesT g hg))) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (reesAwayMapL f g hf hg)) ≫ Gf =
      Spec.map (CommRingCat.ofHom (reesAwayMapR f g hf hg)) ≫ Gg) : ReesBlowup I ⟶ Y :=
  (reesTwoCover hI hf hg).glueMorphisms (fun (i : Fin 2) => match i with
    | 0 => Gf
    | 1 => Gg) (by
      intro i j
      change Fin 2 at i j
      fin_cases i <;> fin_cases j
      · exact congrArg (· ≫ Gf) (rees_pullback_fst_eq_snd hf)
      · show Limits.pullback.fst (Proj.awayι (reesGrade I) (reesT f hf) (reesT_mem f hf) Nat.one_pos)
            (Proj.awayι (reesGrade I) (reesT g hg) (reesT_mem g hg) Nat.one_pos) ≫ Gf =
          Limits.pullback.snd (Proj.awayι (reesGrade I) (reesT f hf) (reesT_mem f hf) Nat.one_pos)
            (Proj.awayι (reesGrade I) (reesT g hg) (reesT_mem g hg) Nat.one_pos) ≫ Gg
        rw [← cancel_epi (Proj.pullbackAwayιIso (reesGrade I) (reesT_mem f hf) Nat.one_pos
          (reesT_mem g hg) Nat.one_pos rfl).inv]
        rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
        exact h
      · show Limits.pullback.fst (Proj.awayι (reesGrade I) (reesT g hg) (reesT_mem g hg) Nat.one_pos)
            (Proj.awayι (reesGrade I) (reesT f hf) (reesT_mem f hf) Nat.one_pos) ≫ Gg =
          Limits.pullback.snd (Proj.awayι (reesGrade I) (reesT g hg) (reesT_mem g hg) Nat.one_pos)
            (Proj.awayι (reesGrade I) (reesT f hf) (reesT_mem f hf) Nat.one_pos) ≫ Gf
        rw [← cancel_epi (Proj.pullbackAwayιIso (reesGrade I) (reesT_mem g hg) Nat.one_pos
          (reesT_mem f hf) Nat.one_pos (mul_comm (reesT f hf) (reesT g hg))).inv]
        rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
        exact h.symm
      · exact congrArg (· ≫ Gg) (rees_pullback_fst_eq_snd hg))

theorem reesAwayι_glueMorphisms_f {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I)
    (hg : g ∈ I) {Y : Scheme} (Gf : Spec (CommRingCat.of (Away (reesGrade I) (reesT f hf))) ⟶ Y)
    (Gg : Spec (CommRingCat.of (Away (reesGrade I) (reesT g hg))) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (reesAwayMapL f g hf hg)) ≫ Gf =
      Spec.map (CommRingCat.ofHom (reesAwayMapR f g hf hg)) ≫ Gg) :
    reesAwayι f hf ≫ reesGlueMorphisms hI hf hg Gf Gg h = Gf :=
  (reesTwoCover hI hf hg).ι_glueMorphisms _ _ (0 : Fin 2)

theorem reesAwayι_glueMorphisms_g {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I)
    (hg : g ∈ I) {Y : Scheme} (Gf : Spec (CommRingCat.of (Away (reesGrade I) (reesT f hf))) ⟶ Y)
    (Gg : Spec (CommRingCat.of (Away (reesGrade I) (reesT g hg))) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (reesAwayMapL f g hf hg)) ≫ Gf =
      Spec.map (CommRingCat.ofHom (reesAwayMapR f g hf hg)) ≫ Gg) :
    reesAwayι g hg ≫ reesGlueMorphisms hI hf hg Gf Gg h = Gg :=
  (reesTwoCover hI hf hg).ι_glueMorphisms _ _ (1 : Fin 2)

/-- The transitions into the intersection chart, composed with its immersion, are the two chart
immersions. -/
theorem reesAwayMapL_awayι (f g : R) (hf : f ∈ I) (hg : g ∈ I) :
    Spec.map (CommRingCat.ofHom (reesAwayMapL f g hf hg)) ≫ reesAwayι f hf =
      Proj.awayι (reesGrade I) (reesT f hf * reesT g hg)
        (SetLike.mul_mem_graded (reesT_mem f hf) (reesT_mem g hg)) (by norm_num) :=
  Proj.SpecMap_awayMap_awayι _ _ _ _ _

theorem reesAwayMapR_awayι (f g : R) (hf : f ∈ I) (hg : g ∈ I) :
    Spec.map (CommRingCat.ofHom (reesAwayMapR f g hf hg)) ≫ reesAwayι g hg =
      Proj.awayι (reesGrade I) (reesT f hf * reesT g hg)
        (SetLike.mul_mem_graded (reesT_mem f hf) (reesT_mem g hg)) (by norm_num) :=
  Proj.SpecMap_awayMap_awayι _ _ _ _ _

end scheme

end
end E11Paper1
