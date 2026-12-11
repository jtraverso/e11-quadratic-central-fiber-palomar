module

public import Mathlib

@[expose] public section

/-!
# Smooth algebras over a field are integrally closed in their total quotient rings

This is a checked internal theorem (not an assumption): if `A` is a smooth algebra over a field
`k`, then for every non-zero-divisor `m` of `A`, every element of `A[1/m]` integral over `A` lies
in `A`; consequently `A` is integrally closed in every localization at a submonoid of
non-zero-divisors, in particular in its total quotient ring `FractionRing A`
(no domain hypothesis is used).

The proof uses mathlib's local structure theorem for smooth algebras (locally standard étale
over a polynomial ring), mathlib's theorem that smooth base change commutes with integral
closure, normality of polynomial rings (unique factorisation), finiteness of étale algebras over
a field, and a local-to-global colon-ideal argument.
-/

namespace E11Paper1
noncomputable section
open TensorProduct

/-- If `R` is integrally closed in `B` and `S` is smooth over `R`, every element of
`S ⊗[R] B` integral over `S` comes from `S`. -/
theorem smooth_tensor_integral_mem_range {R S B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing B] [Algebra R B] [Algebra.Smooth R S] (h : integralClosure R B = ⊥)
    {y : S ⊗[R] B} (hy : IsIntegral S y) : ∃ s : S, algebraMap S (S ⊗[R] B) s = y := by
  obtain ⟨x, hx⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S)
    (B := B)).2 ⟨y, hy⟩
  have key : ∀ x : S ⊗[R] integralClosure R B, ∃ s : S,
      algebraMap S (S ⊗[R] B) s = (TensorProduct.toIntegralClosure R S B x).1 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul s c =>
      have hc : (c : B) ∈ (⊥ : Subalgebra R B) := h ▸ c.2
      obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hc
      refine ⟨r • s, ?_⟩
      simp only [TensorProduct.toIntegralClosure, ← hr, Algebra.TensorProduct.algebraMap_apply,
        AlgHom.coe_codRestrict, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Subalgebra.coe_val]
      rw [Algebra.algebraMap_eq_smul_one r, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, Subalgebra.coe_add, ha, hb]⟩
  obtain ⟨s, hs⟩ := key x
  exact ⟨s, by rw [hs, hx]⟩

theorem tensor_algebraMap_injective_of_flat {P B K : Type*} [CommRing P] [CommRing B]
    [Algebra P B] [CommRing K] [Algebra P K] [Module.Flat P B]
    (hK : Function.Injective (algebraMap P K)) :
    Function.Injective (algebraMap B (B ⊗[P] K)) := by
  have h : ⇑(algebraMap B (B ⊗[P] K)) =
      ⇑(LinearMap.lTensor B (Algebra.linearMap P K)) ∘ ⇑(TensorProduct.rid P B).symm := by
    funext b
    simp [Algebra.TensorProduct.algebraMap_apply]
  rw [h]
  exact (Module.Flat.lTensor_preserves_injective_linearMap _ hK).comp
    (TensorProduct.rid P B).symm.injective

theorem tensor_mem_nonZeroDivisors_of_flat {P B K : Type*} [CommRing P] [CommRing B]
    [Algebra P B] [CommRing K] [Algebra P K] [Module.Flat P K] {m : B}
    (hm : m ∈ nonZeroDivisors B) :
    algebraMap B (B ⊗[P] K) m ∈ nonZeroDivisors (B ⊗[P] K) := by
  have hinj : Function.Injective (LinearMap.rTensor K (LinearMap.mulLeft P m)) := by
    apply Module.Flat.rTensor_preserves_injective_linearMap
    intro x y hxy
    have : (x - y) * m = 0 := by
      simp only [LinearMap.mulLeft_apply] at hxy
      rw [sub_mul, mul_comm x, mul_comm y, hxy, sub_self]
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hm _ this)
  have h : ∀ x : B ⊗[P] K, x * algebraMap B (B ⊗[P] K) m =
      LinearMap.rTensor K (LinearMap.mulLeft P m) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b k => simp [Algebra.TensorProduct.algebraMap_apply, mul_comm]
    | add x y hx hy => rw [add_mul, hx, hy, map_add]
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
  rw [h] at hx
  exact hinj (by rw [hx, map_zero])

/-- A lift out of a localization away from `m` is injective when the base map is. -/
theorem away_lift_injective {B T : Type*} [CommRing B] [CommRing T] (m : B) (g : B →+* T)
    (hg : Function.Injective g) (hu : IsUnit (g m)) :
    Function.Injective (IsLocalization.Away.lift m (S := Localization.Away m) hu) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers m) x
  rw [IsLocalization.Away.lift, IsLocalization.lift_mk'] at hx
  have hb : g b = 0 := (Units.mul_left_eq_zero _).mp hx
  show IsLocalization.mk' _ b s = 0
  rw [hg (hb.trans (map_zero g).symm), IsLocalization.mk'_zero]

/-- **Local case.** An étale algebra `B` over a normal domain `P` is integrally closed in
`B[1/m]` for every non-zero-divisor `m`. -/
theorem etale_integral_away_mem_range {P B : Type*} [CommRing P] [IsDomain P]
    [IsIntegrallyClosed P] [CommRing B] [Algebra P B] [Algebra.Etale P B] (m : B)
    (hm : m ∈ nonZeroDivisors B) {z : Localization.Away m} (hz : IsIntegral B z) :
    ∃ b : B, algebraMap B _ b = z := by
  let K := FractionRing P
  have hbot : integralClosure P K = ⊥ := IsIntegrallyClosed.integralClosure_eq_bot P K
  haveI : Module.Flat P K := IsLocalization.flat K (nonZeroDivisors P)
  have hmT := tensor_mem_nonZeroDivisors_of_flat (P := P) (K := K) hm
  have hunit : IsUnit (algebraMap B (B ⊗[P] K) m) := by
    let e := (Algebra.TensorProduct.comm P B K).toRingEquiv
    have he : e (algebraMap B (B ⊗[P] K) m) ∈ nonZeroDivisors (K ⊗[P] B) := by
      refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
      have : e.symm x * algebraMap B (B ⊗[P] K) m = 0 := by
        apply e.injective
        rw [map_mul, RingEquiv.apply_symm_apply, hx, map_zero]
      have := mem_nonZeroDivisors_iff_right.mp hmT _ this
      simpa using congrArg e this
    haveI : Module.Free K (K ⊗[P] B) := Module.Free.of_divisionRing K _
    haveI : Module.Finite K (K ⊗[P] B) := Algebra.FormallyUnramified.finite_of_free _ _
    have hu := IsArtinianRing.isUnit_of_nonZeroDivisor_of_isIntegral' (R := K) he
    simpa using hu.map e.symm.toRingHom
  have hinj : Function.Injective (algebraMap B (B ⊗[P] K)) :=
    tensor_algebraMap_injective_of_flat (IsFractionRing.injective P K)
  let φ : Localization.Away m →ₐ[B] B ⊗[P] K :=
    { IsLocalization.Away.lift m (S := Localization.Away m) hunit with
      commutes' := fun b => IsLocalization.Away.lift_eq m hunit b }
  have hφ : Function.Injective φ := away_lift_injective m _ hinj hunit
  obtain ⟨s, hs⟩ := smooth_tensor_integral_mem_range hbot (hz.map φ)
  refine ⟨s, hφ ?_⟩
  rw [φ.commutes, hs]

/-- Localization away from `f` preserves non-zero-divisors. -/
theorem mem_nonZeroDivisors_algebraMap_away {A : Type*} [CommRing A] (f : A) {m : A}
    (hm : m ∈ nonZeroDivisors A) :
    algebraMap A (Localization.Away f) m ∈ nonZeroDivisors (Localization.Away f) := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) x
  rw [← IsLocalization.mk'_one (M := Submonoid.powers f), ← IsLocalization.mk'_mul, mul_one,
    IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  have : (c * b) * m = 0 := by rw [← hc]; ring
  have := mem_nonZeroDivisors_iff_right.mp hm _ this
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨c, this⟩

/-- **Global case.** A smooth algebra over a field is integrally closed in `A[1/m]` for every
non-zero-divisor `m`. -/
theorem smooth_integral_away_mem_range {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] (m : A) (hm : m ∈ nonZeroDivisors A) {z : Localization.Away m}
    (hz : IsIntegral A z) : ∃ a : A, algebraMap A _ a = z := by
  classical
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers m) z
  obtain ⟨k₀, hk₀⟩ := s.2
  let J : Ideal A := Submodule.comap (LinearMap.mulRight A a) (Ideal.span {(s : A)})
  have hJmem : ∀ x : A, x ∈ J ↔ x * a ∈ Ideal.span {(s : A)} := fun x => Iff.rfl
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨f, hfM, n, _, _, _⟩ :=
      Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (S := A) (p := M)
    let B := Localization.Away f
    let m' : B := algebraMap A B m
    have hm' : m' ∈ nonZeroDivisors B := mem_nonZeroDivisors_algebraMap_away f hm
    let ψ : Localization.Away m →ₐ[A] Localization.Away m' :=
      { IsLocalization.Away.map (Localization.Away m) (Localization.Away m') (algebraMap A B) m
        with
        commutes' := fun x => by
          simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
            MonoidHom.coe_coe]
          rw [IsLocalization.Away.map, IsLocalization.map_eq,
            IsScalarTower.algebraMap_apply A B (Localization.Away m')] }
    have hzA : IsIntegral A (ψ (IsLocalization.mk' _ a s)) := hz.map ψ
    have hzB : IsIntegral B (ψ (IsLocalization.mk' _ a s)) := hzA.tower_top
    obtain ⟨b, hb⟩ := etale_integral_away_mem_range (P := MvPolynomial (Fin n) k) m' hm' hzB
    have hψ : ψ (IsLocalization.mk' _ a s) =
        IsLocalization.mk' (Localization.Away m') (algebraMap A B a)
          (⟨m' ^ k₀, k₀, rfl⟩ : Submonoid.powers m') := by
      change IsLocalization.Away.map _ _ _ m _ = _
      rw [IsLocalization.Away.map, IsLocalization.map_mk']
      congr 1
      ext
      simp [m', ← hk₀]
    rw [hψ, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at hb
    have hinjB : Function.Injective (algebraMap B (Localization.Away m')) :=
      IsLocalization.injective _ (Submonoid.powers_le.mpr hm')
    have hB := hinjB hb
    obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) b
    obtain ⟨j, hj⟩ := t.2
    have hB' : algebraMap A B (c * s) = algebraMap A B (a * t) := by
      rw [map_mul, map_mul, ← IsLocalization.mk'_spec B c t, ← hB, ← hk₀]
      simp only [m', map_pow]
      ring
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) B).mp hB'
    obtain ⟨i, hi⟩ := u.2
    have hmem : (u : A) * t ∈ J := by
      rw [hJmem]
      have e : (u : A) * t * a = u * c * s := by
        rw [mul_assoc, mul_assoc, mul_comm (t : A) a, hu]
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hfpow : f ^ (i + j) ∈ M := by
      rw [pow_add]
      have := hJM hmem
      simpa [← hi, ← hj] using this
    exact hfM (hM.isPrime.mem_of_pow_mem _ hfpow)
  have ha : a ∈ Ideal.span {(s : A)} := by
    have h1 : (1 : A) ∈ J := by
      rw [hJ]
      exact Submodule.mem_top
    rw [hJmem, one_mul] at h1
    exact h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  refine ⟨c, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, hc]

/-- `A` is integrally closed in `A[1/m]` for every non-zero-divisor `m` (no domain hypothesis). -/
def AwayIntegrallyClosed (A : Type*) [CommRing A] : Prop :=
  ∀ m ∈ nonZeroDivisors A, ∀ z : Localization.Away m, IsIntegral A z →
    ∃ a : A, algebraMap A _ a = z

theorem awayIntegrallyClosed_of_smooth (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] : AwayIntegrallyClosed A :=
  fun m hm _ hz => smooth_integral_away_mem_range (k := k) m hm hz

/-- From the `Away` form to integral closedness in any localization at non-zero-divisors,
in particular in the total quotient ring `FractionRing A`. -/
theorem AwayIntegrallyClosed.isIntegrallyClosedIn {A : Type*} [CommRing A]
    (hA : AwayIntegrallyClosed A) (K : Type*) [CommRing K] [Algebra A K] (M : Submonoid A)
    (hM : M ≤ nonZeroDivisors A) [IsLocalization M K] : IsIntegrallyClosedIn A K := by
  refine isIntegrallyClosedIn_iff.mpr ⟨IsLocalization.injective K hM, fun {z} hz => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  have hsu : IsUnit (algebraMap A K s) := IsLocalization.map_units K s
  let φ : Localization.Away (s : A) →ₐ[A] K :=
    { IsLocalization.Away.lift (s : A) (S := Localization.Away (s : A)) hsu with
      commutes' := fun x => IsLocalization.Away.lift_eq (s : A) hsu x }
  have hφ : Function.Injective φ :=
    away_lift_injective (s : A) _ (IsLocalization.injective K hM) hsu
  let z0 : Localization.Away (s : A) :=
    IsLocalization.mk' _ a (⟨s, 1, pow_one _⟩ : Submonoid.powers (s : A))
  have hz0 : φ z0 = IsLocalization.mk' K a s := by
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← φ.commutes, ← map_mul, ← φ.commutes]
    congr 1
    exact IsLocalization.mk'_spec _ a (⟨s, 1, pow_one _⟩ : Submonoid.powers (s : A))
  have hint : IsIntegral A z0 := (isIntegral_algHom_iff φ hφ).mp (hz0 ▸ hz)
  obtain ⟨c, hc⟩ := hA s (hM s.2) z0 hint
  refine ⟨c, ?_⟩
  change _ = IsLocalization.mk' K a s
  rw [← hz0, ← hc, φ.commutes]

/-- **Divisor descent.** If `b` is a non-zero-divisor, `A` is integrally closed in `A[1/b]`,
and `A[1/b]` has the `Away` property, then so does `A`. -/
theorem AwayIntegrallyClosed.of_away {A : Type*} [CommRing A] (b : A)
    (hb : b ∈ nonZeroDivisors A)
    (hloc : ∀ z : Localization.Away b, IsIntegral A z → ∃ a : A, algebraMap A _ a = z)
    (hB : AwayIntegrallyClosed (Localization.Away b)) : AwayIntegrallyClosed A := by
  intro m hm z hz
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers m) z
  obtain ⟨k₀, hk₀⟩ := s.2
  let B := Localization.Away b
  let m' : B := algebraMap A B m
  have hm' : m' ∈ nonZeroDivisors B := mem_nonZeroDivisors_algebraMap_away b hm
  let ψ : Localization.Away m →ₐ[A] Localization.Away m' :=
    { IsLocalization.Away.map (Localization.Away m) (Localization.Away m') (algebraMap A B) m
      with
      commutes' := fun x => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe]
        rw [IsLocalization.Away.map, IsLocalization.map_eq,
          IsScalarTower.algebraMap_apply A B (Localization.Away m')] }
  have hzA : IsIntegral A (ψ (IsLocalization.mk' _ a s)) := hz.map ψ
  have hzB : IsIntegral B (ψ (IsLocalization.mk' _ a s)) := hzA.tower_top
  obtain ⟨y, hy⟩ := hB m' hm' _ hzB
  have hinjB : Function.Injective (algebraMap B (Localization.Away m')) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hm')
  let ι : B →ₐ[A] Localization.Away m' := IsScalarTower.toAlgHom A B _
  have hyA : IsIntegral A y := (isIntegral_algHom_iff ι hinjB).mp (by
    change IsIntegral A (algebraMap B _ y)
    rw [hy]; exact hzA)
  obtain ⟨r, hr⟩ := hloc y hyA
  have hψ : ψ (IsLocalization.mk' _ a s) =
      IsLocalization.mk' (Localization.Away m') (algebraMap A B a)
        (⟨m' ^ k₀, k₀, rfl⟩ : Submonoid.powers m') := by
    change IsLocalization.Away.map _ _ _ m _ = _
    rw [IsLocalization.Away.map, IsLocalization.map_mk']
    congr 1
    ext
    simp [m', ← hk₀]
  rw [hψ, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at hy
  have h1 : y * m' ^ k₀ = algebraMap A B a := hinjB hy
  rw [← hr] at h1
  have h1' : algebraMap A B (r * m ^ k₀) = algebraMap A B a := by
    rw [map_mul, map_pow]; exact h1
  have hinjA : Function.Injective (algebraMap A B) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hb)
  have h2 := hinjA h1'
  refine ⟨r, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, ← hk₀]
  exact congrArg _ h2

end
end E11Paper1
