module

public import Mathlib

@[expose] public section

/-!
# A complete intersection with a singular equation is not formally smooth

Let `P` be a formally smooth `R`-algebra, `J ⊆ P` an ideal and `f ∈ P` such that `f` is
a nonzerodivisor modulo `J` (`a * f ∈ J → a ∈ J`).  Let `P → K` be a point (a map to a
nontrivial `P`-algebra) killing `J` and `f`.  If every `P`-linear map `Ω[P⁄R] → K` kills
`d f` (the differential of `f` vanishes at the point), then `P ⧸ (J ⊔ (f))` is NOT
formally smooth over `R`.

This generalizes `not_formallySmooth_quotient_of_singular_point` (the case `J = ⊥`) and is
proved from `Algebra.FormallySmooth.iff_split_injection`: the conormal class of `f` is
detected by the functional `j + a f ↦ a(point)`, while its image `df` is zero at the point.
-/

namespace E11Paper1

noncomputable section

open KaehlerDifferential

section Generic

variable {R P K : Type*} [CommRing R] [CommRing P] [Algebra R P]
  [CommRing K] [Algebra P K]

theorem exists_decomp_of_mem_sup_span {J : Ideal P} {f x : P}
    (hx : x ∈ J ⊔ Ideal.span ({f} : Set P)) : ∃ a : P, x - a * f ∈ J := by
  obtain ⟨j, hj, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  exact ⟨a, by simpa using hj⟩

/-- The coefficient of `f` in a decomposition `x = j + a f`. -/
def regularPairCoeff (J : Ideal P) (f : P) (x : ↥(J ⊔ Ideal.span ({f} : Set P))) : P :=
  Classical.choose (exists_decomp_of_mem_sup_span x.2)

theorem regularPairCoeff_spec (J : Ideal P) (f : P) (x : ↥(J ⊔ Ideal.span ({f} : Set P))) :
    (x : P) - regularPairCoeff J f x * f ∈ J :=
  Classical.choose_spec (exists_decomp_of_mem_sup_span x.2)

/-- Uniqueness of the coefficient at the point. -/
theorem regularPair_coeff_unique (J : Ideal P) (f : P)
    (hJ : ∀ j ∈ J, algebraMap P K j = 0) (hreg : ∀ a : P, a * f ∈ J → a ∈ J)
    (x : P) (a b : P) (ha : x - a * f ∈ J) (hb : x - b * f ∈ J) :
    algebraMap P K a = algebraMap P K b := by
  have h : (a - b) * f ∈ J := by
    have := J.sub_mem hb ha
    have e : x - b * f - (x - a * f) = (a - b) * f := by ring
    rwa [e] at this
  have := hJ _ (hreg _ h)
  rw [map_sub] at this
  exact sub_eq_zero.mp this

/-- The `P`-linear functional `J ⊔ (f) → K`, `j + a f ↦ a(point)`. -/
def regularPairPointFunctional (J : Ideal P) (f : P)
    (hJ : ∀ j ∈ J, algebraMap P K j = 0) (hreg : ∀ a : P, a * f ∈ J → a ∈ J) :
    ↥(J ⊔ Ideal.span ({f} : Set P)) →ₗ[P] K where
  toFun x := algebraMap P K (regularPairCoeff J f x)
  map_add' x y := by
    rw [← map_add]
    apply regularPair_coeff_unique J f hJ hreg (x + y : P)
    · exact regularPairCoeff_spec J f (x + y)
    · have := J.add_mem (regularPairCoeff_spec J f x) (regularPairCoeff_spec J f y)
      have e : (x : P) - regularPairCoeff J f x * f + ((y : P) - regularPairCoeff J f y * f) =
          ((x + y : ↥(J ⊔ Ideal.span ({f} : Set P))) : P) -
            (regularPairCoeff J f x + regularPairCoeff J f y) * f := by
        simp only [Submodule.coe_add]; ring
      rwa [e] at this
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.smul_def, ← map_mul]
    apply regularPair_coeff_unique J f hJ hreg ((r • x : ↥(J ⊔ Ideal.span ({f} : Set P))) : P)
    · exact regularPairCoeff_spec J f (r • x)
    · have := J.mul_mem_left r (regularPairCoeff_spec J f x)
      have e : r * ((x : P) - regularPairCoeff J f x * f) =
          ((r • x : ↥(J ⊔ Ideal.span ({f} : Set P))) : P) - (r * regularPairCoeff J f x) * f := by
        simp only [Submodule.coe_smul, smul_eq_mul]; ring
      rwa [e] at this

theorem regularPairPointFunctional_apply (J : Ideal P) (f : P)
    (hJ : ∀ j ∈ J, algebraMap P K j = 0) (hreg : ∀ a : P, a * f ∈ J → a ∈ J)
    (x : ↥(J ⊔ Ideal.span ({f} : Set P))) (a : P) (ha : (x : P) - a * f ∈ J) :
    regularPairPointFunctional J f hJ hreg x = algebraMap P K a :=
  regularPair_coeff_unique J f hJ hreg x _ _ (regularPairCoeff_spec J f x) ha

/-- The functional descends to the conormal module when the point kills `J` and `f`. -/
def regularPairCotangentFunctional (J : Ideal P) (f : P)
    (hJ : ∀ j ∈ J, algebraMap P K j = 0) (hf : algebraMap P K f = 0)
    (hreg : ∀ a : P, a * f ∈ J → a ∈ J) :
    (J ⊔ Ideal.span ({f} : Set P)).Cotangent →ₗ[P] K :=
  Submodule.liftQ _ (regularPairPointFunctional J f hJ hreg) (by
    rw [Submodule.smul_le]
    intro r hr n _
    rw [LinearMap.mem_ker, LinearMap.map_smul, Algebra.smul_def]
    have hr0 : algebraMap P K r = 0 := by
      obtain ⟨a, ha⟩ := exists_decomp_of_mem_sup_span hr
      have h1 := hJ _ ha
      rw [map_sub, map_mul, hf, mul_zero, sub_zero] at h1
      exact h1
    rw [hr0, zero_mul])

theorem regularPairCotangentFunctional_toCotangent (J : Ideal P) (f : P)
    (hJ : ∀ j ∈ J, algebraMap P K j = 0) (hf : algebraMap P K f = 0)
    (hreg : ∀ a : P, a * f ∈ J → a ∈ J)
    (hfmem : f ∈ J ⊔ Ideal.span ({f} : Set P)) :
    regularPairCotangentFunctional J f hJ hf hreg
      ((J ⊔ Ideal.span ({f} : Set P)).toCotangent ⟨f, hfmem⟩) = 1 := by
  change regularPairPointFunctional J f hJ hreg ⟨f, hfmem⟩ = 1
  rw [regularPairPointFunctional_apply J f hJ hreg _ 1 (by simp), map_one]

variable (R) in
/-- **Singular complete-intersection point criterion.** -/
theorem not_formallySmooth_quotient_of_singular_regular_pair
    [Algebra.FormallySmooth R P] [Nontrivial K]
    (J : Ideal P) (f : P)
    (hJ : ∀ j ∈ J, algebraMap P K j = 0) (hf : algebraMap P K f = 0)
    (hreg : ∀ a : P, a * f ∈ J → a ∈ J)
    (hdiff : ∀ φ : Ω[P⁄R] →ₗ[P] K, φ (D R P f) = 0) :
    ¬ Algebra.FormallySmooth R (P ⧸ (J ⊔ Ideal.span ({f} : Set P))) := by
  intro hsmooth
  set I := J ⊔ Ideal.span ({f} : Set P) with hIdef
  have hsurj : Function.Surjective (algebraMap P (P ⧸ I)) := Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection
    (R := R) (P := P) (A := P ⧸ I) hsurj).mp hsmooth
  have hker : RingHom.ker (algebraMap P (P ⧸ I)) = I := Ideal.mk_ker
  have hfI : f ∈ I := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
  have hFmem : f ∈ RingHom.ker (algebraMap P (P ⧸ I)) := by rw [hker]; exact hfI
  have key : ∀ (I' : Ideal P) (_ : I' = I) (hFI : f ∈ I'),
      ∃ ψ : I'.Cotangent →ₗ[P] K, ψ (I'.toCotangent ⟨f, hFI⟩) = 1 := by
    rintro I' rfl hFI
    exact ⟨_, regularPairCotangentFunctional_toCotangent J f hJ hf hreg hFI⟩
  obtain ⟨ψ, hψ⟩ := key _ hker hFmem
  let φ : Ω[P⁄R] →ₗ[P] K :=
    ψ ∘ₗ l ∘ₗ TensorProduct.mk P (P ⧸ I) (Ω[P⁄R]) 1
  have hφ : φ (D R P f) = 1 := by
    have h := congrArg (fun g => ψ (g ((RingHom.ker
      (algebraMap P (P ⧸ I))).toCotangent ⟨f, hFmem⟩))) hl
    simp only [LinearMap.comp_apply, LinearMap.id_apply,
      kerCotangentToTensor_toCotangent] at h
    rw [hψ] at h
    exact h
  exact one_ne_zero (hφ.symm.trans (hdiff φ))

end Generic

end

end E11Paper1
