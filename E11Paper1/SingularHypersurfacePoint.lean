module

public import Mathlib
public import E11Paper1.LocalizationQuotientCommutation

@[expose] public section

/-!
# A hypersurface with a singular point is not formally smooth

Let `P` be a formally smooth `R`-algebra which is a domain, `F ≠ 0` in `P`, and let
`P → K` be an algebra map to a nontrivial ring ("a point") killing `F`.  If every
`P`-linear map `Ω[P⁄R] → K` kills `dF` (the differential of `F` vanishes at the point),
then `P ⧸ (F)` is NOT formally smooth over `R`.

This is the Jacobian criterion in the direction needed to exhibit singular points; it is
proved directly from `Algebra.FormallySmooth.iff_split_injection`.
-/

namespace E11Paper1

noncomputable section

open KaehlerDifferential

section Generic

variable {R P K : Type*} [CommRing R] [CommRing P] [Algebra R P]
  [CommRing K] [Algebra P K]

/-- The `P`-linear functional `(F) → K`, `a F ↦ a(point)`. -/
def principalIdealPointFunctional [IsDomain P] (F : P) (hF : F ≠ 0) :
    Ideal.span ({F} : Set P) →ₗ[P] K where
  toFun x := algebraMap P K (Classical.choose (Ideal.mem_span_singleton'.mp x.2))
  map_add' x y := by
    have hx := Classical.choose_spec (Ideal.mem_span_singleton'.mp x.2)
    have hy := Classical.choose_spec (Ideal.mem_span_singleton'.mp y.2)
    have hxy := Classical.choose_spec (Ideal.mem_span_singleton'.mp (x + y).2)
    rw [← map_add]
    congr 1
    apply mul_right_cancel₀ hF
    rw [hxy, add_mul, hx, hy]
    rfl
  map_smul' r x := by
    have hx := Classical.choose_spec (Ideal.mem_span_singleton'.mp x.2)
    have hrx := Classical.choose_spec (Ideal.mem_span_singleton'.mp (r • x).2)
    simp only [RingHom.id_apply, Algebra.smul_def, ← map_mul]
    congr 1
    apply mul_right_cancel₀ hF
    rw [hrx, mul_assoc, hx]
    rfl

theorem principalIdealPointFunctional_mul [IsDomain P] (F : P) (hF : F ≠ 0) (a : P) :
    principalIdealPointFunctional (K := K) F hF
      ⟨a * F, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩ = algebraMap P K a := by
  have h := Classical.choose_spec
    (Ideal.mem_span_singleton'.mp
      (show a * F ∈ Ideal.span ({F} : Set P) from Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩))
  change algebraMap P K (Classical.choose _) = _
  congr 1
  exact mul_right_cancel₀ hF h

/-- The functional descends to the conormal module `I/I²` when the point kills `F`. -/
def principalCotangentPointFunctional [IsDomain P] (F : P) (hF : F ≠ 0)
    (hpt : algebraMap P K F = 0) :
    (Ideal.span ({F} : Set P)).Cotangent →ₗ[P] K :=
  Submodule.liftQ _ (principalIdealPointFunctional F hF) (by
    rw [Submodule.smul_le]
    intro r hr n _
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp n.2
    rw [LinearMap.mem_ker]
    have : (a * F) • n = (⟨(a * F * b) * F, Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩⟩ :
        Ideal.span ({F} : Set P)) := by
      apply Subtype.ext
      change a * F * (n : P) = _
      rw [← hb]; ring
    rw [this, principalIdealPointFunctional_mul, map_mul, map_mul, hpt]
    simp)

theorem principalCotangentPointFunctional_toCotangent [IsDomain P] (F : P) (hF : F ≠ 0)
    (hpt : algebraMap P K F = 0) :
    principalCotangentPointFunctional F hF hpt
      ((Ideal.span ({F} : Set P)).toCotangent
        ⟨F, Ideal.subset_span (Set.mem_singleton F)⟩) = 1 := by
  have h1 : (⟨F, Ideal.subset_span (Set.mem_singleton F)⟩ : Ideal.span ({F} : Set P)) =
      ⟨1 * F, Ideal.mem_span_singleton'.mpr ⟨1, rfl⟩⟩ := Subtype.ext (one_mul F).symm
  change principalIdealPointFunctional F hF _ = 1
  rw [h1, principalIdealPointFunctional_mul, map_one]

variable (R) in
/-- **Singular point criterion.** -/
theorem not_formallySmooth_quotient_of_singular_point [IsDomain P]
    [Algebra.FormallySmooth R P] [Nontrivial K]
    (F : P) (hF : F ≠ 0) (hpt : algebraMap P K F = 0)
    (hdiff : ∀ f : Ω[P⁄R] →ₗ[P] K, f (D R P F) = 0) :
    ¬ Algebra.FormallySmooth R (P ⧸ Ideal.span ({F} : Set P)) := by
  intro hsmooth
  have hsurj : Function.Surjective (algebraMap P (P ⧸ Ideal.span ({F} : Set P))) :=
    Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection
    (R := R) (P := P) (A := P ⧸ Ideal.span ({F} : Set P)) hsurj).mp hsmooth
  have hker : RingHom.ker (algebraMap P (P ⧸ Ideal.span ({F} : Set P))) =
      Ideal.span ({F} : Set P) := Ideal.mk_ker
  have hFmem : F ∈ RingHom.ker (algebraMap P (P ⧸ Ideal.span ({F} : Set P))) := by
    rw [hker]; exact Ideal.subset_span (Set.mem_singleton F)
  have key : ∀ (I : Ideal P) (_ : I = Ideal.span ({F} : Set P)) (hFI : F ∈ I),
      ∃ ψ : I.Cotangent →ₗ[P] K, ψ (I.toCotangent ⟨F, hFI⟩) = 1 := by
    rintro I rfl hFI
    exact ⟨_, principalCotangentPointFunctional_toCotangent F hF hpt⟩
  obtain ⟨ψ, hψ⟩ := key _ hker hFmem
  let f : Ω[P⁄R] →ₗ[P] K :=
    ψ ∘ₗ l ∘ₗ TensorProduct.mk P (P ⧸ Ideal.span ({F} : Set P)) (Ω[P⁄R]) 1
  have hf : f (D R P F) = 1 := by
    have h := congrArg (fun g => ψ (g ((RingHom.ker
      (algebraMap P (P ⧸ Ideal.span ({F} : Set P)))).toCotangent ⟨F, hFmem⟩))) hl
    simp only [LinearMap.comp_apply, LinearMap.id_apply,
      kerCotangentToTensor_toCotangent] at h
    rw [hψ] at h
    exact h
  exact one_ne_zero (hf.symm.trans (hdiff f))

end Generic

section Shape

variable {R P K : Type*} [CommRing R] [CommRing P] [Algebra R P]
  [CommRing K] [Algebra P K]

/-- The differential of `y₀y₁y₂y₃ + t b` vanishes at a point where `y₁ = y₃ = t = b = 0`. -/
theorem differential_vanishes_of_two_coordinates_and_pencil
    (f : Ω[P⁄R] →ₗ[P] K) (y0 y1 y2 y3 t b : P)
    (h1 : algebraMap P K y1 = 0) (h3 : algebraMap P K y3 = 0)
    (ht : algebraMap P K t = 0) (hb : algebraMap P K b = 0) :
    f (D R P (y0 * y1 * y2 * y3 + t * b)) = 0 := by
  simp only [map_add, Derivation.leibniz, map_smul, Algebra.smul_def, map_mul, h1, h3, ht, hb,
    mul_zero, zero_mul, add_zero, zero_add]

end Shape

section Localized

/-- **Localized singular point criterion.**  For a domain `S` formally smooth over `R`,
`F = y₀y₁y₂y₃ + t b ≠ 0`, and a point `e : S → K` with `y₁ = y₃ = t = b = 0` and
`g ≠ 0` at the point, the actual localization `(S ⧸ (F))[1/g]` of the quotient is not
formally smooth over `R`. -/
theorem not_formallySmooth_localizedQuotient_of_singular_point (R : Type) [CommRing R]
    {S K : Type} [CommRing S] [IsDomain S] [Algebra R S] [Algebra.FormallySmooth R S]
    [Field K] (e : S →+* K) (F y0 y1 y2 y3 t b g : S)
    (hFdef : F = y0 * y1 * y2 * y3 + t * b) (hF : F ≠ 0)
    (h1 : e y1 = 0) (h3 : e y3 = 0) (ht : e t = 0) (hb : e b = 0) (hg : e g ≠ 0) :
    ¬ Algebra.FormallySmooth R
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {F}) g)) := by
  intro hsmooth
  have hg0 : g ≠ 0 := by rintro rfl; exact hg (map_zero e)
  have hM : Submonoid.powers g ≤ nonZeroDivisors S :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg0
  haveI : IsDomain (Localization.Away g) := IsLocalization.isDomain_localization hM
  haveI : Algebra.FormallySmooth S (Localization.Away g) :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers g)
  haveI : Algebra.FormallySmooth R (Localization.Away g) :=
    Algebra.FormallySmooth.comp R S (Localization.Away g)
  letI : Algebra (Localization.Away g) K :=
    (IsLocalization.Away.lift g (S := Localization.Away g) (g := e)
      (isUnit_iff_ne_zero.mpr hg)).toAlgebra
  have hlift : ∀ a : S, algebraMap (Localization.Away g) K
      (algebraMap S (Localization.Away g) a) = e a := fun a =>
    IsLocalization.Away.lift_eq g (isUnit_iff_ne_zero.mpr hg) a
  have hinj : Function.Injective (algebraMap S (Localization.Away g)) :=
    IsLocalization.injective (Localization.Away g) hM
  let FP := algebraMap S (Localization.Away g) F
  have hFP : FP = algebraMap S (Localization.Away g) y0 * algebraMap S (Localization.Away g) y1 *
      algebraMap S (Localization.Away g) y2 * algebraMap S (Localization.Away g) y3 +
      algebraMap S (Localization.Away g) t * algebraMap S (Localization.Away g) b := by
    simp [FP, hFdef]
  have hFP0 : FP ≠ 0 := fun h => hF (hinj (by rw [map_zero]; exact h))
  have hpt : algebraMap (Localization.Away g) K FP = 0 := by
    rw [hlift, hFdef, map_add, map_mul, map_mul, map_mul, map_mul, h1, ht]; simp
  have hcrit := not_formallySmooth_quotient_of_singular_point R (K := K) FP hFP0 hpt
    (fun f => by
      rw [hFP]
      exact differential_vanishes_of_two_coordinates_and_pencil f _ _ _ _ _ _
        (by rw [hlift, h1]) (by rw [hlift, h3]) (by rw [hlift, ht]) (by rw [hlift, hb]))
  apply hcrit
  have hideal : (Ideal.span ({F} : Set S)).map (algebraMap S (Localization.Away g)) =
      Ideal.span ({FP} : Set (Localization.Away g)) := by
    rw [Ideal.map_span, Set.image_singleton]
  let eqv := localizationQuotientRingEquiv S (Ideal.span ({F} : Set S)) g
  let eqv' : QuotientOfLocalizedAmbient S (Ideal.span ({F} : Set S)) g ≃+*
      (Localization.Away g ⧸ Ideal.span ({FP} : Set (Localization.Away g))) :=
    Ideal.quotEquivOfEq hideal
  let E : LocalizedOriginalQuotient S (Ideal.span ({F} : Set S)) g ≃ₐ[R]
      (Localization.Away g ⧸ Ideal.span ({FP} : Set (Localization.Away g))) :=
    AlgEquiv.ofRingEquiv (f := eqv.trans eqv') (fun r => by
      have h0 : algebraMap R (LocalizedOriginalQuotient S (Ideal.span ({F} : Set S)) g) r =
          algebraMap (S ⧸ Ideal.span ({F} : Set S))
            (LocalizedOriginalQuotient S (Ideal.span ({F} : Set S)) g)
            (Ideal.Quotient.mk _ (algebraMap R S r)) := rfl
      rw [RingEquiv.trans_apply, h0, localizationQuotientRingEquiv_mk]
      rfl)
  exact Algebra.FormallySmooth.of_equiv E

end Localized

end

end E11Paper1
