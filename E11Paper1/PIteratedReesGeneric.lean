module

public import E11Paper1.ReesTwoGeneratorProj

@[expose] public section

/-!
# P-ITERATED-REES-GEOMETRIC-IDENTIFICATION, part 0: generic tools for chart maps of `Proj (Rees)`

For a ring `R`, an ideal `I = (f, g)` and the genuine graded Rees algebra `reesGrade I`
(`ReesTwoGeneratorProj`), we record generic facts about the degree-zero homogeneous localization
`A_(fT) = Away (reesGrade I) (fT)` which are needed to compare ITERATED blow-ups:

* `reesBase f hf : R →+* A_(fT)` (through the degree-zero part `A₀`);
* `reesChartLift ψ f hf hu : A_(fT) →+* B` for any `ψ : R →+* B` with `ψ f` a unit
  (`a Tⁿ/(fT)ⁿ ↦ ψ(a)/ψ(f)ⁿ`), the canonical chart map `reesChartHom` followed by the universal
  property of `R[1/f]`;
* the torsion transfer `reesChartLift_torsion`: if `ker ψ` is killed by powers of `f·e`, then
  `ker (reesChartLift ψ)` is killed by powers of `e`; in particular injectivity transfers;
* regularity of `f` in `A_(fT)` (`reesBase_f_pow_mul_eq_zero`);
* the range statement `reesChartLift_mem` and the ring-hom extensionality `rees_ringHom_ext`.

Nothing here depends on the specific chart.
-/

namespace E11Paper1
noncomputable section
open Polynomial HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

variable {R : Type} [CommRing R] {I : Ideal R}

theorem rees_algebraMap_zero (r : R) : algebraMap R (reesGrade I 0) r = reesC r := by
  apply Subtype.ext; apply Subtype.ext
  change Polynomial.C r = Polynomial.monomial 0 r
  exact (Polynomial.monomial_zero_left (a := r)).symm

/-- The structure map `R → A₀ → A_(fT)`. -/
def reesBase (f : R) (hf : f ∈ I) : R →+* Away (reesGrade I) (reesT f hf) :=
  (fromZeroRingHom (reesGrade I) (Submonoid.powers (reesT f hf))).comp
    (algebraMap R (reesGrade I 0))

theorem reesBase_apply (f : R) (hf : f ∈ I) (x : R) :
    reesBase f hf x =
      fromZeroRingHom (reesGrade I) (Submonoid.powers (reesT f hf)) (reesC x) := by
  rw [reesBase, RingHom.comp_apply, rees_algebraMap_zero]

theorem reesChartHom_base (f : R) (hf : f ∈ I) (x : R) :
    reesChartHom f hf (reesBase f hf x) = algebraMap R _ x := by
  rw [reesBase_apply, reesChartHom_reesC]

/-- **Generic chart map** `A_(fT) → B`, `a Tⁿ/(fT)ⁿ ↦ ψ(a)/ψ(f)ⁿ`. -/
def reesChartLift {B : Type} [CommRing B] (ψ : R →+* B) (f : R) (hf : f ∈ I) (hu : IsUnit (ψ f)) :
    Away (reesGrade I) (reesT f hf) →+* B :=
  (IsLocalization.Away.lift f hu).comp (reesChartHom f hf)

theorem reesChartLift_base {B : Type} [CommRing B] (ψ : R →+* B) (f : R) (hf : f ∈ I)
    (hu : IsUnit (ψ f)) (x : R) : reesChartLift ψ f hf hu (reesBase f hf x) = ψ x := by
  rw [reesChartLift, RingHom.comp_apply, reesChartHom_base, IsLocalization.Away.lift_eq]

theorem reesChartLift_comp_base {B : Type} [CommRing B] (ψ : R →+* B) (f : R) (hf : f ∈ I)
    (hu : IsUnit (ψ f)) : (reesChartLift ψ f hf hu).comp (reesBase f hf) = ψ :=
  RingHom.ext (reesChartLift_base ψ f hf hu)

theorem lift_invSelf_mul {B : Type} [CommRing B] (ψ : R →+* B) (f : R) (hu : IsUnit (ψ f)) :
    IsLocalization.Away.lift f hu (IsLocalization.Away.invSelf (S := Localization.Away f) f) *
      ψ f = 1 := by
  have h := congrArg (IsLocalization.Away.lift f hu)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away f) f)
  rw [map_mul, map_one, IsLocalization.Away.lift_eq, mul_comm] at h
  exact h

/-- The value on the slope `gT/fT`: `ψ₁(gT/fT) · ψ(f) = ψ(g)`. -/
theorem reesChartLift_ratio {B : Type} [CommRing B] (ψ : R →+* B) (f g : R) (hf : f ∈ I)
    (hg : g ∈ I) (hu : IsUnit (ψ f)) :
    reesChartLift ψ f hf hu (reesRatio f g hf hg) * ψ f = ψ g := by
  rw [reesChartLift, RingHom.comp_apply, reesChartHom_ratio, map_mul,
    IsLocalization.Away.lift_eq, mul_assoc, lift_invSelf_mul, mul_one]

/-- `f` is a non-zero-divisor on `A_(fT)`. -/
theorem reesBase_f_pow_mul_eq_zero (f : R) (hf : f ∈ I) (m : ℕ)
    (y : Away (reesGrade I) (reesT f hf)) (h : reesBase f hf (f ^ m) * y = 0) : y = 0 := by
  apply reesChartHom_injective f hf
  have h2 := congrArg (reesChartHom f hf) h
  rw [map_mul, reesChartHom_base, map_zero] at h2
  rw [map_zero]
  have hu : IsUnit (algebraMap R (Localization.Away f) (f ^ m)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit f).pow m
  exact (hu.mul_right_eq_zero).1 h2

/-- **Torsion transfer.**  If every element of `ker ψ` is killed by a power of `f·e`, every element
of `ker ψ₁` is killed by a power of `e`. -/
theorem reesChartLift_torsion {B : Type} [CommRing B] (ψ : R →+* B) (f : R) (hf : f ∈ I)
    (hu : IsUnit (ψ f)) (e : R) (hker : ∀ x, ψ x = 0 → ∃ m : ℕ, (f * e) ^ m * x = 0)
    (y : Away (reesGrade I) (reesT f hf)) (hy : reesChartLift ψ f hf hu y = 0) :
    ∃ m : ℕ, reesBase f hf (e ^ m) * y = 0 := by
  obtain ⟨⟨c, s⟩, hc⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) (reesChartHom f hf y)
  change IsLocalization.mk' (Localization.Away f) c s = reesChartHom f hf y at hc
  have hy' : IsLocalization.Away.lift f hu (reesChartHom f hf y) = 0 := hy
  have h2 := congrArg (IsLocalization.Away.lift f hu)
    (IsLocalization.mk'_spec (Localization.Away f) c s)
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, hc, hy', zero_mul] at h2
  obtain ⟨m, hm⟩ := hker c h2.symm
  refine ⟨m, reesChartHom_injective f hf ?_⟩
  rw [map_mul, reesChartHom_base, map_zero, ← hc, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨f ^ m, m, rfl⟩, ?_⟩
  change f ^ m * (e ^ m * c) = 0
  rw [← mul_assoc, ← mul_pow, hm]

/-- Injectivity transfers along the chart map. -/
theorem reesChartLift_injective {B : Type} [CommRing B] (ψ : R →+* B) (f : R) (hf : f ∈ I)
    (hu : IsUnit (ψ f)) (hker : ∀ x, ψ x = 0 → ∃ m : ℕ, f ^ m * x = 0) :
    Function.Injective (reesChartLift ψ f hf hu) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨m, hm⟩ := reesChartLift_torsion ψ f hf hu 1
    (fun x hx => by obtain ⟨m, hm⟩ := hker x hx; exact ⟨m, by rwa [mul_one]⟩) y hy
  rw [one_pow, map_one] at hm
  exact (one_mul y).symm.trans hm

/-- Ring maps out of `A_(fT)` are determined on `R` and on `gT/fT`. -/
theorem rees_ringHom_ext {f g : R} (hI : I = Ideal.span {f, g}) (hf : f ∈ I) (hg : g ∈ I)
    {T : Type*} [CommRing T] (φ ψ : Away (reesGrade I) (reesT f hf) →+* T)
    (h0 : ∀ x : R, φ (reesBase f hf x) = ψ (reesBase f hf x))
    (h1 : φ (reesRatio f g hf hg) = ψ (reesRatio f g hf hg)) : φ = ψ := by
  apply away_ringHom_ext_of_two (reesT_mem f hf) (reesT_mem g hg) (rees_adjoin_eq_top hI hf hg)
    φ ψ _ h1
  intro c
  rw [reesGrade_zero_eq c]
  have := h0 ((((c : reesAlgebra I) : R[X])).coeff 0)
  rwa [reesBase_apply] at this

/-- **Range**: the image of the chart map lies in any subring containing `ψ(R)` and the slope. -/
theorem reesChartLift_mem {B : Type} [CommRing B] (ψ : R →+* B) {f g : R}
    (hI : I = Ideal.span {f, g}) (hf : f ∈ I) (hg : g ∈ I) (hu : IsUnit (ψ f)) (T : Subring B)
    (hR : ∀ x, ψ x ∈ T) (hgT : reesChartLift ψ f hf hu (reesRatio f g hf hg) ∈ T)
    (y : Away (reesGrade I) (reesT f hf)) : reesChartLift ψ f hf hu y ∈ T := by
  have hy := away_mem_adjoin_of_two (reesT_mem f hf) (reesT_mem g hg)
    (rees_adjoin_eq_top hI hf hg) y
  induction hy using Algebra.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.1 hz]; exact hgT
  | algebraMap c =>
    change reesChartLift ψ f hf hu
      (fromZeroRingHom (reesGrade I) (Submonoid.powers (reesT f hf)) c) ∈ T
    rw [reesGrade_zero_eq c, ← reesBase_apply f hf, reesChartLift_base]
    exact hR _
  | add a b _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact T.mul_mem ha hb

/-- `(gT/fT) · f = g` in `A_(fT)`. -/
theorem reesRatio_mul_base (f g : R) (hf : f ∈ I) (hg : g ∈ I) :
    reesRatio f g hf hg * reesBase f hf f = reesBase f hf g := by
  apply reesChartHom_injective f hf
  rw [map_mul, reesChartHom_ratio, reesChartHom_base, reesChartHom_base, mul_assoc,
    mul_comm (IsLocalization.Away.invSelf f), IsLocalization.Away.mul_invSelf, mul_one]

/-! ## Overlaps of the two standard charts -/

theorem reesLocElem_eq (f g : R) (hf : f ∈ I) (hg : g ∈ I) :
    Away.isLocalizationElem (reesT_mem f hf) (reesT_mem g hg) = reesRatio f g hf hg := by
  apply val_injective
  simp only [Away.val_mk, pow_one]

/-- On the intersection chart, the degree-zero images from both sides agree. -/
theorem reesAwayMap_base (f g : R) (hf : f ∈ I) (hg : g ∈ I) (x : R) :
    reesAwayMapL f g hf hg (reesBase f hf x) = reesAwayMapR f g hf hg (reesBase g hg x) := by
  simp only [reesBase, RingHom.comp_apply, HomogeneousLocalization.algebraMap_eq]
  rw [awayMap_fromZeroRingHom, awayMap_fromZeroRingHom]

/-- The images of `gT/fT` and `fT/gT` in the intersection chart are mutually inverse. -/
theorem reesAwayMap_ratio_mul (f g : R) (hf : f ∈ I) (hg : g ∈ I) :
    reesAwayMapL f g hf hg (reesRatio f g hf hg) * reesAwayMapR f g hf hg (reesRatio g f hg hf) =
      1 :=
  awayMap_mk_mul_awayMap_mk (reesT_mem f hf) (reesT_mem g hg)

theorem reesOverlap_powersL (f g : R) (hf : f ∈ I) (hg : g ∈ I) {C : Type} [CommRing C]
    (E : Away (reesGrade I) (reesT f hf) ≃+* C) (u : C) (hu : E (reesRatio f g hf hg) = u) :
    Submonoid.map E.toMonoidHom (Submonoid.powers (Away.isLocalizationElem (reesT_mem f hf) (reesT_mem g hg))) =
      Submonoid.powers u := by
  refine (Submonoid.map_powers _ _).trans ?_
  change Submonoid.powers (E _) = _
  rw [reesLocElem_eq, hu]

/-- **Overlap identification from the left chart**: if `E : A_(fT) ≃ C` sends `gT/fT` to `u`, then
`A_(fT·gT) ≃ C[1/u]` (mathlib's `Away.isLocalization_mul`), compatibly with the transition. -/
def reesOverlapEquivL (f g : R) (hf : f ∈ I) (hg : g ∈ I) {C : Type} [CommRing C]
    (E : Away (reesGrade I) (reesT f hf) ≃+* C) (u : C) (hu : E (reesRatio f g hf hg) = u) :
    Away (reesGrade I) (reesT f hf * reesT g hg) ≃+* Localization.Away u :=
  letI := (reesAwayMapL f g hf hg).toAlgebra
  haveI := Away.isLocalization_mul (reesT_mem f hf) (reesT_mem g hg)
    (rfl : reesT f hf * reesT g hg = _) one_ne_zero
  IsLocalization.ringEquivOfRingEquiv (R := Away (reesGrade I) (reesT f hf))
    (M := Submonoid.powers (Away.isLocalizationElem (reesT_mem f hf) (reesT_mem g hg)))
    (P := C) (T := Submonoid.powers u)
    (Away (reesGrade I) (reesT f hf * reesT g hg)) (Localization.Away u) E
    (reesOverlap_powersL f g hf hg E u hu)

theorem reesOverlapEquivL_awayMapL (f g : R) (hf : f ∈ I) (hg : g ∈ I) {C : Type} [CommRing C]
    (E : Away (reesGrade I) (reesT f hf) ≃+* C) (u : C) (hu : E (reesRatio f g hf hg) = u)
    (x : Away (reesGrade I) (reesT f hf)) :
    reesOverlapEquivL f g hf hg E u hu (reesAwayMapL f g hf hg x) = algebraMap C _ (E x) := by
  letI := (reesAwayMapL f g hf hg).toAlgebra
  haveI := Away.isLocalization_mul (reesT_mem f hf) (reesT_mem g hg)
    (rfl : reesT f hf * reesT g hg = _) one_ne_zero
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := Away (reesGrade I) (reesT f hf * reesT g hg))
    (Q := Localization.Away u) (reesOverlap_powersL f g hf hg E u hu) x

theorem reesOverlap_powersR (f g : R) (hf : f ∈ I) (hg : g ∈ I) {C : Type} [CommRing C]
    (E : Away (reesGrade I) (reesT g hg) ≃+* C) (u : C) (hu : E (reesRatio g f hg hf) = u) :
    Submonoid.map E.toMonoidHom (Submonoid.powers (Away.isLocalizationElem (reesT_mem g hg) (reesT_mem f hf))) =
      Submonoid.powers u := by
  refine (Submonoid.map_powers _ _).trans ?_
  change Submonoid.powers (E _) = _
  rw [reesLocElem_eq, hu]

/-- **Overlap identification from the right chart**: if `E : A_(gT) ≃ C` sends `fT/gT` to `u`,
then `A_(fT·gT) ≃ C[1/u]`, compatibly with the transition. -/
def reesOverlapEquivR (f g : R) (hf : f ∈ I) (hg : g ∈ I) {C : Type} [CommRing C]
    (E : Away (reesGrade I) (reesT g hg) ≃+* C) (u : C) (hu : E (reesRatio g f hg hf) = u) :
    Away (reesGrade I) (reesT f hf * reesT g hg) ≃+* Localization.Away u :=
  letI := (reesAwayMapR f g hf hg).toAlgebra
  haveI := Away.isLocalization_mul (reesT_mem g hg) (reesT_mem f hf)
    (mul_comm (reesT f hf) (reesT g hg)) one_ne_zero
  IsLocalization.ringEquivOfRingEquiv (R := Away (reesGrade I) (reesT g hg))
    (M := Submonoid.powers (Away.isLocalizationElem (reesT_mem g hg) (reesT_mem f hf)))
    (P := C) (T := Submonoid.powers u)
    (Away (reesGrade I) (reesT f hf * reesT g hg)) (Localization.Away u) E
    (reesOverlap_powersR f g hf hg E u hu)

theorem reesOverlapEquivR_awayMapR (f g : R) (hf : f ∈ I) (hg : g ∈ I) {C : Type} [CommRing C]
    (E : Away (reesGrade I) (reesT g hg) ≃+* C) (u : C) (hu : E (reesRatio g f hg hf) = u)
    (x : Away (reesGrade I) (reesT g hg)) :
    reesOverlapEquivR f g hf hg E u hu (reesAwayMapR f g hf hg x) = algebraMap C _ (E x) := by
  letI := (reesAwayMapR f g hf hg).toAlgebra
  haveI := Away.isLocalization_mul (reesT_mem g hg) (reesT_mem f hf)
    (mul_comm (reesT f hf) (reesT g hg)) one_ne_zero
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := Away (reesGrade I) (reesT f hf * reesT g hg))
    (Q := Localization.Away u) (reesOverlap_powersR f g hf hg E u hu) x

/-! ## The chart immersions over the base -/

open AlgebraicGeometry CategoryTheory in
/-- Each standard chart of `Proj (Rees I)` lies over `Spec R` via the structure map `reesBase`. -/
theorem reesAwayι_over (x : R) (hx : x ∈ I) :
    reesAwayι x hx ≫ reesBlowupMap I = Spec.map (CommRingCat.ofHom (reesBase x hx)) := by
  rw [reesBlowupMap, reesAwayι, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

end
end E11Paper1
