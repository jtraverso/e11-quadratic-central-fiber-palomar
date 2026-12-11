module

public import E11Paper1.Chart4.BZeroRSectionNormalization
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

/-! Integral elements cannot have poles along a regular reduced principal
divisor. This relative statement does not require a normal domain or a
function field. It is applied to the ACTUAL R resolution charts. -/

namespace E11Paper1.Chart4
noncomputable section
open AlgebraicGeometry

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

theorem radical_ideal_contracts_in_integral_extension
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B))
    (I : Ideal A) (hI : I.IsRadical) :
    Ideal.comap (algebraMap A B) (I.map (algebraMap A B)) = I := by
  apply le_antisymm
  · intro x hx
    rw [← hI.radical, Ideal.radical_eq_sInf]
    apply Submodule.mem_sInf.mpr
    intro P hP
    letI := hP.2
    obtain ⟨Q, _, hQ, hQP⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (R := A) (S := B) P ⊥ (by
        change Ideal.comap (algebraMap A B) ⊥ ≤ P
        rw [← RingHom.ker_eq_comap_bot,
          (RingHom.injective_iff_ker_eq_bot _).mp hinj]
        exact bot_le)
    have hIQ : I.map (algebraMap A B) ≤ Q := by
      change Ideal.comap (algebraMap A B) Q = P at hQP
      rw [Ideal.map_le_iff_le_comap, hQP]
      exact hP.1
    change Ideal.comap (algebraMap A B) Q = P at hQP
    rw [← hQP]
    exact hIQ hx
  · exact Ideal.le_comap_map

theorem integral_element_extends_across_reduced_divisor
    {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (a : A) [IsLocalization.Away a S] (ha : IsRegular a)
    (hred : (Ideal.span {a}).IsRadical) {z : S} (hz : IsIntegral A z) :
    ∃ x : A, algebraMap A S x = z := by
  have hinj : Function.Injective (algebraMap A S) := by
    apply (IsLocalization.injective_iff_isRegular (S := S) (Submonoid.powers a)).mpr
    rintro ⟨_, n, rfl⟩
    exact ha.pow n
  let C := integralClosure A S
  have hinjC : Function.Injective (algebraMap A C) := by
    apply Function.Injective.of_comp (f := (integralClosure A S).val)
    exact hinj
  have hcontract := radical_ideal_contracts_in_integral_extension hinjC
    (Ideal.span {a}) hred
  have hstep : ∀ n : ℕ, ∀ b : A,
      z * algebraMap A S a ^ n = algebraMap A S b →
        ∃ x : A, algebraMap A S x = z := by
    intro n
    induction n with
    | zero =>
      intro b hb
      exact ⟨b, by simpa using hb.symm⟩
    | succ n ih =>
      intro b hb
      have hn : IsIntegral A (z * algebraMap A S a ^ n) :=
        hz.mul ((isIntegral_algebraMap (x := a)).pow n)
      have hc : algebraMap A C b ∈ (Ideal.span {a}).map (algebraMap A C) := by
        rw [Ideal.map_span, Set.image_singleton]
        apply Ideal.mem_span_singleton'.mpr
        refine ⟨(⟨z * algebraMap A S a ^ n, hn⟩ : C), ?_⟩
        apply Subtype.ext
        change (z * algebraMap A S a ^ n) * algebraMap A S a = algebraMap A S b
        simpa only [pow_succ, mul_assoc] using hb
      have hbmem : b ∈ Ideal.span {a} := by
        rw [← hcontract]
        exact hc
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hbmem
      apply ih c
      apply (IsLocalization.Away.algebraMap_isUnit a (S := S)).mul_right_cancel
      rw [mul_assoc, ← pow_succ, hb, ← hc, map_mul]
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj a z
  exact hstep n b hb

theorem integrallyClosedIn_away_reduced_divisor
    {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (a : A) [IsLocalization.Away a S] (ha : IsRegular a)
    (hred : (Ideal.span {a}).IsRadical) : IsIntegrallyClosedIn A S := by
  apply isIntegrallyClosedIn_iff.mpr
  refine ⟨?_, fun hz => integral_element_extends_across_reduced_divisor a ha hred hz⟩
  apply (IsLocalization.injective_iff_isRegular (S := S) (Submonoid.powers a)).mpr
  rintro ⟨_, n, rfl⟩
  exact ha.pow n

/-- Multiplicities in the chosen denominator do not create integral poles:
it suffices that the denominator divides a power of a regular reduced
divisor. This handles the literal `-v²*x3` denominator on R_s. -/
theorem integral_element_extends_with_supported_denominator
    {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (a b : A) [IsLocalization.Away b S] (ha : IsRegular a)
    (hred : (Ideal.span {a}).IsRadical) (n : ℕ) (hba : b ∣ a ^ n)
    {z : S} (hz : IsIntegral A z) :
    ∃! x : A, algebraMap A S x = z := by
  let T := Localization.Away a
  have hinjT : Function.Injective (algebraMap A T) := by
    apply (IsLocalization.injective_iff_isRegular (S := T) (Submonoid.powers a)).mpr
    rintro ⟨_, k, rfl⟩
    exact ha.pow k
  have hbUnit : IsUnit (algebraMap A T b) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap A T) hba)
      (by simpa only [map_pow] using
        (IsLocalization.Away.algebraMap_isUnit a (S := T)).pow n)
  let F : S →ₐ[A] T :=
    { toRingHom := IsLocalization.Away.lift b (g := algebraMap A T) hbUnit
      commutes' := fun x => IsLocalization.Away.lift_eq b hbUnit x }
  have hF : Function.Injective F := by
    change Function.Injective F.toRingHom
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers b) F.toRingHom]
    intro x y
    constructor
    · exact congrArg F
    · intro h
      apply congrArg (algebraMap A S)
      apply hinjT
      simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] using h
  obtain ⟨x, hx⟩ := integral_element_extends_across_reduced_divisor a ha hred (hz.map F)
  have hxS : algebraMap A S x = z := hF (by rw [F.commutes]; exact hx)
  have hinjS : Function.Injective (algebraMap A S) := by
    intro u v huv
    apply hinjT
    simpa only [AlgHom.commutes] using congrArg F huv
  exact ⟨x, hxS, fun x' hx' => hinjS (hx'.trans hxS.symm)⟩

/-- On either actual R chart, elements integral over that chart extend
across each of its two genuine component divisors. -/
theorem bZeroRes_component_integral_extension
    (side : BZeroResSide) (k : Fin 5) (hk : k = 2 ∨ k = 3)
    {z : Localization.Away (resX k : BZeroResChartRing side)}
    (hz : IsIntegral (BZeroResChartRing side) z) :
    ∃ x : BZeroResChartRing side, algebraMap _ _ x = z :=
  integral_element_extends_across_reduced_divisor (resX k)
    (bZeroRes_isRegular side k) (bZeroRes_component_isRadical side k hk) hz

/-- Simultaneous extension across the literal two-component central fibre
on BOTH actual charts, including their component intersection. -/
theorem bZeroRes_fibre_integral_extension
    (side : BZeroResSide)
    {z : Localization.Away (resX 2 * resX 3 : BZeroResChartRing side)}
    (hz : IsIntegral (BZeroResChartRing side) z) :
    ∃ x : BZeroResChartRing side, algebraMap _ _ x = z := by
  apply integral_element_extends_across_reduced_divisor (resX 2 * resX 3)
    ((bZeroRes_isRegular side 2).mul (bZeroRes_isRegular side 3)) _ hz
  rw [← bZeroRes_inf_eq]
  exact (bZeroRes_component_isRadical side 2 (Or.inl rfl)).inf
    (bZeroRes_component_isRadical side 3 (Or.inr rfl))

theorem bZeroRes_component_integrallyClosedIn
    (side : BZeroResSide) (k : Fin 5) (hk : k = 2 ∨ k = 3) :
    IsIntegrallyClosedIn (BZeroResChartRing side)
      (Localization.Away (resX k : BZeroResChartRing side)) :=
  integrallyClosedIn_away_reduced_divisor (resX k)
    (bZeroRes_isRegular side k) (bZeroRes_component_isRadical side k hk)

theorem bZeroRes_fibre_integrallyClosedIn (side : BZeroResSide) :
    IsIntegrallyClosedIn (BZeroResChartRing side)
      (Localization.Away (resX 2 * resX 3 : BZeroResChartRing side)) := by
  apply integrallyClosedIn_away_reduced_divisor (resX 2 * resX 3)
    ((bZeroRes_isRegular side 2).mul (bZeroRes_isRegular side 3))
  rw [← bZeroRes_inf_eq]
  exact (bZeroRes_component_isRadical side 2 (Or.inl rfl)).inf
    (bZeroRes_component_isRadical side 3 (Or.inr rfl))

namespace BZeroRIntegralExtension

/-- The scalar action is induced by the fixed ORIGINAL quadratic-chart
map, with no abstract replacement of that map. -/
instance quadraticChartAlgebra (side : BZeroResSide) :
    Algebra BZeroThirdSlopeQuadRing (BZeroResChartRing side) :=
  (bZeroResFromQuad side).toRingHom.toAlgebra

theorem component_fromOriginal
    (side : BZeroResSide) (k : Fin 5) (hk : k = 2 ∨ k = 3)
    {z : Localization.Away (resX k : BZeroResChartRing side)}
    (hz : IsIntegral BZeroThirdSlopeQuadRing z) :
    ∃ x : BZeroResChartRing side, algebraMap _ _ x = z :=
  bZeroRes_component_integral_extension side k hk hz.tower_top

theorem fibre_fromOriginal (side : BZeroResSide)
    {z : Localization.Away (resX 2 * resX 3 : BZeroResChartRing side)}
    (hz : IsIntegral BZeroThirdSlopeQuadRing z) :
    ∃ x : BZeroResChartRing side, algebraMap _ _ x = z :=
  bZeroRes_fibre_integral_extension side hz.tower_top

/-- The precise actual dense w-open used in R85/R86: every element
integral over the ORIGINAL quadratic chart extends uniquely to R_w. -/
theorem wOpen_fromOriginal_unique {z : BZeroResolvedWOpenRing}
    (hz : IsIntegral BZeroThirdSlopeQuadRing z) :
    ∃! x : BZeroResChartRing .w, algebraMap _ _ x = z := by
  obtain ⟨x, hx⟩ := component_fromOriginal .w 2 (Or.inl rfl) hz
  have hinj : Function.Injective
      (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing) := by
    apply (IsLocalization.injective_iff_isRegular
      (S := BZeroResolvedWOpenRing) (Submonoid.powers (resX 2))).mpr
    rintro ⟨_, n, rfl⟩
    exact (bZeroRes_isRegular .w 2).pow n
  exact ⟨x, hx, fun x' hx' => hinj (hx'.trans hx.symm)⟩

/-- The coefficient map in these extension theorems is the fixed
quadratic-to-resolution map followed by the actual localization. -/
theorem originalMap_onComponent (side : BZeroResSide) (k : Fin 5)
    (x : BZeroThirdSlopeQuadRing) :
    algebraMap BZeroThirdSlopeQuadRing
        (Localization.Away (resX k : BZeroResChartRing side)) x =
      algebraMap (BZeroResChartRing side) _ (bZeroResFromQuad side x) := rfl

/-- BOTH literal preimages of the SAME original w-open admit unique
integral extension. On R_s the denominator really is `-v²*x3`, not a
silently substituted reduced equation. -/
theorem actualWPreimage_fromOriginal_unique (side : BZeroResSide)
    {z : Localization.Away (bZeroResFromQuad side bZeroThirdSlopeQuadW)}
    (hz : IsIntegral BZeroThirdSlopeQuadRing z) :
    ∃! x : BZeroResChartRing side, algebraMap _ _ x = z := by
  have hz' : IsIntegral (BZeroResChartRing side) z := hz.tower_top
  cases side
  · apply integral_element_extends_with_supported_denominator (resX 2)
      (bZeroResFromQuad .w bZeroThirdSlopeQuadW)
      (bZeroRes_isRegular .w 2)
      (bZeroRes_component_isRadical .w 2 (Or.inl rfl)) 1 _ hz'
    rw [bZeroResFromQuad_w.1, pow_one]
  · apply integral_element_extends_with_supported_denominator (resX 2 * resX 3)
      (bZeroResFromQuad .s bZeroThirdSlopeQuadW)
      ((bZeroRes_isRegular .s 2).mul (bZeroRes_isRegular .s 3)) _ 2 _ hz'
    · rw [← bZeroRes_inf_eq]
      exact (bZeroRes_component_isRadical .s 2 (Or.inl rfl)).inf
        (bZeroRes_component_isRadical .s 3 (Or.inr rfl))
    · rw [bZeroResFromQuad_w.2]
      exact ⟨-resX 2, by ring⟩

end BZeroRIntegralExtension

end
end E11Paper1.Chart4
