module

public import E11Paper1.QuadraticFixedRingDescent
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace E11Paper1

noncomputable section

variable {A : Type} [CommRing A] (δ : A ≃+* A) (hδ : Function.Involutive δ)
  (w : Aˣ) (hw : δ (w : A) = -(w : A)) [Invertible (2 : A)]

theorem quadraticStableIdeal_even_mem (I : Ideal A)
    (hI : ∀ a ∈ I, δ a ∈ I) {a : A} (ha : a ∈ I) :
    (quadraticFixedEven δ hδ a : A) ∈ I :=
  I.mul_mem_left _ (I.add_mem ha (hI a ha))

include w hw in
theorem quadraticStableIdeal_odd_mem (I : Ideal A)
    (hI : ∀ a ∈ I, δ a ∈ I) {a : A} (ha : a ∈ I) :
    (quadraticFixedOdd δ hδ w hw a : A) ∈ I :=
  I.mul_mem_left _ (I.sub_mem ha (hI a ha))

include hδ w hw in
/-- An invariant ideal is the extension of its literal contraction to the
fixed subring. This applies to individual labelled components and strata,
not only to the product boundary or its support. -/
theorem quadraticStableIdeal_effectiveDescent (I : Ideal A)
    (hI : ∀ a ∈ I, δ a ∈ I) :
    Ideal.map (quadraticFixedSubring δ).subtype
      (Ideal.comap (quadraticFixedSubring δ).subtype I) = I := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr le_rfl
  · intro a ha
    let J := Ideal.map (quadraticFixedSubring δ).subtype
      (Ideal.comap (quadraticFixedSubring δ).subtype I)
    have he : (quadraticFixedEven δ hδ a : A) ∈ J :=
      Ideal.mem_map_of_mem (quadraticFixedSubring δ).subtype
        (I := Ideal.comap (quadraticFixedSubring δ).subtype I)
        (x := quadraticFixedEven δ hδ a) (quadraticStableIdeal_even_mem δ hδ I hI ha)
    have ho : (quadraticFixedOdd δ hδ w hw a : A) ∈ J :=
      Ideal.mem_map_of_mem (quadraticFixedSubring δ).subtype
        (I := Ideal.comap (quadraticFixedSubring δ).subtype I)
        (x := quadraticFixedOdd δ hδ w hw a) (quadraticStableIdeal_odd_mem δ hδ w hw I hI ha)
    rw [← quadraticFixed_decompose δ hδ w hw a]
    exact J.add_mem he (J.mul_mem_right _ ho)

end
end E11Paper1
