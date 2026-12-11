module

public import E11Paper1.QuadraticUnitSmoothDescent

@[expose] public section

namespace E11Paper1

noncomputable section

variable {A : Type} [CommRing A]
  (δ : A ≃+* A) (w : Aˣ) (hw : δ (w : A) = -(w : A))

/-- The square of the anti-invariant root is a unit of the fixed ring itself. -/
def quadraticFixedSquareUnit : (quadraticFixedSubring δ)ˣ where
  val := ⟨(w : A) ^ 2, by rw [mem_quadraticFixedSubring, map_pow, hw, neg_sq]⟩
  inv := ⟨(↑w⁻¹ : A) ^ 2, by
    rw [mem_quadraticFixedSubring, map_pow, quadraticInvolution_inv_root δ w hw, neg_sq]⟩
  val_inv := by
    apply Subtype.ext
    change (w : A) ^ 2 * (↑w⁻¹ : A) ^ 2 = 1
    rw [← mul_pow]
    simp
  inv_val := by
    apply Subtype.ext
    change (↑w⁻¹ : A) ^ 2 * (w : A) ^ 2 = 1
    rw [← mul_pow]
    simp

include w hw in
/-- Smoothness of the fixed ring, with its literal ground coefficient map.
The anti-invariant unit makes this a free quadratic action; a general fixed
ring of a smooth algebra is not asserted to be smooth. -/
theorem quadraticFixedSubring_smooth {K : Type} [CommRing K]
    [IsNoetherianRing K] [Invertible (2 : K)] (hδ : Function.Involutive δ)
    (κ : K →+* quadraticFixedSubring δ)
    (hA : @Algebra.Smooth K _ A _ ((quadraticFixedSubring δ).subtype.comp κ).toAlgebra) :
    @Algebra.Smooth K _ (quadraticFixedSubring δ) _ κ.toAlgebra := by
  letI : Algebra K (quadraticFixedSubring δ) := κ.toAlgebra
  letI : Algebra K A := ((quadraticFixedSubring δ).subtype.comp κ).toAlgebra
  letI : IsScalarTower K (quadraticFixedSubring δ) A :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have htwo : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (isUnit_of_invertible (2 : K)).map (algebraMap K A)
  letI := htwo.invertible
  let v := quadraticFixedSquareUnit δ w hw
  let e : QuadraticUnitCover v ≃ₐ[K] A :=
    { quadraticFixedReconstructionEquiv δ hδ w hw (v : quadraticFixedSubring δ) rfl with
      commutes' a := by
        change quadraticFixedReconstructionHom δ w (v : quadraticFixedSubring δ) rfl
          (AdjoinRoot.of _ (κ a)) = (κ a : A)
        exact quadraticFixedReconstructionHom_of δ w (v : quadraticFixedSubring δ) rfl (κ a) }
  letI : Algebra.Smooth K A := hA
  letI : Algebra.Smooth K (QuadraticUnitCover v) := Algebra.Smooth.of_equiv e.symm
  exact quadraticUnitCover_smooth_descend v

end
end E11Paper1
