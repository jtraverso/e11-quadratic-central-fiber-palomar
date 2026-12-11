module

public import E11Paper1.QuadraticAffineFixedIdealContraction

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

theorem isRegular_of_injective_ringHom {A C : Type} [CommRing A] [CommRing C]
    (f : A →+* C) (hf : Function.Injective f) (a : A) (ha : IsRegular (f a)) :
    IsRegular a := by
  have hl : IsLeftRegular a := by
    intro x y h
    apply hf
    apply ha.left
    simpa only [map_mul] using congrArg f h
  exact ⟨hl, hl.right_of_commute (Commute.all _)⟩

variable {A : Type} [CommRing A] (δ : A ≃+* A) (w : Aˣ)
  (hw : δ (w : A) = -(w : A)) (a : A) (n : ℤ)
  (ha : δ a = (((-1 : Aˣ) ^ n : Aˣ) : A) * a)

include hw ha in
theorem quadraticEigenUnitTwist_fixed :
    δ (a * ((w ^ (-n) : Aˣ) : A)) = a * ((w ^ (-n) : Aˣ) : A) := by
  have hu : Units.map δ.toMonoidHom w = (-1 : Aˣ) * w := by
    apply Units.ext
    simpa only [Units.coe_map, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul] using! hw
  have hn : δ (((w ^ (-n) : Aˣ) : A)) =
      ((((-1 : Aˣ) ^ (-n)) * w ^ (-n) : Aˣ) : A) := by
    change ((Units.map δ.toMonoidHom (w ^ (-n)) : Aˣ) : A) = _
    rw [map_zpow, hu, mul_zpow]
  rw [map_mul, ha, hn, Units.val_mul]
  calc
    (((-1 : Aˣ) ^ n : Aˣ) : A) * a *
        ((((-1 : Aˣ) ^ (-n) : Aˣ) : A) * ((w ^ (-n) : Aˣ) : A)) =
      ((((-1 : Aˣ) ^ n * (-1 : Aˣ) ^ (-n) : Aˣ) : A)) *
        (a * ((w ^ (-n) : Aˣ) : A)) := by
          simp only [Units.val_mul]
          ring
    _ = a * ((w ^ (-n) : Aˣ) : A) := by rw [← zpow_add]; simp

/-- An actual fixed element generating the same principal ideal as the
eigenvector a; the negative exponent is taken on a unit. -/
def quadraticEigenFixedGenerator : quadraticFixedSubring δ :=
  ⟨a * ((w ^ (-n) : Aˣ) : A),
    (mem_quadraticFixedSubring δ _).mpr (quadraticEigenUnitTwist_fixed δ w hw a n ha)⟩

theorem quadraticEigenFixedGenerator_span_map :
    Ideal.map (quadraticFixedSubring δ).subtype
      (Ideal.span {quadraticEigenFixedGenerator δ w hw a n ha}) = Ideal.span {a} := by
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {a * ((w ^ (-n) : Aˣ) : A)} = Ideal.span {a}
  rw [mul_comm]
  exact Ideal.span_singleton_mul_left_unit (w ^ (-n)).isUnit a

theorem quadraticEigenFixedGenerator_regular (hreg : IsRegular a) :
    IsRegular (quadraticEigenFixedGenerator δ w hw a n ha) := by
  apply isRegular_of_injective_ringHom (quadraticFixedSubring δ).subtype
    Subtype.val_injective
  exact hreg.mul (w ^ (-n)).isRegular

variable {B : Type} [CommRing B] (u : Bˣ) [Invertible (2 : B)]
  {X : Scheme} [IsAffine X]
  (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u))) (e : X ≅ X)
  (hsq : e.hom ≫ e.hom = 𝟙 X) (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom)

include hsq hp in
/-- Faithful contraction identifies the literal downstairs ideal with the
span of the fixed generator, not just a principal ideal with equal support. -/
theorem quadraticAffineSchemeEigenPrincipalIdeal_span (x : Γ(X, ⊤)) (d : ℤ)
    (hx : quadraticSchemeSectionAction e x =
      (((-1 : Γ(X, ⊤)ˣ) ^ d : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) * x) :
    Ideal.comap (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype
      (Ideal.span {x}) =
    Ideal.span (Set.singleton (quadraticEigenFixedGenerator (quadraticSchemeSectionAction e)
      (quadraticSchemeRootUnit u p) (quadraticSchemeRootUnit_neg u p e hp) x d hx)) := by
  rw [← quadraticEigenFixedGenerator_span_map (quadraticSchemeSectionAction e)
    (quadraticSchemeRootUnit u p) (quadraticSchemeRootUnit_neg u p e hp) x d hx]
  exact quadraticAffineSchemeFixedIdeal_comap_map u p e hsq hp _

end
end E11Paper1
