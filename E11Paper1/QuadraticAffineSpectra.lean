module

public import E11Paper1.QuadraticPresentedAlgebras
public import Mathlib.AlgebraicGeometry.AffineScheme

@[expose] public section

namespace E11Paper1

open CategoryTheory Opposite AlgebraicGeometry

/-!
# Affine spectra of the quadratic binomial presentations

The algebra equivalences proved in `QuadraticPresentedAlgebras` induce
contravariant isomorphisms of affine schemes.  This is the exact formal
passage from the certified binomial coordinate rings to the spectra of the
smooth and E11 invariant monomial rings.
-/

noncomputable def smoothQuadraticBinomialSpecIso
    {r : ℕ} [Nonempty (Fin r)] :
    Scheme.Spec.obj
        (op (CommRingCat.of
          (((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid r)) ⧸
            smoothQuadraticBinomialIdeal ℂ r)))) ≅
      Scheme.Spec.obj
        (op (CommRingCat.of
          (AddMonoidAlgebra ℂ (smoothInvariantExponentSubmonoid r)))) :=
  (Scheme.Spec.mapIso
    (RingEquiv.toCommRingCatIso
      (smoothQuadraticBinomialQuotientEquiv ℂ).toRingEquiv).op).symm

noncomputable def e11QuadraticBinomialSpecIso :
    Scheme.Spec.obj
        (op (CommRingCat.of
          (((AddMonoidAlgebra ℂ E11QuadraticFreeMonoid) ⧸
            e11QuadraticBinomialIdeal ℂ)))) ≅
      Scheme.Spec.obj
        (op (CommRingCat.of
          (AddMonoidAlgebra ℂ e11InvariantExponentSubmonoid))) :=
  (Scheme.Spec.mapIso
    (RingEquiv.toCommRingCatIso
      (e11QuadraticBinomialQuotientEquiv ℂ).toRingEquiv).op).symm

theorem smoothQuadraticBinomialSpec_isomorphic_to_invariantSpec
    {r : ℕ} [Nonempty (Fin r)] :
    Nonempty
      (Scheme.Spec.obj
          (op (CommRingCat.of
            (((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid r)) ⧸
              smoothQuadraticBinomialIdeal ℂ r)))) ≅
        Scheme.Spec.obj
          (op (CommRingCat.of
            (AddMonoidAlgebra ℂ (smoothInvariantExponentSubmonoid r))))) :=
  ⟨smoothQuadraticBinomialSpecIso⟩

theorem e11QuadraticBinomialSpec_isomorphic_to_invariantSpec :
    Nonempty
      (Scheme.Spec.obj
          (op (CommRingCat.of
            (((AddMonoidAlgebra ℂ E11QuadraticFreeMonoid) ⧸
              e11QuadraticBinomialIdeal ℂ)))) ≅
        Scheme.Spec.obj
          (op (CommRingCat.of
            (AddMonoidAlgebra ℂ e11InvariantExponentSubmonoid)))) :=
  ⟨e11QuadraticBinomialSpecIso⟩

end E11Paper1
