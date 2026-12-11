module

public import E11Paper1.InvariantRingNormality
public import Mathlib.AlgebraicGeometry.AffineScheme

@[expose] public section

namespace E11Paper1

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

/-! Scheme-level forms of the literal fixed-ring equivalences. -/

noncomputable def smoothQuadraticBinomialFixedSpecIso {r : ℕ}
    [Nonempty (Fin r)]
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    Scheme.Spec.obj
        (op (CommRingCat.of
          (((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid r)) ⧸
            smoothQuadraticBinomialIdeal ℂ r)))) ≅
      Scheme.Spec.obj
        (op (CommRingCat.of (smoothPolynomialInvariantSubalgebra r))) :=
  (Scheme.Spec.mapIso
    (RingEquiv.toCommRingCatIso
      (smoothQuadraticBinomialQuotientEquivFixed hcharacter).toRingEquiv).op).symm

noncomputable def e11QuadraticBinomialFixedSpecIso :
    Scheme.Spec.obj
        (op (CommRingCat.of
          (((AddMonoidAlgebra ℂ E11QuadraticFreeMonoid) ⧸
            e11QuadraticBinomialIdeal ℂ)))) ≅
      Scheme.Spec.obj
        (op (CommRingCat.of e11PolynomialInvariantSubalgebra)) :=
  (Scheme.Spec.mapIso
    (RingEquiv.toCommRingCatIso
      e11QuadraticBinomialQuotientEquivFixed.toRingEquiv).op).symm

noncomputable def smoothQuadraticBinomialFixedSpecIsoOne :=
  smoothQuadraticBinomialFixedSpecIso
    smooth_invariant_action_iff_common_parity_one

noncomputable def smoothQuadraticBinomialFixedSpecIsoTwo :=
  smoothQuadraticBinomialFixedSpecIso
    smooth_invariant_action_iff_common_parity_two

noncomputable def smoothQuadraticBinomialFixedSpecIsoThree :=
  smoothQuadraticBinomialFixedSpecIso
    smooth_invariant_action_iff_common_parity_three

noncomputable def smoothQuadraticBinomialFixedSpecIsoFour :=
  smoothQuadraticBinomialFixedSpecIso
    smooth_invariant_action_iff_common_parity_four

end

end E11Paper1
