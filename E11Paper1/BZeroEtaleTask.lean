module

public import E11Paper1.OriginalPencilBZeroTransversality
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section

namespace E11Paper1.BZeroEtaleTask
noncomputable section
open MvPolynomial Polynomial

-- Four base coordinates: (x0,x1,x3,b). x2 is the quartic root.
abbrev Base := MvPolynomial (Fin 4) ℂ
def leading : Base := 1 + MvPolynomial.X 0^4 * MvPolynomial.X 1^4
def residual : Base :=
  MvPolynomial.X 2^2 + MvPolynomial.X 1^4 + 1 +
    MvPolynomial.X 0^4 * MvPolynomial.X 2^4 - MvPolynomial.X 3
abbrev BaseOpen := Localization.Away leading
def quartic : Polynomial BaseOpen :=
  Polynomial.X^4 + Polynomial.C
    (IsLocalization.Away.invSelf leading * algebraMap Base BaseOpen residual)

abbrev OriginalCoefficients := MvPolynomial (Fin 4) ℂ
def originalLeading : OriginalCoefficients :=
  1 + MvPolynomial.X 0^4 * MvPolynomial.X 1^4
def originalOpenElement : OriginalCoefficients :=
  originalLeading * pderiv 2 (originalPencilSmoothSparsePolynomial 0) * MvPolynomial.X 2
abbrev OriginalOpen := Localization.Away originalOpenElement

def coordinateSubstitution : Base →+* OriginalCoefficients :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : ℂ →+* OriginalCoefficients)
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 3,
      originalPencilSmoothSparsePolynomial 0]
def coordinateSubstitutionOpen : Base →+* OriginalOpen :=
  (algebraMap OriginalCoefficients OriginalOpen).comp coordinateSubstitution

-- Request a CONCRETE witness, NOT an extra hypothesis supplying the equivalence.
structure CoordinatePresentation where
  baseMap : BaseOpen →+* OriginalOpen
  baseMap_on_coefficients :
    baseMap.comp (algebraMap Base BaseOpen) = coordinateSubstitutionOpen
  pair : StandardEtalePair BaseOpen
  pair_f : pair.f = quartic
  pair_g : pair.g = quartic.derivative * Polynomial.X
  equiv : pair.Ring ≃+* OriginalOpen
  equiv_on_base : ∀ r : BaseOpen,
    equiv (algebraMap BaseOpen pair.Ring r) = baseMap r
  equiv_on_root :
    equiv pair.X = algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 2)

def CoordinateGoal : Prop := Nonempty CoordinatePresentation

def PointGoal : Prop :=
  MvPolynomial.eval bZeroPoint originalOpenElement ≠ 0

-- Etaleness is relative to the ACTUAL new-coordinate morphism, not smoothness
-- of the singular original hypersurface, which is known to be false.
def EtaleGoal : Prop :=
  ∃ p : CoordinatePresentation, @Algebra.Etale BaseOpen OriginalOpen
    _ _ p.baseMap.toAlgebra

-- Preserve the whole literal original equation, not only its value at the point.
def EquationGoal : Prop :=
  ∃ p : CoordinatePresentation,
    p.baseMap (algebraMap Base BaseOpen (MvPolynomial.X 3)) =
      algebraMap OriginalCoefficients OriginalOpen (originalPencilSmoothSparsePolynomial 0) ∧
    ∀ t : OriginalOpen,
      (∏ k : Fin 4, algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X k)) +
        t * p.baseMap (algebraMap Base BaseOpen (MvPolynomial.X 3)) =
      algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 0) *
        algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 1) *
        algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 2) *
        algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 3) +
          t * algebraMap OriginalCoefficients OriginalOpen (originalPencilSmoothSparsePolynomial 0)

#check CoordinateGoal
#check PointGoal
#check EtaleGoal
#check EquationGoal
end
end E11Paper1.BZeroEtaleTask

