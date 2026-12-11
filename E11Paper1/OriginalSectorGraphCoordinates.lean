module

public import E11Paper1.OriginalSectorGluedModels
public import E11Paper1.UniversalSectorPolynomialCharts
public import E11Paper1.PolynomialGraphSwap

@[expose] public section

/-! Identification of every canonical graph chart with the EXACT frozen
S/P/Q/R hypersurface. The S-chart change of free coordinate is an isomorphism
also at k=0. Original coordinates and the SAME s are retained. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorGraph

def oldIndex : Fin 15 → OriginalSectorCharts.Index :=
  ![.inl .cA, .inl .cB, .inl .cC, .inl .cD, .inl .m1, .inl .m2, .inl .m3, .inl .m4,
    .inr (.inl .u1), .inr (.inl .u2), .inr (.inl .u3), .inr (.inl .u4),
    .inr (.inr none), .inr (.inr (some .w)), .inr (.inr (some .s))]

def inverseIndex : OriginalSectorCharts.Index → Fin 15
  | .inl .cA => 0 | .inl .cB => 1 | .inl .cC => 2 | .inl .cD => 3
  | .inl .m1 => 4 | .inl .m2 => 5 | .inl .m3 => 6 | .inl .m4 => 7
  | .inr (.inl .u1) => 8 | .inr (.inl .u2) => 9 | .inr (.inl .u3) => 10 | .inr (.inl .u4) => 11
  | .inr (.inr none) => 12 | .inr (.inr (some .w)) => 13 | .inr (.inr (some .s)) => 14

def indexEquiv : Fin 15 ≃ OriginalSectorCharts.Index where
  toFun := oldIndex
  invFun := inverseIndex
  left_inv c := by fin_cases c <;> rfl
  right_inv c := by
    rcases c with c | (c | c)
    · cases c <;> rfl
    · cases c <;> rfl
    · cases c with
      | none => rfl
      | some c => cases c <;> rfl

def toricDenominator (c : Fin 15) : HypAmbient :=
  match oldIndex c with
  | .inl d => bZeroSpSubst d 5
  | _ => 0

def substitution (c : Fin 15) : HypAmbient →ₐ[ℂ] HypAmbient :=
  if c.val < 8 then PolynomialGraphSwap.subst (X 0 * toricDenominator c) else AlgHom.id ℂ HypAmbient

def oldFunction (c : Fin 15) : Fin 5 → HypAmbient :=
  ![OriginalSectorCharts.coordinates (oldIndex c) 0, OriginalSectorCharts.coordinates (oldIndex c) 1,
    OriginalSectorCharts.coordinates (oldIndex c) 2, OriginalSectorCharts.coordinates (oldIndex c) 3,
    OriginalSectorCharts.root (oldIndex c)]

def universalFunction (c : Fin 15) : Fin 5 → UniversalSectorFan.A c :=
  ![UniversalSectorFan.charMonomial c 0, UniversalSectorFan.charMonomial c 1,
    UniversalSectorFan.charMonomial c 2, -UniversalSectorFan.charMonomial c 3,
    UniversalSectorFan.charMonomial c 4]

def characterExponent (c : Fin 15) (v : Fin 6) (l : Fin 5) : ℤ :=
  ![UniversalSectorFan.matrix c 0 l, UniversalSectorFan.matrix c 1 l,
    UniversalSectorFan.matrix c 2 l,
    -UniversalSectorFan.matrix c 0 l - UniversalSectorFan.matrix c 1 l -
      UniversalSectorFan.matrix c 2 l + 2*UniversalSectorFan.matrix c 3 l +
      UniversalSectorFan.matrix c 4 l,
    UniversalSectorFan.matrix c 3 l, UniversalSectorFan.matrix c 4 l] v

def localExponents (c : Fin 15) (v : Fin 6) (l : Fin 5) : ℕ :=
  (characterExponent c v l).toNat

theorem characterExponent_eq (c : Fin 15) (v : Fin 6) (l : Fin 5) :
    UniversalSectorFan.pair (UniversalSectorFan.ray c l) (UniversalSectorFan.character v) =
      characterExponent c v l := by
  fin_cases v <;>
    simp [UniversalSectorFan.pair, UniversalSectorFan.ray, UniversalSectorFan.character,
      characterExponent, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

theorem localExponents_spec (c : Fin 15) (v : Fin 6) (l : Fin 5) :
    (UniversalSectorFan.pair (UniversalSectorFan.ray c l) (UniversalSectorFan.character v)).toNat =
      localExponents c v l := congrArg Int.toNat (characterExponent_eq c v l)

theorem monomial_rule (c : Fin 15) (v : Fin 6) :
    UniversalSectorFan.coefficientEquiv c (UniversalSectorFan.charMonomial c v) =
      UniversalSectorFan.signHom c (∏ l : Fin 5, X l ^ localExponents c v l) := by
  rw [UniversalSectorFan.coefficientEquiv_character]
  congr 1
  apply Finset.prod_congr rfl
  intro l _
  rw [localExponents_spec]

theorem denominator_free (c : Fin 15) (u : HypAmbient) :
    PolynomialGraphSwap.subst u (toricDenominator c) = toricDenominator c := by
  fin_cases c <;>
    simp [toricDenominator, oldIndex, bZeroSpSubst_explicit.1, bZeroSpSubst_explicit.2.1, bZeroSpSubst_explicit.2.2.1, bZeroSpSubst_explicit.2.2.2.1, bZeroSpSubst_explicit.2.2.2.2.1, bZeroSpSubst_explicit.2.2.2.2.2.1, bZeroSpSubst_explicit.2.2.2.2.2.2.1, bZeroSpSubst_explicit.2.2.2.2.2.2.2, PolynomialGraphSwap.subst, Function.update]

theorem coefficient_generator (c : Fin 15) (v : Fin 5) :
    UniversalSectorFan.coefficientEquiv c (universalFunction c v) = substitution c (oldFunction c v) := by
  fin_cases c <;> fin_cases v <;>
    simp [universalFunction, oldFunction, oldIndex, substitution, toricDenominator,
      monomial_rule, localExponents, characterExponent, UniversalSectorFan.matrix, UniversalSectorFan.signHom,
      UniversalSectorFan.coordinateSign, Fin.prod_univ_succ,
      OriginalSectorCharts.coordinates, OriginalSectorCharts.root,
      bZeroSpSubst_explicit.1, bZeroSpSubst_explicit.2.1, bZeroSpSubst_explicit.2.2.1, bZeroSpSubst_explicit.2.2.2.1, bZeroSpSubst_explicit.2.2.2.2.1, bZeroSpSubst_explicit.2.2.2.2.2.1, bZeroSpSubst_explicit.2.2.2.2.2.2.1, bZeroSpSubst_explicit.2.2.2.2.2.2.2,
      bZeroSSToric, bZeroResSubst, PolynomialGraphSwap.subst, Function.update] <;> ring

theorem coefficient_original (c : Fin 15) (k : Fin 4) :
    UniversalSectorFan.coefficientEquiv c (UniversalSectorFan.originalCoordinates c k) =
      substitution c (OriginalSectorCharts.coordinates (oldIndex c) k) := by
  fin_cases k
  · exact coefficient_generator c 0
  · exact coefficient_generator c 1
  · exact coefficient_generator c 2
  · exact coefficient_generator c 3

theorem coefficient_root (c : Fin 15) :
    UniversalSectorFan.coefficientEquiv c (UniversalSectorFan.charMonomial c 4) =
      substitution c (OriginalSectorCharts.root (oldIndex c)) := coefficient_generator c 4

def bPolynomial (c : Fin 15) : HypAmbient :=
  if c.val < 8 then X 0 else if c.val < 12 then X 0*X 4 else
    if c = 12 then X 0*X 1*X 2*X 4 else X 0*X 1*X 4

theorem coefficient_B (c : Fin 15) :
    UniversalSectorFan.coefficientEquiv c (UniversalSectorFan.charMonomial c 5) = bPolynomial c := by
  fin_cases c <;>
    simp [monomial_rule, localExponents, characterExponent, UniversalSectorFan.matrix, UniversalSectorFan.signHom,
      UniversalSectorFan.coordinateSign, Fin.prod_univ_succ, bPolynomial] <;> ring

end OriginalSectorGraph
end
end E11Paper1
