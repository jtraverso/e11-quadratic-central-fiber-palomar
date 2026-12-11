module

public import E11Paper1.OriginalSmoothActualFaceLocalization

@[expose] public section

/-! The actual smooth face relations and the normalized original-coordinate
pins are related by the canonical unit twist, on the exact ideals. -/
namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace OriginalSmoothIntrinsicUnitQuotient
open OriginalExceptionalFaceLattice OriginalSmoothFaceNormalization
  OriginalSmoothActualCoefficientBase
abbrev Ambient (k f : Fin 4) := AddMonoidAlgebra (D k) (sparseDual f)

def normalizedRelation (k f : Fin 4) (j : Fin 4) : Ambient k f :=
  monomial k f j.castSucc - algebraMap (D k) (Ambient k f) (polynomialHom k (MvPolynomial.X j))
def actualRelation (k f : Fin 4) : Fin 4 → Ambient k f :=
  ![algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 0)) -
      algebraMap (D k) _ (bUnit k : D k) * monomial k f 0,
    monomial k f 1 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 1)),
    monomial k f 2 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 2)),
    -monomial k f 3 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 3))]

def normalizedIdeal (k f : Fin 4) : Ideal (Ambient k f) := Ideal.span (Set.range (normalizedRelation k f))
def actualIdeal (k f : Fin 4) : Ideal (Ambient k f) := Ideal.span (Set.range (actualRelation k f))

theorem twist_A_mul (k f : Fin 4) : twist k f (monomial k f 0) =
    algebraMap (D k) _ (bUnit k : D k) * monomial k f 0 := by
  rw [twist_A]
  change AddMonoidAlgebra.single _ (bUnit k : D k) =
    AddMonoidAlgebra.single 0 (bUnit k : D k) * AddMonoidAlgebra.single _ 1
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem twist_relation (k f : Fin 4) (j : Fin 4) :
    twist k f (normalizedRelation k f j) =
      if j = 0 then -actualRelation k f j else actualRelation k f j := by
  fin_cases j
  · change twist k f (monomial k f 0 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 0))) =
      -(algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 0)) - algebraMap (D k) _ (bUnit k : D k) * monomial k f 0)
    rw [map_sub, twist_A_mul, AlgEquiv.commutes, neg_sub]
  · change twist k f (monomial k f 1 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 1))) =
      monomial k f 1 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 1))
    rw [map_sub, twist_B, AlgEquiv.commutes]
  · change twist k f (monomial k f 2 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 2))) =
      monomial k f 2 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 2))
    rw [map_sub, twist_C, AlgEquiv.commutes]
  · change twist k f (monomial k f 3 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 3))) =
      -monomial k f 3 - algebraMap (D k) _ (polynomialHom k (MvPolynomial.X 3))
    rw [map_sub, twist_D, AlgEquiv.commutes]
    congr 1
    exact AddMonoidAlgebra.single_neg (faceCharacter f 3) (1 : D k)

theorem ideal_map (k f : Fin 4) : (normalizedIdeal k f).map (twist k f).toRingHom = actualIdeal k f := by
  apply le_antisymm
  · apply (Ideal.map_le_iff_le_comap).mpr
    apply Ideal.span_le.mpr
    rintro q ⟨j,h⟩
    rw [← h]
    change twist k f (normalizedRelation k f j) ∈ actualIdeal k f
    rw [twist_relation]
    have hj : actualRelation k f j ∈ actualIdeal k f := Ideal.subset_span ⟨j,rfl⟩
    split_ifs
    · exact (actualIdeal k f).neg_mem hj
    · exact hj
  · apply Ideal.span_le.mpr
    rintro q ⟨j,h⟩
    rw [← h]
    have hj : twist k f (normalizedRelation k f j) ∈ (normalizedIdeal k f).map (twist k f).toRingHom :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j,rfl⟩)
    rw [twist_relation] at hj
    split_ifs at hj with h0
    · exact (Ideal.neg_mem_iff _).mp hj
    · exact hj

def quotientIso (k f : Fin 4) :
    (Ambient k f ⧸ normalizedIdeal k f) ≃ₐ[D k] (Ambient k f ⧸ actualIdeal k f) :=
  Ideal.quotientEquivAlg _ _ (twist k f) (ideal_map k f).symm

theorem quotientIso_mk (k f : Fin 4) (q : Ambient k f) :
    quotientIso k f (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (twist k f q) := rfl

/-- The original root equals delta times the normalized root, even on s=0. -/
theorem literal_s (k f : Fin 4) : quotientIso k f (Ideal.Quotient.mk _
    (algebraMap (D k) _ (delta k : D k) * monomial k f 4)) =
      Ideal.Quotient.mk _ (monomial k f 4) := by
  rw [quotientIso_mk, map_mul, AlgEquiv.commutes, OriginalSmoothFaceNormalization.literal_s]

end OriginalSmoothIntrinsicUnitQuotient
end
end E11Paper1
