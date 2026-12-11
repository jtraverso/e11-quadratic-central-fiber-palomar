module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

namespace E11Paper1

noncomputable section

variable (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra R A]
  (e : A ≃ₐ[R] MvPolynomial (Fin 4) R) (T : Finset (Fin 4))

def coordinateStratumIdeal : Ideal A :=
  ⨆ k ∈ T, Ideal.span {e.symm (MvPolynomial.X k)}

def coordinateStratumEvaluation : A →ₐ[R] MvPolynomial {k : Fin 4 // k ∉ T} R := by
  classical
  exact (MvPolynomial.aeval (fun k => if h : k ∈ T then 0 else MvPolynomial.X ⟨k, h⟩)).comp
    e.toAlgHom

theorem coordinateStratumEvaluation_annihilates :
    coordinateStratumIdeal R e T ≤ RingHom.ker (coordinateStratumEvaluation R e T) := by
  classical
  refine iSup_le fun k => iSup_le fun hk => Ideal.span_le.mpr ?_
  intro a ha
  obtain rfl := Set.mem_singleton_iff.mp ha
  change coordinateStratumEvaluation R e T (e.symm (MvPolynomial.X k)) = 0
  simp [coordinateStratumEvaluation, hk]

def coordinateStratumQuotientEvaluation :
    (A ⧸ coordinateStratumIdeal R e T) →ₐ[R] MvPolynomial {k : Fin 4 // k ∉ T} R :=
  Ideal.Quotient.liftₐ _ (coordinateStratumEvaluation R e T)
    (fun _ ha => coordinateStratumEvaluation_annihilates R e T ha)

def coordinateStratumRemainingCoordinates :
    MvPolynomial {k : Fin 4 // k ∉ T} R →ₐ[R] (A ⧸ coordinateStratumIdeal R e T) :=
  ((Ideal.Quotient.mkₐ R _).comp e.symm.toAlgHom).comp (MvPolynomial.rename Subtype.val)

theorem coordinateStratumQuotientEvaluation_leftInverse :
    (coordinateStratumQuotientEvaluation R e T).comp
      (coordinateStratumRemainingCoordinates R e T) = AlgHom.id R _ := by
  classical
  apply MvPolynomial.algHom_ext
  intro k
  simp [coordinateStratumQuotientEvaluation, coordinateStratumRemainingCoordinates,
    coordinateStratumEvaluation]
  change coordinateStratumEvaluation R e T (e.symm (MvPolynomial.X k.val)) = _
  simp [coordinateStratumEvaluation, k.property]

theorem coordinateStratumQuotientEvaluation_rightInverse :
    (coordinateStratumRemainingCoordinates R e T).comp
      (coordinateStratumQuotientEvaluation R e T) = AlgHom.id R _ := by
  classical
  apply Ideal.Quotient.algHom_ext
  apply (AlgHom.cancel_right (f := e.symm.toAlgHom) e.symm.surjective).mp
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hk : k ∈ T
  · have hle : Ideal.span {e.symm (MvPolynomial.X k)} ≤ coordinateStratumIdeal R e T :=
      le_iSup_of_le k (le_iSup_of_le hk le_rfl)
    have hm : e.symm (MvPolynomial.X k) ∈ coordinateStratumIdeal R e T :=
      hle (Ideal.subset_span (by simp))
    simp [coordinateStratumQuotientEvaluation, coordinateStratumRemainingCoordinates,
      coordinateStratumEvaluation, Ideal.Quotient.eq_zero_iff_mem.mpr hm]
  · simp [coordinateStratumQuotientEvaluation, coordinateStratumRemainingCoordinates,
      coordinateStratumEvaluation]
    change Ideal.Quotient.mk (coordinateStratumIdeal R e T)
      (e.symm (MvPolynomial.rename Subtype.val
        (coordinateStratumEvaluation R e T (e.symm (MvPolynomial.X k))))) = _
    simp [coordinateStratumEvaluation, hk]

/-- A labelled coordinate intersection has exactly the remaining polynomial
coordinates, including the empty and the full set of vanishing coordinates. -/
def coordinateStratumQuotientEquiv :
    (A ⧸ coordinateStratumIdeal R e T) ≃ₐ[R] MvPolynomial {k : Fin 4 // k ∉ T} R :=
  AlgEquiv.ofAlgHom (coordinateStratumQuotientEvaluation R e T)
    (coordinateStratumRemainingCoordinates R e T)
    (coordinateStratumQuotientEvaluation_leftInverse R e T)
    (coordinateStratumQuotientEvaluation_rightInverse R e T)

theorem coordinateStratumQuotient_smooth : Algebra.Smooth R (A ⧸ coordinateStratumIdeal R e T) := by
  letI : Algebra.Smooth R (MvPolynomial {k : Fin 4 // k ∉ T} R) :=
    ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv (coordinateStratumQuotientEquiv R e T).symm

end
end E11Paper1
