module

public import E11Paper1.OriginalSmoothActualFaceLocalization

@[expose] public section

/-! Elimination of a literal pinned free variable, with both inverse maps.
The remaining relations are arbitrary; no radical or saturation is taken. -/
namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace PinnedVariableElimination
universe u
variable {R : Type u} [CommRing R] {n : ℕ} {κ : Type u}
  (c : R) (p : κ → MvPolynomial (Fin n) R)

def sourceIdeal : Ideal (MvPolynomial (Fin (n+1)) R) :=
  Ideal.span (insert (MvPolynomial.X 0 - MvPolynomial.C c)
    (Set.range (fun j => MvPolynomial.rename Fin.succ (p j))))
def targetIdeal : Ideal (MvPolynomial (Fin n) R) := Ideal.span (Set.range p)
abbrev Source := MvPolynomial (Fin (n+1)) R ⧸ sourceIdeal c p
abbrev Target := MvPolynomial (Fin n) R ⧸ targetIdeal p

def eliminate : MvPolynomial (Fin (n+1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.C c) MvPolynomial.X)

theorem eliminate_rename (q : MvPolynomial (Fin n) R) :
    eliminate c (MvPolynomial.rename Fin.succ q) = q := by
  have h : (eliminate c).comp (MvPolynomial.rename Fin.succ) = AlgHom.id R (MvPolynomial (Fin n) R) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [eliminate]
  exact AlgHom.congr_fun h q

def forward : Source c p →ₐ[R] Target p :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R _).comp (eliminate c)) (by
    change sourceIdeal c p ≤ RingHom.ker (((Ideal.Quotient.mkₐ R (targetIdeal p)).comp (eliminate c)).toRingHom)
    apply Ideal.span_le.mpr
    intro q hq
    rcases Set.mem_insert_iff.mp hq with h | ⟨j, h⟩
    · rw [h]
      change Ideal.Quotient.mk _ (eliminate c (MvPolynomial.X 0 - MvPolynomial.C c)) = 0
      simp [eliminate]
    · rw [← h]
      change Ideal.Quotient.mk _ (eliminate c (MvPolynomial.rename Fin.succ (p j))) = 0
      rw [eliminate_rename]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩))

def backward : Target p →ₐ[R] Source c p :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R _).comp (MvPolynomial.rename Fin.succ)) (by
    change targetIdeal p ≤ RingHom.ker (((Ideal.Quotient.mkₐ R (sourceIdeal c p)).comp (MvPolynomial.rename Fin.succ)).toRingHom)
    apply Ideal.span_le.mpr
    rintro q ⟨j,h⟩
    rw [← h]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j,rfl⟩)))

theorem forward_mk (q : MvPolynomial (Fin (n+1)) R) :
    forward c p (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (eliminate c q) :=
  Ideal.Quotient.lift_mk _ _ _
theorem backward_mk (q : MvPolynomial (Fin n) R) :
    backward c p (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (MvPolynomial.rename Fin.succ q) :=
  Ideal.Quotient.lift_mk _ _ _

theorem forward_backward : (forward c p).comp (backward c p) = AlgHom.id R _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  change forward c p (backward c p (Ideal.Quotient.mk _ (MvPolynomial.X j))) = Ideal.Quotient.mk _ (MvPolynomial.X j)
  rw [backward_mk, forward_mk, eliminate_rename]

theorem backward_forward : (backward c p).comp (forward c p) = AlgHom.id R _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  change backward c p (forward c p (Ideal.Quotient.mk _ (MvPolynomial.X j))) = Ideal.Quotient.mk _ (MvPolynomial.X j)
  rw [forward_mk, backward_mk]
  refine Fin.cases ?_ (fun l => ?_) j
  · have h : Ideal.Quotient.mk (sourceIdeal c p) (MvPolynomial.X 0 - MvPolynomial.C c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [map_sub, sub_eq_zero] at h
    simpa [eliminate] using h.symm
  · simp [eliminate]

def quotientIso : Source c p ≃ₐ[R] Target p :=
  AlgEquiv.ofAlgHom (forward c p) (backward c p) (forward_backward c p) (backward_forward c p)

theorem quotientIso_mk (q : MvPolynomial (Fin (n+1)) R) :
    quotientIso c p (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (eliminate c q) := forward_mk c p q

end PinnedVariableElimination
end
end E11Paper1
