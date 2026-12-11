module

public import E11Paper1.OriginalSmoothCommonFourCover

@[expose] public section

/-! Exact equality of the ACTUAL specialized graph ideal with its pinned
coefficient presentation. No radical, saturation or reduced quotient is used. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalSmoothPinnedFaceIdeal
open OriginalSmoothActualFacePresentation OriginalSmoothActualCoefficientBase OriginalSmoothFaceNormalization

universe u
/-- Polynomial evaluation respects coefficient pins in any containing ideal. -/
theorem evaluation_mod_pins {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    {ι κ : Type u} (x : κ → MvPolynomial ι K) (g : MvPolynomial κ K →ₐ[K] R)
    (I : Ideal (MvPolynomial ι R))
    (hpins : ∀ j, MvPolynomial.map (algebraMap K R) (x j) - MvPolynomial.C (g (MvPolynomial.X j)) ∈ I)
    (p : MvPolynomial κ K) :
    Ideal.Quotient.mk I (MvPolynomial.map (algebraMap K R) (MvPolynomial.aeval x p)) =
      Ideal.Quotient.mk I (MvPolynomial.C (g p)) := by
  have h : ((Ideal.Quotient.mk I).comp (MvPolynomial.map (algebraMap K R))).comp
        (MvPolynomial.aeval x).toRingHom =
      ((Ideal.Quotient.mk I).comp MvPolynomial.C).comp g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hpins j)
  exact RingHom.congr_fun h p

def pin (k f : Fin 4) (j : Fin 4) : MvPolynomial (Fin 5) (D k) :=
  MvPolynomial.map (algebraMap ℂ (D k)) (coordinates f j) - MvPolynomial.C (polynomialHom k (MvPolynomial.X j))

def slope (k f : Fin 4) : MvPolynomial (Fin 5) (D k) :=
  MvPolynomial.map (algebraMap ℂ (D k)) (bZeroSpSubst (OriginalExceptionalFaceLattice.sparseChart f) 5)

def linearEquation (k f : Fin 4) : MvPolynomial (Fin 5) (D k) :=
  MvPolynomial.C (polynomialHom k (MvPolynomial.X 0)) - MvPolynomial.C (bUnit k : D k) * slope k f

def normalizedIdeal (k f : Fin 4) : Ideal (MvPolynomial (Fin 5) (D k)) :=
  Ideal.span (insert (linearEquation k f) (Set.range (pin k f)))

abbrev actualIdeal (k f : Fin 4) := RelativePolynomialBaseChange.equationIdeal (F k f) (coordinates f) (polynomialHom k)

theorem graph_mod_pins (k f : Fin 4) (I : Ideal (MvPolynomial (Fin 5) (D k)))
    (hpins : ∀ j, pin k f j ∈ I) :
    Ideal.Quotient.mk I (MvPolynomial.map (algebraMap ℂ (D k)) (F k f)) =
      Ideal.Quotient.mk I (linearEquation k f) := by
  have hB := evaluation_mod_pins (coordinates f) (polynomialHom k) I hpins
    (originalPencilSmoothSparsePolynomial (originalIndex k))
  rw [polynomialHom_sparse] at hB
  have h0 := sub_eq_zero.mp (show
    Ideal.Quotient.mk I (MvPolynomial.map (algebraMap ℂ (D k)) (coordinates f 0)) -
      Ideal.Quotient.mk I (MvPolynomial.C (polynomialHom k (MvPolynomial.X 0))) = 0 by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hpins 0))
  change Ideal.Quotient.mk I (MvPolynomial.map (algebraMap ℂ (D k)) (MvPolynomial.X 0)) = _ at h0
  rw [MvPolynomial.map_X] at h0
  change Ideal.Quotient.mk I (MvPolynomial.map (algebraMap ℂ (D k))
    (opIncSparse (originalIndex k) (coordinates f))) = _ at hB
  change Ideal.Quotient.mk I (MvPolynomial.map (algebraMap ℂ (D k))
      (MvPolynomial.X 0 - opIncSparse (originalIndex k) (coordinates f) *
        bZeroSpSubst (OriginalExceptionalFaceLattice.sparseChart f) 5)) = _
  simp only [map_sub, map_mul, MvPolynomial.map_X]
  rw [h0, hB]
  rfl

/-- Literal equality of ideals, hence the identity on the ambient polynomial
ring induces the comparison in both directions. -/
theorem ideal_eq (k f : Fin 4) : actualIdeal k f = normalizedIdeal k f := by
  have ha : ∀ j, pin k f j ∈ actualIdeal k f :=
    RelativePolynomialBaseChange.pin_mem (F k f) (coordinates f) (polynomialHom k)
  have hn : ∀ j, pin k f j ∈ normalizedIdeal k f :=
    fun j => Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with h | ⟨j, h⟩
    · rw [h]
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [graph_mod_pins k f _ hn]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    · exact h ▸ hn j
  · apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with h | ⟨j, h⟩
    · rw [h]
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← graph_mod_pins k f _ ha]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (RelativePolynomialBaseChange.relation_mem (F k f) (coordinates f) (polynomialHom k))
    · exact h ▸ ha j

def quotientIso (k f : Fin 4) : Presentation k f ≃ₐ[D k]
    (MvPolynomial (Fin 5) (D k) ⧸ normalizedIdeal k f) := Ideal.quotientEquivAlgOfEq (D k) (ideal_eq k f)

theorem quotientIso_mk (k f : Fin 4) (p : MvPolynomial (Fin 5) (D k)) :
    quotientIso k f (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p :=
  Ideal.quotientEquivAlgOfEq_mk _ _ _

end OriginalSmoothPinnedFaceIdeal
end
end E11Paper1
