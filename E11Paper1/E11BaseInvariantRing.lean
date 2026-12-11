module

public import E11Paper1.QuadraticChartEquations

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# The even base algebra as the literal `{-I,I}` invariant ring
-/

def e11NegIdentityPhaseEmbedding : Fin 2 →+ e11DiagonalPhaseGroup where
  toFun q :=
    ⟨fun _ => ⟨2 * q.val, by omega⟩, by
      change (fun _ => ⟨2 * q.val, by omega⟩) ∈ e11DiagonalPhases
      fin_cases q <;> decide⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl
  map_add' q p := by
    fin_cases q <;> fin_cases p <;>
      apply Subtype.ext <;> funext i <;> apply Fin.ext <;>
        fin_cases i <;> decide

theorem e11NegIdentityPhaseEmbedding_injective :
    Function.Injective e11NegIdentityPhaseEmbedding := by
  intro q p h
  have hcoord := congrArg
    (fun z : e11DiagonalPhaseGroup => ((z.val 0).val)) h
  change 2 * q.val = 2 * p.val at hcoord
  apply Fin.ext
  omega

noncomputable def e11NegIdentityPolynomialRepresentation :
    Multiplicative (Fin 2) →*
      (MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :=
  e11PolynomialPhaseRepresentation.comp
    e11NegIdentityPhaseEmbedding.toMultiplicative

noncomputable instance :
    MulSemiringAction (Multiplicative (Fin 2))
      (MvPolynomial (Fin 4) ℂ) :=
  MulSemiringAction.compHom _ e11NegIdentityPolynomialRepresentation

noncomputable instance :
    SMulCommClass (Multiplicative (Fin 2)) ℂ
      (MvPolynomial (Fin 4) ℂ) where
  smul_comm q c p := by
    change e11PolynomialPhaseAlgEquiv
      (e11NegIdentityPhaseEmbedding q.toAdd) (c • p) =
        c • e11PolynomialPhaseAlgEquiv
          (e11NegIdentityPhaseEmbedding q.toAdd) p
    exact map_smul _ _ _

def e11EvenPolynomialInvariantSubalgebra :
    Subalgebra ℂ (MvPolynomial (Fin 4) ℂ) :=
  FixedPoints.subalgebra ℂ (MvPolynomial (Fin 4) ℂ)
    (Multiplicative (Fin 2))

theorem mem_e11EvenPolynomialInvariantSubalgebra_iff
    (p : MvPolynomial (Fin 4) ℂ) :
    p ∈ e11EvenPolynomialInvariantSubalgebra ↔
      ∀ q : Multiplicative (Fin 2), q • p = p := by
  change p ∈ FixedPoints.addSubgroup
      (Multiplicative (Fin 2)) (MvPolynomial (Fin 4) ℂ) ↔ _
  exact FixedPoints.mem_addSubgroup _ _ _

theorem e11NegIdentityPhaseWeight_one (b : Fin 4 →₀ ℕ) :
    e11PhaseWeightExponent (e11NegIdentityPhaseEmbedding 1) b =
      2 * ∑ i, b i := by
  simp [e11PhaseWeightExponent, e11NegIdentityPhaseEmbedding,
    Finset.mul_sum]

theorem e11NegIdentityPhaseWeight (q : Fin 2) (b : Fin 4 →₀ ℕ) :
    e11PhaseWeightExponent (e11NegIdentityPhaseEmbedding q) b =
      2 * q.val * ∑ i, b i := by
  simp [e11PhaseWeightExponent, e11NegIdentityPhaseEmbedding,
    Finset.mul_sum, mul_assoc]

theorem finFour_sum_eq_e11ExponentSum (b : Fin 4 →₀ ℕ) :
    (∑ i, b i) = e11ExponentSum (fun i => b i) := by
  simp only [Fin.sum_univ_four, e11ExponentSum]

theorem e11NegIdentityPolynomial_coeff_smul
    (q : Multiplicative (Fin 2))
    (p : MvPolynomial (Fin 4) ℂ) (b : Fin 4 →₀ ℕ) :
    (q • p).coeff b =
      Complex.I ^ e11PhaseWeightExponent
        (e11NegIdentityPhaseEmbedding q.toAdd) b *
          p.coeff b := by
  change ((Multiplicative.ofAdd (e11NegIdentityPhaseEmbedding q.toAdd)) • p).coeff b = _
  exact e11PolynomialPhase_coeff_smul _ _ _

/-- A polynomial is fixed by simultaneous sign change precisely when every
monomial in its support has even total degree. -/
theorem mem_e11EvenPolynomialInvariantSubalgebra_iff_support
    (p : MvPolynomial (Fin 4) ℂ) :
    p ∈ e11EvenPolynomialInvariantSubalgebra ↔
      ∀ b ∈ p.support, e11ExponentSum (fun i => b i) % 2 = 0 := by
  rw [mem_e11EvenPolynomialInvariantSubalgebra_iff]
  constructor
  · intro hfixed b hb
    let qone : Multiplicative (Fin 2) := Multiplicative.ofAdd 1
    have hcoefficient :
        Complex.I ^ e11PhaseWeightExponent
            (e11NegIdentityPhaseEmbedding 1) b *
              p.coeff b = p.coeff b := by
      calc
        _ = (qone • p).coeff b :=
          (e11NegIdentityPolynomial_coeff_smul qone p b).symm
        _ = p.coeff b :=
          congrArg (fun p : MvPolynomial (Fin 4) ℂ => p.coeff b) (hfixed qone)
    have hbne : p.coeff b ≠ 0 :=
      Finsupp.mem_support_iff.mp hb
    have hpow : Complex.I ^ e11PhaseWeightExponent
        (e11NegIdentityPhaseEmbedding 1) b = 1 := by
      apply mul_right_cancel₀ hbne
      simpa using hcoefficient
    have hmod := (complex_I_pow_eq_one_iff_mod_four_eq_zero _).mp hpow
    rw [e11NegIdentityPhaseWeight_one, finFour_sum_eq_e11ExponentSum] at hmod
    omega
  · intro hsupp q
    apply MvPolynomial.ext
    intro b
    rw [e11NegIdentityPolynomial_coeff_smul]
    by_cases hb : b ∈ p.support
    · have heven := hsupp b hb
      have hmod : e11PhaseWeightExponent
          (e11NegIdentityPhaseEmbedding q.toAdd) b % 4 = 0 := by
        rw [e11NegIdentityPhaseWeight, finFour_sum_eq_e11ExponentSum]
        have hqrange := q.toAdd.isLt
        interval_cases hq : q.toAdd.val
        all_goals simp
        all_goals omega
      rw [(complex_I_pow_eq_one_iff_mod_four_eq_zero _).mpr hmod, one_mul]
    · have hbzero : p.coeff b = 0 :=
        Finsupp.notMem_support_iff.mp hb
      simp [hbzero]

def e11EvenFinsuppSubmonoid : AddSubmonoid (Fin 4 →₀ ℕ) where
  carrier := {b | e11ExponentSum (fun i => b i) % 2 = 0}
  zero_mem' := (e11EvenExponentSubmonoid).zero_mem
  add_mem' hb hc := (e11EvenExponentSubmonoid).add_mem hb hc

noncomputable def e11EvenExponentFinsuppEquiv :
    (↥e11EvenExponentSubmonoid) ≃+ (↥e11EvenFinsuppSubmonoid) where
  toFun b := ⟨Finsupp.equivFunOnFinite.symm b.val, b.prop⟩
  invFun b := ⟨fun i => b.val i, b.prop⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    rfl
  right_inv b := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    rfl
  map_add' b c := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    rfl

noncomputable def e11EvenFinsuppAlgebraInclusion :
    AddMonoidAlgebra ℂ e11EvenFinsuppSubmonoid →ₐ[ℂ]
      MvPolynomial (Fin 4) ℂ :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ e11EvenFinsuppSubmonoid.subtype

theorem e11EvenFinsuppAlgebraInclusion_mem_fixed
    (f : AddMonoidAlgebra ℂ e11EvenFinsuppSubmonoid) :
    e11EvenFinsuppAlgebraInclusion f ∈
      e11EvenPolynomialInvariantSubalgebra := by
  apply (mem_e11EvenPolynomialInvariantSubalgebra_iff_support _).mpr
  intro b hb
  change b ∈ (Finsupp.mapDomain
    (fun a : e11EvenFinsuppSubmonoid => a.val) f.coeff).support at hb
  rw [Finsupp.mapDomain_support_of_injective Subtype.val_injective] at hb
  rcases Finset.mem_image.mp hb with ⟨a, _, hab⟩
  subst b
  exact a.prop

noncomputable def e11EvenFinsuppToFixedAlgHom :
    AddMonoidAlgebra ℂ e11EvenFinsuppSubmonoid →ₐ[ℂ]
      e11EvenPolynomialInvariantSubalgebra :=
  e11EvenFinsuppAlgebraInclusion.codRestrict
    e11EvenPolynomialInvariantSubalgebra
    e11EvenFinsuppAlgebraInclusion_mem_fixed

theorem e11EvenFinsuppToFixedAlgHom_bijective :
    Function.Bijective e11EvenFinsuppToFixedAlgHom := by
  constructor
  · intro f g hfg
    apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
    exact congrArg Subtype.val hfg
  · intro p
    let f : AddMonoidAlgebra ℂ e11EvenFinsuppSubmonoid :=
      AddMonoidAlgebra.ofCoeff
        (Finsupp.comapDomain.addMonoidHom Subtype.val_injective p.val.coeff)
    refine ⟨f, Subtype.ext ?_⟩
    apply AddMonoidAlgebra.coeff_injective
    change Finsupp.mapDomain
      (fun a : e11EvenFinsuppSubmonoid => a.val) f.coeff = p.val.coeff
    apply Finsupp.mapDomain_comapDomain _ Subtype.val_injective
    intro b hb
    have hsupp :=
      (mem_e11EvenPolynomialInvariantSubalgebra_iff_support p.val).mp
        p.prop b hb
    exact ⟨⟨b, hsupp⟩, rfl⟩

noncomputable def e11EvenFinsuppAlgebraEquivFixed :
    AddMonoidAlgebra ℂ e11EvenFinsuppSubmonoid ≃ₐ[ℂ]
      e11EvenPolynomialInvariantSubalgebra :=
  AlgEquiv.ofBijective e11EvenFinsuppToFixedAlgHom
    e11EvenFinsuppToFixedAlgHom_bijective

/-- The manuscript base algebra `A_E` is literally the fixed ring of the
simultaneous sign action on four polynomial variables. -/
noncomputable def e11EvenBaseAlgebraEquivFixed :
    E11EvenBaseAlgebra ℂ ≃ₐ[ℂ]
      e11EvenPolynomialInvariantSubalgebra :=
  (AddMonoidAlgebra.domCongr ℂ ℂ e11EvenExponentFinsuppEquiv).trans
    e11EvenFinsuppAlgebraEquivFixed

theorem e11EvenBaseAlgebraEquivFixed_single
    (a : e11EvenExponentSubmonoid) (c : ℂ) :
    (e11EvenBaseAlgebraEquivFixed (AddMonoidAlgebra.single a c)).val =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.val) c := by
  change e11EvenFinsuppAlgebraInclusion
      ((AddMonoidAlgebra.domCongr ℂ ℂ e11EvenExponentFinsuppEquiv)
        (AddMonoidAlgebra.single a c)) = _
  rw [AddMonoidAlgebra.domCongr_single]
  change AddMonoidAlgebra.mapDomain
      e11EvenFinsuppSubmonoid.subtype
      (AddMonoidAlgebra.single
        (e11EvenExponentFinsuppEquiv a) c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem e11EvenBaseQuartic_maps_to_coordinateProduct :
    (e11EvenBaseAlgebraEquivFixed (e11BaseQuarticMonomial ℂ)).val =
      ∏ i : Fin 4, MvPolynomial.X i := by
  rw [e11BaseQuarticMonomial, e11EvenBaseAlgebraEquivFixed_single]
  change MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => 1)) 1 = _
  have hexponent :
      Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => 1) =
        ∑ i : Fin 4, Finsupp.single i 1 := by
    apply Finsupp.ext
    intro i
    simp [Finsupp.single_apply]
  rw [hexponent, MvPolynomial.monomial_sum_one]
  rfl

end

end E11Paper1
