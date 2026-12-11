module

public import E11Paper1.QuadraticPhaseRepresentations
public import E11Paper1.QuadraticMonomialSemigroups
public import E11Paper1.QuadraticPresentedAlgebras
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Polynomial actions behind the quadratic invariant rings

This file begins the algebra-level realization of the certified diagonal
phase actions on polynomial rings.  It is the missing formal object needed
to replace the character-level Gorenstein interface by a literal fixed-ring
statement.
-/

/-- The fourth-root scalar by which an E11 phase acts on one coordinate. -/
def e11PhaseScalar (q : e11DiagonalPhaseGroup) (i : Fin 4) : ℂ :=
  Complex.I ^ ((q : Fin 4 → Fin 4) i : ℕ)

@[simp]
theorem e11PhaseScalar_zero (i : Fin 4) :
    e11PhaseScalar (0 : e11DiagonalPhaseGroup) i = 1 := by
  simp [e11PhaseScalar]

theorem e11PhaseScalar_add (q p : e11DiagonalPhaseGroup) (i : Fin 4) :
    e11PhaseScalar (q + p) i = e11PhaseScalar q i * e11PhaseScalar p i := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i i)
    (e11PhaseDiagonalMatrix_add (q : Fin 4 → Fin 4) (p : Fin 4 → Fin 4))
  simpa [e11PhaseScalar, e11PhaseDiagonalMatrix] using h

@[simp]
theorem e11PhaseScalar_neg_mul (q : e11DiagonalPhaseGroup) (i : Fin 4) :
    e11PhaseScalar (-q) i * e11PhaseScalar q i = 1 := by
  rw [← e11PhaseScalar_add]
  simp

@[simp]
theorem e11PhaseScalar_mul_neg (q : e11DiagonalPhaseGroup) (i : Fin 4) :
    e11PhaseScalar q i * e11PhaseScalar (-q) i = 1 := by
  rw [mul_comm]
  exact e11PhaseScalar_neg_mul q i

/-- Evaluation homomorphism implementing the diagonal E11 phase action on
the polynomial algebra. -/
def e11PolynomialPhaseAlgHom (q : e11DiagonalPhaseGroup) :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval fun i =>
    MvPolynomial.C (e11PhaseScalar q i) * MvPolynomial.X i

@[simp]
theorem e11PolynomialPhaseAlgHom_X (q : e11DiagonalPhaseGroup) (i : Fin 4) :
    e11PolynomialPhaseAlgHom q (MvPolynomial.X i) =
      MvPolynomial.C (e11PhaseScalar q i) * MvPolynomial.X i := by
  simp [e11PolynomialPhaseAlgHom]

theorem e11PolynomialPhaseAlgHom_comp_neg (q : e11DiagonalPhaseGroup) :
    (e11PolynomialPhaseAlgHom (-q)).comp (e11PolynomialPhaseAlgHom q) =
      AlgHom.id ℂ (MvPolynomial (Fin 4) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [e11PolynomialPhaseAlgHom_X, ← mul_assoc, ← MvPolynomial.C_mul]

theorem e11PolynomialPhaseAlgHom_neg_comp (q : e11DiagonalPhaseGroup) :
    (e11PolynomialPhaseAlgHom q).comp (e11PolynomialPhaseAlgHom (-q)) =
      AlgHom.id ℂ (MvPolynomial (Fin 4) ℂ) := by
  simpa only [neg_neg] using e11PolynomialPhaseAlgHom_comp_neg (-q)

theorem e11PolynomialPhaseAlgHom_add (q p : e11DiagonalPhaseGroup) :
    e11PolynomialPhaseAlgHom (q + p) =
      (e11PolynomialPhaseAlgHom q).comp (e11PolynomialPhaseAlgHom p) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, e11PolynomialPhaseAlgHom_X, map_mul]
  rw [show e11PolynomialPhaseAlgHom q
      (MvPolynomial.C (e11PhaseScalar p i)) =
        MvPolynomial.C (e11PhaseScalar p i) from
      (e11PolynomialPhaseAlgHom q).commutes (e11PhaseScalar p i)]
  rw [e11PhaseScalar_add, MvPolynomial.C_mul]
  ac_rfl

/-- The diagonal E11 phase as an algebra automorphism of `ℂ[x₀,…,x₃]`. -/
def e11PolynomialPhaseAlgEquiv (q : e11DiagonalPhaseGroup) :
    MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  AlgEquiv.ofAlgHom (e11PolynomialPhaseAlgHom q)
    (e11PolynomialPhaseAlgHom (-q))
    (e11PolynomialPhaseAlgHom_neg_comp q)
    (e11PolynomialPhaseAlgHom_comp_neg q)

@[simp]
theorem e11PolynomialPhaseAlgEquiv_apply (q : e11DiagonalPhaseGroup)
    (p : MvPolynomial (Fin 4) ℂ) :
    e11PolynomialPhaseAlgEquiv q p = e11PolynomialPhaseAlgHom q p := rfl

/-- The certified E11 phase group represented by polynomial-algebra
automorphisms. -/
def e11PolynomialPhaseRepresentation :
    Multiplicative e11DiagonalPhaseGroup →*
      (MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) where
  toFun q := e11PolynomialPhaseAlgEquiv q.toAdd
  map_one' := by
    apply AlgEquiv.ext
    intro x
    have hzero : e11PolynomialPhaseAlgHom 0 =
        AlgHom.id ℂ (MvPolynomial (Fin 4) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [e11PolynomialPhaseAlgHom_X]
    exact AlgHom.congr_fun hzero x
  map_mul' q p := by
    apply AlgEquiv.ext
    intro x
    exact AlgHom.congr_fun
      (e11PolynomialPhaseAlgHom_add q.toAdd p.toAdd) x

/-- The literal action of the finite E11 phase group on
`ℂ[x₀,x₁,x₂,x₃]`. -/
noncomputable instance e11PolynomialPhaseMulSemiringAction :
    MulSemiringAction (Multiplicative e11DiagonalPhaseGroup)
      (MvPolynomial (Fin 4) ℂ) :=
  MulSemiringAction.compHom (MvPolynomial (Fin 4) ℂ)
    e11PolynomialPhaseRepresentation

noncomputable instance e11PolynomialPhaseSMulCommClass :
    SMulCommClass (Multiplicative e11DiagonalPhaseGroup) ℂ
      (MvPolynomial (Fin 4) ℂ) where
  smul_comm q c p := by
    change e11PolynomialPhaseAlgEquiv q.toAdd (c • p) =
      c • e11PolynomialPhaseAlgEquiv q.toAdd p
    exact (e11PolynomialPhaseAlgEquiv q.toAdd).toLinearEquiv.map_smul c p

@[simp]
theorem e11PolynomialPhase_smul_X
    (q : Multiplicative e11DiagonalPhaseGroup) (i : Fin 4) :
    q • MvPolynomial.X i =
      MvPolynomial.C (e11PhaseScalar q.toAdd i) * MvPolynomial.X i := by
  change e11PolynomialPhaseAlgEquiv q.toAdd (MvPolynomial.X i) = _
  rw [e11PolynomialPhaseAlgEquiv_apply, e11PolynomialPhaseAlgHom_X]

/-- Integral exponent of the scalar by which a phase acts on a monomial. -/
def e11PhaseWeightExponent (q : e11DiagonalPhaseGroup)
    (b : Fin 4 →₀ ℕ) : ℕ :=
  ∑ i, ((q : Fin 4 → Fin 4) i : ℕ) * b i

theorem e11PhaseScalar_finsuppProd (q : e11DiagonalPhaseGroup)
    (b : Fin 4 →₀ ℕ) :
    b.prod (fun i k => e11PhaseScalar q i ^ k) =
      Complex.I ^ e11PhaseWeightExponent q b := by
  rw [Finsupp.prod_fintype]
  · simpa [e11PhaseScalar, e11PhaseWeightExponent, ← pow_mul] using
      (Finset.prod_pow_eq_pow_sum Finset.univ
        (fun i : Fin 4 => ((q : Fin 4 → Fin 4) i : ℕ) * b i) Complex.I)
  · intro i
    simp

theorem e11PolynomialPhase_smul_monomial
    (q : Multiplicative e11DiagonalPhaseGroup) (b : Fin 4 →₀ ℕ) (c : ℂ) :
    q • MvPolynomial.monomial b c =
      MvPolynomial.monomial b
        (Complex.I ^ e11PhaseWeightExponent q.toAdd b * c) := by
  change e11PolynomialPhaseAlgHom q.toAdd (MvPolynomial.monomial b c) = _
  rw [e11PolynomialPhaseAlgHom, MvPolynomial.aeval_monomial]
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul]
  have hconstants :
      b.prod (fun i k =>
        (MvPolynomial.C (σ := Fin 4) (e11PhaseScalar q.toAdd i)) ^ k) =
        MvPolynomial.C (σ := Fin 4)
          (b.prod (fun i k => e11PhaseScalar q.toAdd i ^ k)) := by
    classical
    simp only [← map_pow]
    rw [Finsupp.prod]
    exact (map_prod (MvPolynomial.C (σ := Fin 4)) _ _).symm
  rw [hconstants, e11PhaseScalar_finsuppProd]
  rw [MvPolynomial.monomial_eq]
  simp only [MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.C_mul]
  ac_rfl

theorem complex_I_pow_eq_one_iff_mod_four_eq_zero (n : ℕ) :
    Complex.I ^ n = 1 ↔ n % 4 = 0 := by
  constructor
  · intro h
    have hrange : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      omega
    rcases hcases with hzero | hone | htwo | hthree
    · exact hzero
    · rw [complex_I_pow_mod_four n, hone] at h
      have him := congrArg Complex.im h
      norm_num at him
    · rw [complex_I_pow_mod_four n, htwo] at h
      have hre := congrArg Complex.re h
      norm_num [Complex.I_mul_I] at hre
    · rw [complex_I_pow_mod_four n, hthree] at h
      have him := congrArg Complex.im h
      norm_num [pow_succ, Complex.I_mul_I] at him
  · exact complex_I_pow_eq_one_of_mod_four_eq_zero n

/-- Reduction modulo four of a natural monomial exponent. -/
def e11ExponentResidue (b : Fin 4 →₀ ℕ) : Fin 4 → Fin 4 :=
  fun i => ⟨b i % 4, Nat.mod_lt _ (by norm_num)⟩

theorem e11PhaseWeight_mod_four_eq_pairing
    (q : e11DiagonalPhaseGroup) (b : Fin 4 →₀ ℕ) :
    e11PhaseWeightExponent q b % 4 =
      e11PhasePairing (q : Fin 4 → Fin 4) (e11ExponentResidue b) := by
  simp [e11PhaseWeightExponent, e11PhasePairing, e11ExponentResidue,
    Nat.add_mod, Nat.mul_mod, Fin.sum_univ_succ]

theorem e11CharacterResidue_exponentResidue_iff
    (b : Fin 4 →₀ ℕ) :
    E11CharacterResidue (e11ExponentResidue b) ↔
      E11InvariantExponent (fun i => b i) := by
  simp only [E11CharacterResidue, E11InvariantExponent, e11ExponentSum,
    e11ExponentResidue]
  constructor
  · rintro ⟨hsum, hparity⟩
    constructor
    · have hmod :
          (∑ i : Fin 4, b i % 4) % 4 = (∑ i : Fin 4, b i) % 4 :=
        Nat.ModEq.sum (s := Finset.univ) (fun i _ => Nat.mod_modEq (b i) 4)
      simpa [Fin.sum_univ_succ, add_assoc] using hmod.symm.trans hsum
    · intro i
      have hi := hparity i 0
      simpa [Nat.mod_mod] using hi
  · rintro ⟨hsum, hparity⟩
    constructor
    · have hmod :
          (∑ i : Fin 4, b i % 4) % 4 = (∑ i : Fin 4, b i) % 4 :=
        Nat.ModEq.sum (s := Finset.univ) (fun i _ => Nat.mod_modEq (b i) 4)
      have hsum' : (∑ i : Fin 4, b i) % 4 = 0 := by
        simpa [Fin.sum_univ_succ, add_assoc] using hsum
      exact hmod.trans hsum'
    · intro i j
      have hi := hparity i
      have hj := hparity j
      simpa [Nat.mod_mod] using hi.trans hj.symm

/-- The literal fixed subalgebra for the certified E11 diagonal action. -/
def e11PolynomialInvariantSubalgebra :
    Subalgebra ℂ (MvPolynomial (Fin 4) ℂ) :=
  FixedPoints.subalgebra ℂ (MvPolynomial (Fin 4) ℂ)
    (Multiplicative e11DiagonalPhaseGroup)

theorem mem_e11PolynomialInvariantSubalgebra_iff
    (p : MvPolynomial (Fin 4) ℂ) :
    p ∈ e11PolynomialInvariantSubalgebra ↔
      ∀ q : Multiplicative e11DiagonalPhaseGroup, q • p = p := by
  change p ∈ FixedPoints.addSubgroup
      (Multiplicative e11DiagonalPhaseGroup)
      (MvPolynomial (Fin 4) ℂ) ↔ _
  exact FixedPoints.mem_addSubgroup _ _ _

/-- A monomial belongs to the actual fixed subalgebra exactly when its
exponent belongs to the already certified E11 invariant semigroup. -/
theorem e11_monomial_mem_fixedSubalgebra_iff (b : Fin 4 →₀ ℕ) :
    MvPolynomial.monomial b (1 : ℂ) ∈
        e11PolynomialInvariantSubalgebra ↔
      E11InvariantExponent (fun i => b i) := by
  rw [mem_e11PolynomialInvariantSubalgebra_iff]
  constructor
  · intro hfixed
    apply (e11CharacterResidue_exponentResidue_iff b).mp
    apply (e11_invariant_action_iff_character_residue
      (e11ExponentResidue b)).mp
    intro q hq
    let qgroup : e11DiagonalPhaseGroup := ⟨q, hq⟩
    have hmonomial := hfixed (Multiplicative.ofAdd qgroup)
    rw [e11PolynomialPhase_smul_monomial] at hmonomial
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) ℂ => p.coeff b) hmonomial
    have hpow : Complex.I ^ e11PhaseWeightExponent qgroup b = 1 := by
      simpa using hcoeff
    have hmod := (complex_I_pow_eq_one_iff_mod_four_eq_zero _).mp hpow
    rwa [e11PhaseWeight_mod_four_eq_pairing] at hmod
  · intro hexponent q
    have hcharacter : E11CharacterResidue (e11ExponentResidue b) :=
      (e11CharacterResidue_exponentResidue_iff b).mpr hexponent
    have hinvariant : E11InvariantResidueByAction (e11ExponentResidue b) :=
      (e11_invariant_action_iff_character_residue
        (e11ExponentResidue b)).mpr hcharacter
    have hpairing := hinvariant q.toAdd q.toAdd.prop
    have hmod : e11PhaseWeightExponent q.toAdd b % 4 = 0 := by
      rwa [e11PhaseWeight_mod_four_eq_pairing]
    have hpow := complex_I_pow_eq_one_of_mod_four_eq_zero _ hmod
    rw [e11PolynomialPhase_smul_monomial, hpow, one_mul]

theorem e11PolynomialPhaseAlgEquiv_monomial
    (q : Multiplicative e11DiagonalPhaseGroup) (b : Fin 4 →₀ ℕ) (c : ℂ) :
    e11PolynomialPhaseAlgEquiv q.toAdd (MvPolynomial.monomial b c) =
      MvPolynomial.monomial b
        (Complex.I ^ e11PhaseWeightExponent q.toAdd b * c) := by
  change q • MvPolynomial.monomial b c = _
  exact e11PolynomialPhase_smul_monomial q b c

theorem e11PolynomialPhase_coeff_smul
    (q : Multiplicative e11DiagonalPhaseGroup)
    (p : MvPolynomial (Fin 4) ℂ) (b : Fin 4 →₀ ℕ) :
    (q • p).coeff b =
      Complex.I ^ e11PhaseWeightExponent q.toAdd b *
        p.coeff b := by
  rw [p.as_sum]
  change (e11PolynomialPhaseAlgEquiv q.toAdd
        (∑ v ∈ p.support, MvPolynomial.monomial v (p.coeff v))).coeff b = _
  rw [map_sum]
  simp_rw [e11PolynomialPhaseAlgEquiv_monomial]
  classical
  rw [MvPolynomial.coeff_sum]
  by_cases hb : b ∈ p.support
  · simp [hb]
  · have hbzero : p.coeff b = 0 := by
      exact Finsupp.notMem_support_iff.mp hb
    simp [hb, hbzero]

/-- A polynomial is fixed by the E11 phase group exactly when every
monomial in its support has certified invariant exponent. -/
theorem mem_e11PolynomialInvariantSubalgebra_iff_support
    (p : MvPolynomial (Fin 4) ℂ) :
    p ∈ e11PolynomialInvariantSubalgebra ↔
      ∀ b ∈ p.support, E11InvariantExponent (fun i => b i) := by
  rw [mem_e11PolynomialInvariantSubalgebra_iff]
  constructor
  · intro hfixed b hb
    apply (e11CharacterResidue_exponentResidue_iff b).mp
    apply (e11_invariant_action_iff_character_residue
      (e11ExponentResidue b)).mp
    intro q hq
    let qgroup : e11DiagonalPhaseGroup := ⟨q, hq⟩
    have hcoefficient :
        Complex.I ^ e11PhaseWeightExponent qgroup b *
            p.coeff b = p.coeff b := by
      calc
        _ = ((Multiplicative.ofAdd qgroup) • p).coeff b :=
          (e11PolynomialPhase_coeff_smul
            (Multiplicative.ofAdd qgroup) p b).symm
        _ = p.coeff b := congrArg (fun p : MvPolynomial (Fin 4) ℂ => p.coeff b)
          (hfixed (Multiplicative.ofAdd qgroup))
    have hbne : p.coeff b ≠ 0 :=
      Finsupp.mem_support_iff.mp hb
    have hpow : Complex.I ^ e11PhaseWeightExponent qgroup b = 1 := by
      apply mul_right_cancel₀ hbne
      simpa using hcoefficient
    have hmod := (complex_I_pow_eq_one_iff_mod_four_eq_zero _).mp hpow
    rwa [e11PhaseWeight_mod_four_eq_pairing] at hmod
  · intro hsupp q
    apply MvPolynomial.ext
    intro b
    rw [e11PolynomialPhase_coeff_smul]
    by_cases hb : b ∈ p.support
    · have hexponent := hsupp b hb
      have hcharacter : E11CharacterResidue (e11ExponentResidue b) :=
        (e11CharacterResidue_exponentResidue_iff b).mpr hexponent
      have hinvariant : E11InvariantResidueByAction (e11ExponentResidue b) :=
        (e11_invariant_action_iff_character_residue
          (e11ExponentResidue b)).mpr hcharacter
      have hpairing := hinvariant q.toAdd q.toAdd.prop
      have hmod : e11PhaseWeightExponent q.toAdd b % 4 = 0 := by
        rwa [e11PhaseWeight_mod_four_eq_pairing]
      rw [complex_I_pow_eq_one_of_mod_four_eq_zero _ hmod, one_mul]
    · have hbzero : p.coeff b = 0 :=
        Finsupp.notMem_support_iff.mp hb
      simp [hbzero]

/-- The invariant exponent semigroup expressed in the native finitely
supported exponent type of `MvPolynomial`. -/
def e11InvariantFinsuppSubmonoid : AddSubmonoid (Fin 4 →₀ ℕ) where
  carrier := {b | E11InvariantExponent (fun i => b i)}
  zero_mem' := (e11InvariantExponentSubmonoid).zero_mem
  add_mem' hb hc := (e11InvariantExponentSubmonoid).add_mem hb hc

/-- Conversion between the function-valued exponent semigroup used by the
finite certificates and the finitely supported exponent semigroup used by
multivariate polynomials. -/
noncomputable def e11InvariantExponentFinsuppEquiv :
    (↥e11InvariantExponentSubmonoid) ≃+ (↥e11InvariantFinsuppSubmonoid) where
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

/-- Inclusion of the invariant-exponent monoid algebra into the ambient
polynomial ring. -/
noncomputable def e11InvariantFinsuppAlgebraInclusion :
    AddMonoidAlgebra ℂ e11InvariantFinsuppSubmonoid →ₐ[ℂ]
      MvPolynomial (Fin 4) ℂ :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
    e11InvariantFinsuppSubmonoid.subtype

theorem e11InvariantFinsuppAlgebraInclusion_mem_fixed
    (f : AddMonoidAlgebra ℂ e11InvariantFinsuppSubmonoid) :
    e11InvariantFinsuppAlgebraInclusion f ∈
      e11PolynomialInvariantSubalgebra := by
  apply (mem_e11PolynomialInvariantSubalgebra_iff_support _).mpr
  intro b hb
  change b ∈ (Finsupp.mapDomain
    (fun a : e11InvariantFinsuppSubmonoid => a.val) f.coeff).support at hb
  rw [Finsupp.mapDomain_support_of_injective Subtype.val_injective] at hb
  rcases Finset.mem_image.mp hb with ⟨a, _, hab⟩
  subst b
  exact a.prop

/-- The inclusion with codomain restricted to the actual fixed subalgebra. -/
noncomputable def e11InvariantFinsuppToFixedAlgHom :
    AddMonoidAlgebra ℂ e11InvariantFinsuppSubmonoid →ₐ[ℂ]
      e11PolynomialInvariantSubalgebra :=
  (e11InvariantFinsuppAlgebraInclusion).codRestrict
    e11PolynomialInvariantSubalgebra
    e11InvariantFinsuppAlgebraInclusion_mem_fixed

theorem e11InvariantFinsuppToFixedAlgHom_bijective :
    Function.Bijective e11InvariantFinsuppToFixedAlgHom := by
  constructor
  · intro f g hfg
    apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
    exact congrArg Subtype.val hfg
  · intro p
    let f : AddMonoidAlgebra ℂ e11InvariantFinsuppSubmonoid :=
      AddMonoidAlgebra.ofCoeff
        (Finsupp.comapDomain.addMonoidHom Subtype.val_injective p.val.coeff)
    refine ⟨f, Subtype.ext ?_⟩
    apply AddMonoidAlgebra.coeff_injective
    change Finsupp.mapDomain
      (fun a : e11InvariantFinsuppSubmonoid => a.val) f.coeff = p.val.coeff
    apply Finsupp.mapDomain_comapDomain _ Subtype.val_injective
    intro b hb
    have hsupp :=
      (mem_e11PolynomialInvariantSubalgebra_iff_support p.val).mp p.prop b hb
    exact ⟨⟨b, hsupp⟩, rfl⟩

/-- Exact algebra equivalence between the E11 invariant exponent monoid
algebra and the literal fixed subalgebra of the polynomial action. -/
noncomputable def e11InvariantFinsuppAlgebraEquivFixed :
    AddMonoidAlgebra ℂ e11InvariantFinsuppSubmonoid ≃ₐ[ℂ]
      e11PolynomialInvariantSubalgebra :=
  AlgEquiv.ofBijective e11InvariantFinsuppToFixedAlgHom
    e11InvariantFinsuppToFixedAlgHom_bijective

/-- Manuscript-facing fixed-ring identification using the original E11
invariant exponent semigroup. -/
noncomputable def e11InvariantExponentAlgebraEquivFixed :
    AddMonoidAlgebra ℂ (↥e11InvariantExponentSubmonoid) ≃ₐ[ℂ]
      e11PolynomialInvariantSubalgebra :=
  (AddMonoidAlgebra.domCongr ℂ ℂ
    e11InvariantExponentFinsuppEquiv).trans
      e11InvariantFinsuppAlgebraEquivFixed

/-- The principal-binomial quadratic presentation is exactly the invariant
subring of the literal E11 polynomial action. -/
noncomputable def e11QuadraticBinomialQuotientEquivFixed :
    ((AddMonoidAlgebra ℂ E11QuadraticFreeMonoid) ⧸
        e11QuadraticBinomialIdeal ℂ) ≃ₐ[ℂ]
      e11PolynomialInvariantSubalgebra :=
  (e11QuadraticBinomialQuotientEquiv ℂ).trans
    e11InvariantExponentAlgebraEquivFixed

end

end E11Paper1
