module

public import E11Paper1.QuadraticPolynomialActions

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Polynomial actions for the smooth quadratic charts

The smooth charts use the determinant-one diagonal sign group.  This file
constructs that group and its literal action on the polynomial algebra in a
dimension-uniform form; the four manuscript chart types are obtained by
specializing `r` to `1,2,3,4`.
-/

/-- Sum of sign exponents, valued directly in `Fin 2`. -/
def smoothPhaseSumHom (r : ℕ) : (Fin r → Fin 2) →+ Fin 2 where
  toFun q := ∑ i, q i
  map_zero' := by simp
  map_add' q p := by simp [Finset.sum_add_distrib]

/-- The determinant-one sign group in arbitrary chart dimension. -/
def smoothPolynomialPhaseGroup (r : ℕ) : AddSubgroup (Fin r → Fin 2) :=
  (smoothPhaseSumHom r).ker

theorem finTwo_val_finsetSum {α : Type*} (s : Finset α)
    (f : α → Fin 2) :
    ((∑ i ∈ s, f i : Fin 2) : ℕ) =
      (∑ i ∈ s, (f i : ℕ)) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp [ha, Fin.val_add, ih, Nat.add_mod]

theorem mem_smoothPolynomialPhaseGroup_iff
    {r : ℕ} (q : Fin r → Fin 2) :
    q ∈ smoothPolynomialPhaseGroup r ↔ q ∈ smoothDetOnePhases r := by
  rw [show q ∈ smoothPolynomialPhaseGroup r ↔ smoothPhaseSumHom r q = 0 by rfl]
  rw [mem_smoothDetOnePhases_iff_determinantExponent_zero]
  apply Iff.intro
  · intro h
    have hv := congrArg Fin.val h
    simpa [smoothPhaseSumHom, smoothPhaseDeterminantExponent,
      finTwo_val_finsetSum] using hv
  · intro h
    apply Fin.ext
    simpa [smoothPhaseSumHom, smoothPhaseDeterminantExponent,
      finTwo_val_finsetSum] using h

/-- Complex sign scalar by which a smooth phase acts on one coordinate. -/
def smoothPhaseScalar {r : ℕ} (q : smoothPolynomialPhaseGroup r)
    (i : Fin r) : ℂ :=
  (-1 : ℂ) ^ ((q : Fin r → Fin 2) i : ℕ)

@[simp]
theorem smoothPhaseScalar_zero {r : ℕ} (i : Fin r) :
    smoothPhaseScalar (0 : smoothPolynomialPhaseGroup r) i = 1 := by
  simp [smoothPhaseScalar]

theorem smoothPhaseScalar_add {r : ℕ}
    (q p : smoothPolynomialPhaseGroup r) (i : Fin r) :
    smoothPhaseScalar (q + p) i =
      smoothPhaseScalar q i * smoothPhaseScalar p i := by
  change (-1 : ℂ) ^ ((((q + p : smoothPolynomialPhaseGroup r) :
    Fin r → Fin 2) i : Fin 2) : ℕ) = _
  simp only [smoothPhaseScalar]
  rw [show (((q + p : smoothPolynomialPhaseGroup r) :
      Fin r → Fin 2) i : Fin 2) = q.val i + p.val i by rfl,
    Fin.val_add, ← pow_add]
  exact (neg_one_pow_eq_pow_mod_two
    ((q.val i : ℕ) + (p.val i : ℕ))).symm

@[simp]
theorem smoothPhaseScalar_neg_mul {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) (i : Fin r) :
    smoothPhaseScalar (-q) i * smoothPhaseScalar q i = 1 := by
  rw [← smoothPhaseScalar_add]
  simp

@[simp]
theorem smoothPhaseScalar_mul_neg {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) (i : Fin r) :
    smoothPhaseScalar q i * smoothPhaseScalar (-q) i = 1 := by
  rw [mul_comm]
  exact smoothPhaseScalar_neg_mul q i

/-- Diagonal sign action on the smooth polynomial algebra. -/
def smoothPolynomialPhaseAlgHom {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) :
    MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
  MvPolynomial.aeval fun i =>
    MvPolynomial.C (smoothPhaseScalar q i) * MvPolynomial.X i

@[simp]
theorem smoothPolynomialPhaseAlgHom_X {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) (i : Fin r) :
    smoothPolynomialPhaseAlgHom q (MvPolynomial.X i) =
      MvPolynomial.C (smoothPhaseScalar q i) * MvPolynomial.X i := by
  simp [smoothPolynomialPhaseAlgHom]

theorem smoothPolynomialPhaseAlgHom_comp_neg {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) :
    (smoothPolynomialPhaseAlgHom (-q)).comp (smoothPolynomialPhaseAlgHom q) =
      AlgHom.id ℂ (MvPolynomial (Fin r) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [smoothPolynomialPhaseAlgHom_X, ← mul_assoc, ← MvPolynomial.C_mul]

theorem smoothPolynomialPhaseAlgHom_neg_comp {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) :
    (smoothPolynomialPhaseAlgHom q).comp (smoothPolynomialPhaseAlgHom (-q)) =
      AlgHom.id ℂ (MvPolynomial (Fin r) ℂ) := by
  simpa only [neg_neg] using smoothPolynomialPhaseAlgHom_comp_neg (-q)

theorem smoothPolynomialPhaseAlgHom_add {r : ℕ}
    (q p : smoothPolynomialPhaseGroup r) :
    smoothPolynomialPhaseAlgHom (q + p) =
      (smoothPolynomialPhaseAlgHom q).comp (smoothPolynomialPhaseAlgHom p) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, smoothPolynomialPhaseAlgHom_X, map_mul]
  rw [show smoothPolynomialPhaseAlgHom q
      (MvPolynomial.C (smoothPhaseScalar p i)) =
        MvPolynomial.C (smoothPhaseScalar p i) from
      (smoothPolynomialPhaseAlgHom q).commutes (smoothPhaseScalar p i)]
  rw [smoothPhaseScalar_add, MvPolynomial.C_mul]
  ac_rfl

/-- A smooth sign phase as a polynomial-algebra automorphism. -/
def smoothPolynomialPhaseAlgEquiv {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) :
    MvPolynomial (Fin r) ℂ ≃ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
  AlgEquiv.ofAlgHom (smoothPolynomialPhaseAlgHom q)
    (smoothPolynomialPhaseAlgHom (-q))
    (smoothPolynomialPhaseAlgHom_neg_comp q)
    (smoothPolynomialPhaseAlgHom_comp_neg q)

@[simp]
theorem smoothPolynomialPhaseAlgEquiv_apply {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) (p : MvPolynomial (Fin r) ℂ) :
    smoothPolynomialPhaseAlgEquiv q p = smoothPolynomialPhaseAlgHom q p := rfl

/-- Dimension-uniform representation of the determinant-one sign group by
polynomial-algebra automorphisms. -/
def smoothPolynomialPhaseRepresentation (r : ℕ) :
    Multiplicative (smoothPolynomialPhaseGroup r) →*
      (MvPolynomial (Fin r) ℂ ≃ₐ[ℂ] MvPolynomial (Fin r) ℂ) where
  toFun q := smoothPolynomialPhaseAlgEquiv q.toAdd
  map_one' := by
    apply AlgEquiv.ext
    intro x
    have hzero : smoothPolynomialPhaseAlgHom
          (0 : smoothPolynomialPhaseGroup r) =
        AlgHom.id ℂ (MvPolynomial (Fin r) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [smoothPolynomialPhaseAlgHom_X]
    exact AlgHom.congr_fun hzero x
  map_mul' q p := by
    apply AlgEquiv.ext
    intro x
    exact AlgHom.congr_fun
      (smoothPolynomialPhaseAlgHom_add q.toAdd p.toAdd) x

noncomputable instance smoothPolynomialPhaseMulSemiringAction (r : ℕ) :
    MulSemiringAction (Multiplicative (smoothPolynomialPhaseGroup r))
      (MvPolynomial (Fin r) ℂ) :=
  MulSemiringAction.compHom (MvPolynomial (Fin r) ℂ)
    (smoothPolynomialPhaseRepresentation r)

noncomputable instance smoothPolynomialPhaseSMulCommClass (r : ℕ) :
    SMulCommClass (Multiplicative (smoothPolynomialPhaseGroup r)) ℂ
      (MvPolynomial (Fin r) ℂ) where
  smul_comm q c p := by
    change smoothPolynomialPhaseAlgEquiv q.toAdd (c • p) =
      c • smoothPolynomialPhaseAlgEquiv q.toAdd p
    exact (smoothPolynomialPhaseAlgEquiv q.toAdd).toLinearEquiv.map_smul c p

@[simp]
theorem smoothPolynomialPhase_smul_X {r : ℕ}
    (q : Multiplicative (smoothPolynomialPhaseGroup r)) (i : Fin r) :
    q • MvPolynomial.X i =
      MvPolynomial.C (smoothPhaseScalar q.toAdd i) * MvPolynomial.X i := by
  change smoothPolynomialPhaseAlgEquiv q.toAdd (MvPolynomial.X i) = _
  rw [smoothPolynomialPhaseAlgEquiv_apply, smoothPolynomialPhaseAlgHom_X]

def smoothPhaseWeightExponent {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) (b : Fin r →₀ ℕ) : ℕ :=
  ∑ i, ((q : Fin r → Fin 2) i : ℕ) * b i

theorem smoothPhaseScalar_finsuppProd {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) (b : Fin r →₀ ℕ) :
    b.prod (fun i k => smoothPhaseScalar q i ^ k) =
      (-1 : ℂ) ^ smoothPhaseWeightExponent q b := by
  rw [Finsupp.prod_fintype]
  · simpa [smoothPhaseScalar, smoothPhaseWeightExponent, ← pow_mul] using
      (Finset.prod_pow_eq_pow_sum Finset.univ
        (fun i : Fin r => ((q : Fin r → Fin 2) i : ℕ) * b i) (-1 : ℂ))
  · intro i
    simp

theorem smoothPolynomialPhase_smul_monomial {r : ℕ}
    (q : Multiplicative (smoothPolynomialPhaseGroup r))
    (b : Fin r →₀ ℕ) (c : ℂ) :
    q • MvPolynomial.monomial b c =
      MvPolynomial.monomial b
        ((-1 : ℂ) ^ smoothPhaseWeightExponent q.toAdd b * c) := by
  change smoothPolynomialPhaseAlgHom q.toAdd (MvPolynomial.monomial b c) = _
  rw [smoothPolynomialPhaseAlgHom, MvPolynomial.aeval_monomial]
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul]
  have hconstants :
      b.prod (fun i k =>
        (MvPolynomial.C (σ := Fin r) (smoothPhaseScalar q.toAdd i)) ^ k) =
        MvPolynomial.C (σ := Fin r)
          (b.prod (fun i k => smoothPhaseScalar q.toAdd i ^ k)) := by
    classical
    simp only [← map_pow]
    rw [Finsupp.prod]
    exact (map_prod (MvPolynomial.C (σ := Fin r)) _ _).symm
  rw [hconstants, smoothPhaseScalar_finsuppProd]
  rw [MvPolynomial.monomial_eq]
  simp only [MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.C_mul]
  ac_rfl

theorem complex_neg_one_pow_eq_one_iff_mod_two_eq_zero (n : ℕ) :
    (-1 : ℂ) ^ n = 1 ↔ n % 2 = 0 := by
  rw [neg_one_pow_eq_pow_mod_two]
  have hrange : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases hcase : n % 2 <;> norm_num [hcase]

def smoothExponentResidue {r : ℕ} (b : Fin r →₀ ℕ) : Fin r → Fin 2 :=
  fun i => ⟨b i % 2, Nat.mod_lt _ (by norm_num)⟩

theorem smoothPhaseWeight_mod_two_eq_pairing {r : ℕ}
    (q : smoothPolynomialPhaseGroup r) (b : Fin r →₀ ℕ) :
    smoothPhaseWeightExponent q b % 2 =
      smoothPhasePairing (q : Fin r → Fin 2) (smoothExponentResidue b) := by
  simp only [smoothPhaseWeightExponent, smoothPhasePairing, smoothExponentResidue]
  exact Nat.ModEq.sum fun i _ => (((b i).mod_modEq 2).mul_left (q.val i).val).symm

theorem smoothKummerResidue_exponentResidue_iff {r : ℕ}
    (b : Fin r →₀ ℕ) :
    SmoothKummerResidue r (smoothExponentResidue b) ↔
      SmoothInvariantExponent (fun i => b i) := by
  constructor
  · intro h i j
    have hij := congrArg Fin.val (h i j)
    simpa [smoothExponentResidue] using hij
  · intro h i j
    apply Fin.ext
    simpa [smoothExponentResidue] using h i j

def smoothPolynomialInvariantSubalgebra (r : ℕ) :
    Subalgebra ℂ (MvPolynomial (Fin r) ℂ) :=
  FixedPoints.subalgebra ℂ (MvPolynomial (Fin r) ℂ)
    (Multiplicative (smoothPolynomialPhaseGroup r))

theorem mem_smoothPolynomialInvariantSubalgebra_iff {r : ℕ}
    (p : MvPolynomial (Fin r) ℂ) :
    p ∈ smoothPolynomialInvariantSubalgebra r ↔
      ∀ q : Multiplicative (smoothPolynomialPhaseGroup r), q • p = p := by
  change p ∈ FixedPoints.addSubgroup
      (Multiplicative (smoothPolynomialPhaseGroup r))
      (MvPolynomial (Fin r) ℂ) ↔ _
  exact FixedPoints.mem_addSubgroup _ _ _

theorem smoothPolynomialPhaseAlgEquiv_monomial {r : ℕ}
    (q : Multiplicative (smoothPolynomialPhaseGroup r))
    (b : Fin r →₀ ℕ) (c : ℂ) :
    smoothPolynomialPhaseAlgEquiv q.toAdd (MvPolynomial.monomial b c) =
      MvPolynomial.monomial b
        ((-1 : ℂ) ^ smoothPhaseWeightExponent q.toAdd b * c) := by
  change q • MvPolynomial.monomial b c = _
  exact smoothPolynomialPhase_smul_monomial q b c

theorem smoothPolynomialPhase_coeff_smul {r : ℕ}
    (q : Multiplicative (smoothPolynomialPhaseGroup r))
    (p : MvPolynomial (Fin r) ℂ) (b : Fin r →₀ ℕ) :
    (q • p).coeff b =
      (-1 : ℂ) ^ smoothPhaseWeightExponent q.toAdd b *
        p.coeff b := by
  rw [p.as_sum]
  change (smoothPolynomialPhaseAlgEquiv q.toAdd
        (∑ v ∈ p.support, MvPolynomial.monomial v (p.coeff v))).coeff b = _
  rw [map_sum]
  simp_rw [smoothPolynomialPhaseAlgEquiv_monomial]
  classical
  rw [MvPolynomial.coeff_sum]
  by_cases hb : b ∈ p.support
  · simp [hb]
  · have hbzero : p.coeff b = 0 :=
      Finsupp.notMem_support_iff.mp hb
    simp [hb, hbzero]

/-- Once the finite character computation is supplied, a polynomial is
fixed exactly when all exponent vectors in its support have common parity. -/
theorem mem_smoothPolynomialInvariantSubalgebra_iff_support {r : ℕ}
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b)
    (p : MvPolynomial (Fin r) ℂ) :
    p ∈ smoothPolynomialInvariantSubalgebra r ↔
      ∀ b ∈ p.support, SmoothInvariantExponent (fun i => b i) := by
  rw [mem_smoothPolynomialInvariantSubalgebra_iff]
  constructor
  · intro hfixed b hb
    apply (smoothKummerResidue_exponentResidue_iff b).mp
    apply (hcharacter (smoothExponentResidue b)).mp
    intro q hq
    let qgroup : smoothPolynomialPhaseGroup r :=
      ⟨q, (mem_smoothPolynomialPhaseGroup_iff q).mpr hq⟩
    have hcoefficient :
        (-1 : ℂ) ^ smoothPhaseWeightExponent qgroup b *
            p.coeff b = p.coeff b := by
      calc
        _ = ((Multiplicative.ofAdd qgroup) • p).coeff b :=
          (smoothPolynomialPhase_coeff_smul
            (Multiplicative.ofAdd qgroup) p b).symm
        _ = p.coeff b := congrArg (fun p : MvPolynomial (Fin r) ℂ => p.coeff b)
          (hfixed (Multiplicative.ofAdd qgroup))
    have hbne : p.coeff b ≠ 0 :=
      Finsupp.mem_support_iff.mp hb
    have hpow : (-1 : ℂ) ^ smoothPhaseWeightExponent qgroup b = 1 := by
      apply mul_right_cancel₀ hbne
      simpa using hcoefficient
    have hmod := (complex_neg_one_pow_eq_one_iff_mod_two_eq_zero _).mp hpow
    rwa [smoothPhaseWeight_mod_two_eq_pairing] at hmod
  · intro hsupp q
    apply MvPolynomial.ext
    intro b
    rw [smoothPolynomialPhase_coeff_smul]
    by_cases hb : b ∈ p.support
    · have hexponent := hsupp b hb
      have hkummer : SmoothKummerResidue r (smoothExponentResidue b) :=
        (smoothKummerResidue_exponentResidue_iff b).mpr hexponent
      have hinvariant : SmoothInvariantResidueByAction
          (smoothExponentResidue b) :=
        (hcharacter (smoothExponentResidue b)).mpr hkummer
      have hpairing := hinvariant q.toAdd.val
        ((mem_smoothPolynomialPhaseGroup_iff q.toAdd.val).mp q.toAdd.prop)
      have hmod : smoothPhaseWeightExponent q.toAdd b % 2 = 0 := by
        rwa [smoothPhaseWeight_mod_two_eq_pairing]
      rw [(complex_neg_one_pow_eq_one_iff_mod_two_eq_zero _).mpr hmod, one_mul]
    · have hbzero : p.coeff b = 0 :=
        Finsupp.notMem_support_iff.mp hb
      simp [hbzero]

/-- Common-parity exponents in the finitely supported representation used
by multivariate polynomials. -/
def smoothInvariantFinsuppSubmonoid (r : ℕ) : AddSubmonoid (Fin r →₀ ℕ) where
  carrier := {b | SmoothInvariantExponent (fun i => b i)}
  zero_mem' := (smoothInvariantExponentSubmonoid r).zero_mem
  add_mem' hb hc := (smoothInvariantExponentSubmonoid r).add_mem hb hc

noncomputable def smoothInvariantExponentFinsuppEquiv (r : ℕ) :
    (↥(smoothInvariantExponentSubmonoid r)) ≃+
      (↥(smoothInvariantFinsuppSubmonoid r)) where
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

noncomputable def smoothInvariantFinsuppAlgebraInclusion (r : ℕ) :
    AddMonoidAlgebra ℂ (smoothInvariantFinsuppSubmonoid r) →ₐ[ℂ]
      MvPolynomial (Fin r) ℂ :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
    (smoothInvariantFinsuppSubmonoid r).subtype

theorem smoothInvariantFinsuppAlgebraInclusion_mem_fixed {r : ℕ}
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b)
    (f : AddMonoidAlgebra ℂ (smoothInvariantFinsuppSubmonoid r)) :
    smoothInvariantFinsuppAlgebraInclusion r f ∈
      smoothPolynomialInvariantSubalgebra r := by
  apply (mem_smoothPolynomialInvariantSubalgebra_iff_support hcharacter _).mpr
  intro b hb
  change b ∈ (Finsupp.mapDomain
    (fun a : smoothInvariantFinsuppSubmonoid r => a.val) f.coeff).support at hb
  rw [Finsupp.mapDomain_support_of_injective Subtype.val_injective] at hb
  rcases Finset.mem_image.mp hb with ⟨a, _, hab⟩
  subst b
  exact a.prop

noncomputable def smoothInvariantFinsuppToFixedAlgHom {r : ℕ}
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    AddMonoidAlgebra ℂ (smoothInvariantFinsuppSubmonoid r) →ₐ[ℂ]
      smoothPolynomialInvariantSubalgebra r :=
  (smoothInvariantFinsuppAlgebraInclusion r).codRestrict
    (smoothPolynomialInvariantSubalgebra r)
    (smoothInvariantFinsuppAlgebraInclusion_mem_fixed hcharacter)

theorem smoothInvariantFinsuppToFixedAlgHom_bijective {r : ℕ}
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    Function.Bijective (smoothInvariantFinsuppToFixedAlgHom hcharacter) := by
  constructor
  · intro f g hfg
    apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
    exact congrArg Subtype.val hfg
  · intro p
    let f : AddMonoidAlgebra ℂ (smoothInvariantFinsuppSubmonoid r) :=
      AddMonoidAlgebra.ofCoeff
        (Finsupp.comapDomain.addMonoidHom Subtype.val_injective p.val.coeff)
    refine ⟨f, Subtype.ext ?_⟩
    apply AddMonoidAlgebra.coeff_injective
    change Finsupp.mapDomain
      (fun a : smoothInvariantFinsuppSubmonoid r => a.val) f.coeff = p.val.coeff
    apply Finsupp.mapDomain_comapDomain _ Subtype.val_injective
    intro b hb
    have hsupp :=
      (mem_smoothPolynomialInvariantSubalgebra_iff_support
        hcharacter p.val).mp p.prop b hb
    exact ⟨⟨b, hsupp⟩, rfl⟩

noncomputable def smoothInvariantFinsuppAlgebraEquivFixed {r : ℕ}
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    AddMonoidAlgebra ℂ (smoothInvariantFinsuppSubmonoid r) ≃ₐ[ℂ]
      smoothPolynomialInvariantSubalgebra r :=
  AlgEquiv.ofBijective (smoothInvariantFinsuppToFixedAlgHom hcharacter)
    (smoothInvariantFinsuppToFixedAlgHom_bijective hcharacter)

noncomputable def smoothInvariantExponentAlgebraEquivFixed {r : ℕ}
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    AddMonoidAlgebra ℂ (↥(smoothInvariantExponentSubmonoid r)) ≃ₐ[ℂ]
      smoothPolynomialInvariantSubalgebra r :=
  (AddMonoidAlgebra.domCongr ℂ ℂ
    (smoothInvariantExponentFinsuppEquiv r)).trans
      (smoothInvariantFinsuppAlgebraEquivFixed hcharacter)

/-- Uniform fixed-ring theorem for every dimension in which the finite
character computation has been certified. -/
noncomputable def smoothQuadraticBinomialQuotientEquivFixed {r : ℕ}
    [Nonempty (Fin r)]
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    ((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid r)) ⧸
        smoothQuadraticBinomialIdeal ℂ r) ≃ₐ[ℂ]
      smoothPolynomialInvariantSubalgebra r :=
  (smoothQuadraticBinomialQuotientEquiv ℂ).trans
    (smoothInvariantExponentAlgebraEquivFixed hcharacter)

noncomputable def smoothQuadraticBinomialQuotientEquivFixedOne :=
  smoothQuadraticBinomialQuotientEquivFixed
    smooth_invariant_action_iff_common_parity_one

noncomputable def smoothQuadraticBinomialQuotientEquivFixedTwo :=
  smoothQuadraticBinomialQuotientEquivFixed
    smooth_invariant_action_iff_common_parity_two

noncomputable def smoothQuadraticBinomialQuotientEquivFixedThree :=
  smoothQuadraticBinomialQuotientEquivFixed
    smooth_invariant_action_iff_common_parity_three

noncomputable def smoothQuadraticBinomialQuotientEquivFixedFour :=
  smoothQuadraticBinomialQuotientEquivFixed
    smooth_invariant_action_iff_common_parity_four

end

end E11Paper1
