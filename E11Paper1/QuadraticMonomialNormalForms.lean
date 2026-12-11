module

public import E11Paper1.QuadraticKummerLatticeArithmetic

@[expose] public section

namespace E11Paper1

/-!
# Unique monomial normal forms for the quadratic charts

This file promotes the existence and uniqueness lemmas for invariant
exponents to explicit equivalences.  It is the monomial-level content of
the chart presentations in Sections 12--13 of the manuscript; no claim
about an isomorphism of coordinate rings is made here.
-/

/-- A smooth-chart monomial is encoded by its exponent after division by
two and by its common parity. -/
structure SmoothQuadraticMonomialNormalForm (r : ℕ) where
  quotient : Fin r → ℕ
  parity : Fin 2

def smoothNormalFormExponent {r : ℕ}
    (form : SmoothQuadraticMonomialNormalForm r) : Fin r → ℕ :=
  fun i => 2 * form.quotient i + form.parity

theorem smoothNormalFormExponent_invariant {r : ℕ}
    (form : SmoothQuadraticMonomialNormalForm r) :
    SmoothInvariantExponent (smoothNormalFormExponent form) := by
  intro i j
  simp [smoothNormalFormExponent]

def smoothInvariantExponentOfNormalForm {r : ℕ}
    (form : SmoothQuadraticMonomialNormalForm r) :
    {b : Fin r → ℕ // SmoothInvariantExponent b} :=
  ⟨smoothNormalFormExponent form, smoothNormalFormExponent_invariant form⟩

theorem smoothNormalFormExponent_injective {r : ℕ} (k : Fin r) :
    Function.Injective (@smoothNormalFormExponent r) := by
  intro x y hxy
  have hparity : x.parity = y.parity := by
    apply Fin.ext
    have hk := congrFun hxy k
    change 2 * x.quotient k + x.parity.val =
      2 * y.quotient k + y.parity.val at hk
    omega
  cases x with
  | mk xquotient xparity =>
    cases y with
    | mk yquotient yparity =>
      simp only [SmoothQuadraticMonomialNormalForm.mk.injEq] at hparity ⊢
      constructor
      · funext i
        have hi := congrFun hxy i
        change 2 * xquotient i + xparity.val =
          2 * yquotient i + yparity.val at hi
        omega
      · exact hparity

theorem smoothNormalFormExponent_surjective {r : ℕ} (k : Fin r) :
    Function.Surjective (@smoothInvariantExponentOfNormalForm r) := by
  rintro ⟨b, hb⟩
  rcases (smoothInvariantExponent_iff_even_or_odd_decomposition k b).mp hb with
    ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨⟨a, 0⟩, ?_⟩
    apply Subtype.ext
    funext i
    change 2 * a i = b i
    exact (ha i).symm
  · refine ⟨⟨a, 1⟩, ?_⟩
    apply Subtype.ext
    funext i
    change 2 * a i + 1 = b i
    exact (ha i).symm

/-- For every nonempty smooth chart, invariant monomial exponents are
equivalent to their unique quotient-and-parity normal forms. -/
noncomputable def smoothInvariantExponentNormalFormEquiv {r : ℕ} (k : Fin r) :
    SmoothQuadraticMonomialNormalForm r ≃
      {b : Fin r → ℕ // SmoothInvariantExponent b} :=
  Equiv.ofBijective
    smoothInvariantExponentOfNormalForm
    ⟨fun _ _ h => smoothNormalFormExponent_injective k (Subtype.ext_iff.mp h),
      smoothNormalFormExponent_surjective k⟩

theorem smoothInvariantExponentOfNormalForm_bijective {r : ℕ} (k : Fin r) :
    Function.Bijective (@smoothInvariantExponentOfNormalForm r) :=
  (smoothInvariantExponentNormalFormEquiv k).bijective

/-- In the E11 chart the divided exponent must additionally have even
coordinate sum. -/
structure E11QuadraticMonomialNormalForm where
  quotient : Fin 4 → ℕ
  quotientSumEven : e11ExponentSum quotient % 2 = 0
  parity : Fin 2

def e11NormalFormExponent
    (form : E11QuadraticMonomialNormalForm) : Fin 4 → ℕ :=
  fun i => 2 * form.quotient i + form.parity

theorem e11NormalFormExponent_invariant
    (form : E11QuadraticMonomialNormalForm) :
    E11InvariantExponent (e11NormalFormExponent form) := by
  rcases form with ⟨quotient, hsum, parity⟩
  fin_cases parity
  · exact e11InvariantExponent_of_even_decomposition _ quotient
      (by intro i; simp [e11NormalFormExponent]) hsum
  · exact e11InvariantExponent_of_odd_decomposition _ quotient
      (by intro i; simp [e11NormalFormExponent]) hsum

def e11InvariantExponentOfNormalForm
    (form : E11QuadraticMonomialNormalForm) :
    {b : Fin 4 → ℕ // E11InvariantExponent b} :=
  ⟨e11NormalFormExponent form, e11NormalFormExponent_invariant form⟩

theorem e11NormalFormExponent_injective :
    Function.Injective e11NormalFormExponent := by
  intro x y hxy
  have hparity : x.parity = y.parity := by
    apply Fin.ext
    have h0 := congrFun hxy 0
    change 2 * x.quotient 0 + x.parity.val =
      2 * y.quotient 0 + y.parity.val at h0
    omega
  cases x with
  | mk xquotient xsum xparity =>
    cases y with
    | mk yquotient ysum yparity =>
      simp only [E11QuadraticMonomialNormalForm.mk.injEq] at hparity ⊢
      constructor
      · funext i
        have hi := congrFun hxy i
        change 2 * xquotient i + xparity.val =
          2 * yquotient i + yparity.val at hi
        omega
      · exact hparity

theorem e11NormalFormExponent_surjective :
    Function.Surjective e11InvariantExponentOfNormalForm := by
  rintro ⟨b, hb⟩
  rcases (e11InvariantExponent_iff_even_or_odd_decomposition b).mp hb with
    ⟨a, ha, hsum⟩ | ⟨a, ha, hsum⟩
  · refine ⟨⟨a, hsum, 0⟩, ?_⟩
    apply Subtype.ext
    funext i
    change 2 * a i = b i
    exact (ha i).symm
  · refine ⟨⟨a, hsum, 1⟩, ?_⟩
    apply Subtype.ext
    funext i
    change 2 * a i + 1 = b i
    exact (ha i).symm

/-- E11 invariant monomial exponents are equivalent to their unique
even-sum quotient-and-parity normal forms. -/
noncomputable def e11InvariantExponentNormalFormEquiv :
    E11QuadraticMonomialNormalForm ≃
      {b : Fin 4 → ℕ // E11InvariantExponent b} :=
  Equiv.ofBijective
    e11InvariantExponentOfNormalForm
    ⟨fun _ _ h => e11NormalFormExponent_injective (Subtype.ext_iff.mp h),
      e11NormalFormExponent_surjective⟩

theorem e11InvariantExponentOfNormalForm_bijective :
    Function.Bijective e11InvariantExponentOfNormalForm :=
  e11InvariantExponentNormalFormEquiv.bijective

end E11Paper1
