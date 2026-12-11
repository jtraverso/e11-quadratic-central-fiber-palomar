module

public import E11Paper1.QuadraticMonomialNormalForms
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

namespace E11Paper1

/-!
# Additive laws for the quadratic monomial normal forms

Multiplication of monomials is addition of exponent vectors.  The definitions
below record the carry law on the quotient-and-parity normal forms and prove
that it agrees exactly with addition of invariant exponents.
-/

def smoothInvariantExponentSubmonoid (r : ℕ) :
    AddSubmonoid (Fin r → ℕ) where
  carrier := SmoothInvariantExponent
  zero_mem' := by
    intro i j
    simp
  add_mem' := by
    intro a b ha hb i j
    have hai := ha i j
    have hbi := hb i j
    simp only [Pi.add_apply]
    omega

def e11InvariantExponentSubmonoid : AddSubmonoid (Fin 4 → ℕ) where
  carrier := E11InvariantExponent
  zero_mem' := by
    constructor
    · simp [e11ExponentSum]
    · intro i
      simp
  add_mem' := by
    intro a b ha hb
    constructor
    · have haSum := ha.1
      have hbSum := hb.1
      simp only [e11ExponentSum] at haSum hbSum
      simp only [e11ExponentSum, Pi.add_apply]
      omega
    · intro i
      have hai := ha.2 i
      have hbi := hb.2 i
      simp only [Pi.add_apply]
      omega

def quadraticParityCarry (p q : Fin 2) : ℕ :=
  (p.val + q.val) / 2

def quadraticParitySum (p q : Fin 2) : Fin 2 :=
  ⟨(p.val + q.val) % 2, Nat.mod_lt _ (by decide)⟩

def smoothNormalFormZero (r : ℕ) :
    SmoothQuadraticMonomialNormalForm r :=
  ⟨0, 0⟩

def smoothNormalFormAdd {r : ℕ}
    (x y : SmoothQuadraticMonomialNormalForm r) :
    SmoothQuadraticMonomialNormalForm r where
  quotient := fun i =>
    x.quotient i + y.quotient i + quadraticParityCarry x.parity y.parity
  parity := quadraticParitySum x.parity y.parity

theorem smoothNormalFormExponent_zero (r : ℕ) :
    smoothNormalFormExponent (smoothNormalFormZero r) = 0 := by
  funext i
  simp [smoothNormalFormExponent, smoothNormalFormZero]

theorem smoothNormalFormExponent_add {r : ℕ}
    (x y : SmoothQuadraticMonomialNormalForm r) :
    smoothNormalFormExponent (smoothNormalFormAdd x y) =
      smoothNormalFormExponent x + smoothNormalFormExponent y := by
  funext i
  simp only [smoothNormalFormExponent, smoothNormalFormAdd,
    quadraticParityCarry, quadraticParitySum, Pi.add_apply]
  have hx := x.parity.isLt
  have hy := y.parity.isLt
  omega

def e11NormalFormZero : E11QuadraticMonomialNormalForm :=
  ⟨0, by simp [e11ExponentSum], 0⟩

def e11NormalFormAdd
    (x y : E11QuadraticMonomialNormalForm) :
    E11QuadraticMonomialNormalForm where
  quotient := fun i =>
    x.quotient i + y.quotient i + quadraticParityCarry x.parity y.parity
  quotientSumEven := by
    simp only [e11ExponentSum]
    have hx := x.quotientSumEven
    have hy := y.quotientSumEven
    simp only [e11ExponentSum] at hx hy
    omega
  parity := quadraticParitySum x.parity y.parity

theorem e11NormalFormExponent_zero :
    e11NormalFormExponent e11NormalFormZero = 0 := by
  funext i
  simp [e11NormalFormExponent, e11NormalFormZero]

theorem e11NormalFormExponent_add
    (x y : E11QuadraticMonomialNormalForm) :
    e11NormalFormExponent (e11NormalFormAdd x y) =
      e11NormalFormExponent x + e11NormalFormExponent y := by
  funext i
  simp only [e11NormalFormExponent, e11NormalFormAdd,
    quadraticParityCarry, quadraticParitySum, Pi.add_apply]
  have hx := x.parity.isLt
  have hy := y.parity.isLt
  omega

instance (r : ℕ) : Zero (SmoothQuadraticMonomialNormalForm r) :=
  ⟨smoothNormalFormZero r⟩

instance {r : ℕ} : Add (SmoothQuadraticMonomialNormalForm r) :=
  ⟨smoothNormalFormAdd⟩

instance : Zero E11QuadraticMonomialNormalForm :=
  ⟨e11NormalFormZero⟩

instance : Add E11QuadraticMonomialNormalForm :=
  ⟨e11NormalFormAdd⟩

/-- The carry law makes the smooth normal forms an additive commutative
monoid whenever the chart is nonempty. -/
def smoothNormalFormAddCommMonoid {r : ℕ} (k : Fin r) :
    AddCommMonoid (SmoothQuadraticMonomialNormalForm r) where
  zero := smoothNormalFormZero r
  add := smoothNormalFormAdd
  nsmul := nsmulRec
  add_assoc := by
    intro x y z
    apply smoothNormalFormExponent_injective k
    change smoothNormalFormExponent (smoothNormalFormAdd
      (smoothNormalFormAdd x y) z) = smoothNormalFormExponent
        (smoothNormalFormAdd x (smoothNormalFormAdd y z))
    rw [smoothNormalFormExponent_add, smoothNormalFormExponent_add,
      smoothNormalFormExponent_add, smoothNormalFormExponent_add]
    exact add_assoc _ _ _
  zero_add := by
    intro x
    apply smoothNormalFormExponent_injective k
    change smoothNormalFormExponent (smoothNormalFormAdd
      (smoothNormalFormZero r) x) = smoothNormalFormExponent x
    rw [smoothNormalFormExponent_add, smoothNormalFormExponent_zero, zero_add]
  add_zero := by
    intro x
    apply smoothNormalFormExponent_injective k
    change smoothNormalFormExponent (smoothNormalFormAdd x
      (smoothNormalFormZero r)) = smoothNormalFormExponent x
    rw [smoothNormalFormExponent_add, smoothNormalFormExponent_zero, add_zero]
  add_comm := by
    intro x y
    apply smoothNormalFormExponent_injective k
    change smoothNormalFormExponent (smoothNormalFormAdd x y) =
      smoothNormalFormExponent (smoothNormalFormAdd y x)
    rw [smoothNormalFormExponent_add, smoothNormalFormExponent_add, add_comm]

noncomputable instance {r : ℕ} [Nonempty (Fin r)] :
    AddCommMonoid (SmoothQuadraticMonomialNormalForm r) :=
  smoothNormalFormAddCommMonoid (Classical.choice inferInstance)

def smoothInvariantExponentNormalFormHom {r : ℕ} [Nonempty (Fin r)] :
    SmoothQuadraticMonomialNormalForm r →+
      smoothInvariantExponentSubmonoid r where
  toFun := smoothInvariantExponentOfNormalForm
  map_zero' := by
    apply Subtype.ext
    exact smoothNormalFormExponent_zero r
  map_add' x y := by
    apply Subtype.ext
    exact smoothNormalFormExponent_add x y

/-- The smooth monomial normal-form bijection is an additive monoid
equivalence, hence it respects monomial multiplication rather than merely
the underlying set of exponents. -/
noncomputable def smoothInvariantExponentNormalFormAddEquiv
    {r : ℕ} [Nonempty (Fin r)] :
    SmoothQuadraticMonomialNormalForm r ≃+
      smoothInvariantExponentSubmonoid r :=
  AddEquiv.ofBijective smoothInvariantExponentNormalFormHom
    (smoothInvariantExponentOfNormalForm_bijective
      (Classical.choice inferInstance))

/-- The E11 carry law gives its normal forms the corresponding additive
commutative monoid structure. -/
instance : AddCommMonoid E11QuadraticMonomialNormalForm where
  zero := e11NormalFormZero
  add := e11NormalFormAdd
  nsmul := nsmulRec
  add_assoc := by
    intro x y z
    apply e11NormalFormExponent_injective
    change e11NormalFormExponent (e11NormalFormAdd
      (e11NormalFormAdd x y) z) = e11NormalFormExponent
        (e11NormalFormAdd x (e11NormalFormAdd y z))
    rw [e11NormalFormExponent_add, e11NormalFormExponent_add,
      e11NormalFormExponent_add, e11NormalFormExponent_add]
    exact add_assoc _ _ _
  zero_add := by
    intro x
    apply e11NormalFormExponent_injective
    change e11NormalFormExponent (e11NormalFormAdd e11NormalFormZero x) =
      e11NormalFormExponent x
    rw [e11NormalFormExponent_add, e11NormalFormExponent_zero, zero_add]
  add_zero := by
    intro x
    apply e11NormalFormExponent_injective
    change e11NormalFormExponent (e11NormalFormAdd x e11NormalFormZero) =
      e11NormalFormExponent x
    rw [e11NormalFormExponent_add, e11NormalFormExponent_zero, add_zero]
  add_comm := by
    intro x y
    apply e11NormalFormExponent_injective
    change e11NormalFormExponent (e11NormalFormAdd x y) =
      e11NormalFormExponent (e11NormalFormAdd y x)
    rw [e11NormalFormExponent_add, e11NormalFormExponent_add, add_comm]

def e11InvariantExponentNormalFormHom :
    E11QuadraticMonomialNormalForm →+ e11InvariantExponentSubmonoid where
  toFun := e11InvariantExponentOfNormalForm
  map_zero' := by
    apply Subtype.ext
    exact e11NormalFormExponent_zero
  map_add' x y := by
    apply Subtype.ext
    exact e11NormalFormExponent_add x y

/-- The E11 monomial normal-form bijection is an additive monoid
equivalence. -/
noncomputable def e11InvariantExponentNormalFormAddEquiv :
    E11QuadraticMonomialNormalForm ≃+ e11InvariantExponentSubmonoid :=
  AddEquiv.ofBijective e11InvariantExponentNormalFormHom
    e11InvariantExponentOfNormalForm_bijective

/-- The smooth normal-form presentation and the invariant-exponent monoid
have isomorphic monoid algebras over every commutative semiring. -/
noncomputable def smoothMonoidAlgebraNormalFormEquiv
    (R : Type*) [CommSemiring R] {r : ℕ} [Nonempty (Fin r)] :
    AddMonoidAlgebra R (SmoothQuadraticMonomialNormalForm r) ≃ₐ[R]
      AddMonoidAlgebra R (smoothInvariantExponentSubmonoid r) :=
  AddMonoidAlgebra.domCongr R R smoothInvariantExponentNormalFormAddEquiv

/-- The E11 normal-form presentation and the E11 invariant-exponent monoid
have isomorphic monoid algebras over every commutative semiring. -/
noncomputable def e11MonoidAlgebraNormalFormEquiv
    (R : Type*) [CommSemiring R] :
    AddMonoidAlgebra R E11QuadraticMonomialNormalForm ≃ₐ[R]
      AddMonoidAlgebra R e11InvariantExponentSubmonoid :=
  AddMonoidAlgebra.domCongr R R e11InvariantExponentNormalFormAddEquiv

end E11Paper1
