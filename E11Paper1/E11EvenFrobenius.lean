module

public import E11Paper1.E11QuadraticFreePresentation
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.RingTheory.Finiteness.Finsupp

@[expose] public section

/-!
# The finite Frobenius structure behind the E11 even algebra

The even Veronese algebra is finite free over the polynomial algebra generated
by the coordinate squares.  This file begins the explicit construction by
splitting every even exponent uniquely into a coordinatewise quotient by two
and an even binary parity vector.
 -/

namespace E11Paper1

/-- Binary exponent vectors of even total parity.  There are eight such
vectors; these will index the square-subalgebra basis. -/
def E11EvenParity :=
  {p : Fin 4 → Fin 2 // e11ExponentSum (fun i => (p i).val) % 2 = 0}

noncomputable local instance : DecidableEq E11EvenParity := Classical.decEq _
noncomputable local instance : DecidableEq (Fin 4 → ℕ) := Classical.decEq _
local instance : Fintype E11EvenParity := by
  unfold E11EvenParity
  infer_instance

/-- Coordinatewise quotient after removing binary parity. -/
def e11EvenSquareQuotient (a : e11EvenExponentSubmonoid) : Fin 4 → ℕ :=
  fun i => a.1 i / 2

/-- Coordinatewise binary remainder of an even exponent. -/
def e11EvenParity (a : e11EvenExponentSubmonoid) : E11EvenParity := by
  refine ⟨fun i => ⟨a.1 i % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have h0 : a.1 0 = 2 * (a.1 0 / 2) + a.1 0 % 2 := by omega
  have h1 : a.1 1 = 2 * (a.1 1 / 2) + a.1 1 % 2 := by omega
  have h2 : a.1 2 = 2 * (a.1 2 / 2) + a.1 2 % 2 := by omega
  have h3 : a.1 3 = 2 * (a.1 3 / 2) + a.1 3 % 2 := by omega
  change (a.1 0 % 2 + a.1 1 % 2 + a.1 2 % 2 + a.1 3 % 2) % 2 = 0
  have ha := a.property
  change (a.1 0 + a.1 1 + a.1 2 + a.1 3) % 2 = 0 at ha
  omega

/-- Recombine a square exponent and an even binary parity vector. -/
def e11EvenRecombine (x : (Fin 4 → ℕ) × E11EvenParity) :
    e11EvenExponentSubmonoid := by
  refine ⟨fun i => 2 * x.1 i + (x.2.1 i).val, ?_⟩
  change
    ((2 * x.1 0 + (x.2.1 0).val) +
      (2 * x.1 1 + (x.2.1 1).val) +
      (2 * x.1 2 + (x.2.1 2).val) +
      (2 * x.1 3 + (x.2.1 3).val)) % 2 = 0
  have hp := x.2.property
  change
    ((x.2.1 0).val + (x.2.1 1).val +
      (x.2.1 2).val + (x.2.1 3).val) % 2 = 0 at hp
  omega

theorem e11EvenRecombine_split (a : e11EvenExponentSubmonoid) :
    e11EvenRecombine (e11EvenSquareQuotient a, e11EvenParity a) = a := by
  apply Subtype.ext
  funext i
  simp only [e11EvenRecombine, e11EvenSquareQuotient, e11EvenParity]
  omega

theorem e11Even_split_recombine
    (x : (Fin 4 → ℕ) × E11EvenParity) :
    (e11EvenSquareQuotient (e11EvenRecombine x),
      e11EvenParity (e11EvenRecombine x)) = x := by
  rcases x with ⟨q, p⟩
  apply Prod.ext
  · funext i
    simp only [e11EvenSquareQuotient, e11EvenRecombine]
    have hp : (p.1 i).val < 2 := (p.1 i).isLt
    omega
  · apply Subtype.ext
    funext i
    apply Fin.ext
    simp only [e11EvenParity, e11EvenRecombine]
    have hp : (p.1 i).val < 2 := (p.1 i).isLt
    omega

/-- Unique square/parity decomposition of every even exponent. -/
def e11EvenExponentSquareParityEquiv :
    e11EvenExponentSubmonoid ≃ (Fin 4 → ℕ) × E11EvenParity where
  toFun a := (e11EvenSquareQuotient a, e11EvenParity a)
  invFun := e11EvenRecombine
  left_inv := e11EvenRecombine_split
  right_inv := e11Even_split_recombine

/-- Doubling every coordinate embeds the exponent monoid of the square
polynomial subring into the even exponent monoid. -/
def e11EvenSquareEmbedding : (Fin 4 → ℕ) →+ e11EvenExponentSubmonoid where
  toFun q := by
    refine ⟨fun i => 2 * q i, ?_⟩
    change (2 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 3) % 2 = 0
    omega
  map_zero' := by
    apply Subtype.ext
    funext i
    simp
  map_add' q q' := by
    apply Subtype.ext
    funext i
    simp only [Pi.add_apply, AddSubmonoid.coe_add]
    omega

/-- Adding a doubled exponent changes only the square quotient and leaves the
binary parity component fixed. -/
theorem e11EvenExponentSquareParityEquiv_square_add
    (q : Fin 4 → ℕ) (a : e11EvenExponentSubmonoid) :
    e11EvenExponentSquareParityEquiv (e11EvenSquareEmbedding q + a) =
      (q + e11EvenSquareQuotient a, e11EvenParity a) := by
  apply Prod.ext
  · funext i
    change (2 * q i + a.1 i) / 2 = q i + a.1 i / 2
    omega
  · apply Subtype.ext
    funext i
    apply Fin.ext
    change (2 * q i + a.1 i) % 2 = a.1 i % 2
    omega

/-- As a vector space, the even monoid algebra is a finite direct sum of
copies of the coordinate-square monoid algebra, indexed by even parity. -/
noncomputable def e11EvenParityDecompositionLinearEquiv
    (R : Type*) [CommRing R] :
    AddMonoidAlgebra R e11EvenExponentSubmonoid ≃ₗ[R]
      E11EvenParity →₀ AddMonoidAlgebra R (Fin 4 → ℕ) :=
  (AddMonoidAlgebra.coeffLinearEquiv R).trans <|
    (Finsupp.domLCongr (e11EvenExponentSquareParityEquiv.trans
      (Equiv.prodComm (Fin 4 → ℕ) E11EvenParity))).trans <|
    (Finsupp.curryLinearEquiv R).trans <|
    Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv R).symm

/-- Inclusion of the coordinate-square monoid algebra into the even monoid
algebra. -/
noncomputable def e11EvenSquareAlgHom (R : Type*) [CommRing R] :
    AddMonoidAlgebra R (Fin 4 → ℕ) →ₐ[R]
      AddMonoidAlgebra R e11EvenExponentSubmonoid :=
  AddMonoidAlgebra.mapDomainAlgHom R R e11EvenSquareEmbedding

@[simp]
theorem e11EvenParityDecompositionLinearEquiv_single_apply
    (R : Type*) [CommRing R] (a : e11EvenExponentSubmonoid) (c : R)
    (p : E11EvenParity) (q : Fin 4 → ℕ) :
    (e11EvenParityDecompositionLinearEquiv R
        (AddMonoidAlgebra.single a c) p).coeff q =
      if (e11EvenParity a, e11EvenSquareQuotient a) = (p, q) then c else 0 := by
  classical
  change (Finsupp.curry
    ((Finsupp.domCongr
      (e11EvenExponentSquareParityEquiv.trans
        (Equiv.prodComm (Fin 4 → ℕ) E11EvenParity)))
      (Finsupp.single a c))) p q = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  rw [Finsupp.curry_single]
  change (Finsupp.single (e11EvenParity a)
    (Finsupp.single (e11EvenSquareQuotient a) c) p) q = _
  by_cases hp : e11EvenParity a = p <;>
    by_cases hq : e11EvenSquareQuotient a = q <;> simp [hp, hq]

@[simp]
theorem e11EvenParityDecompositionLinearEquiv_single_component
    (R : Type*) [CommRing R] (a : e11EvenExponentSubmonoid) (c : R)
    (p : E11EvenParity) :
    e11EvenParityDecompositionLinearEquiv R
        (AddMonoidAlgebra.single a c) p =
      if e11EvenParity a = p then
        AddMonoidAlgebra.single (e11EvenSquareQuotient a) c
      else 0 := by
  classical
  ext q
  by_cases hp : e11EvenParity a = p <;>
    by_cases hq : e11EvenSquareQuotient a = q <;>
      simp [e11EvenParityDecompositionLinearEquiv_single_apply, hp, hq]

/-- The even monoid algebra is an algebra over the coordinate-square monoid
algebra through the exponent-doubling inclusion. -/
noncomputable instance e11EvenSquareAlgebra
    (R : Type*) [CommRing R] :
    Algebra (AddMonoidAlgebra R (Fin 4 → ℕ))
      (AddMonoidAlgebra R e11EvenExponentSubmonoid) :=
  (e11EvenSquareAlgHom R).toRingHom.toAlgebra

@[simp]
theorem e11EvenSquareAlgebra_algebraMap_apply
    (R : Type*) [CommRing R]
    (x : AddMonoidAlgebra R (Fin 4 → ℕ)) :
    algebraMap (AddMonoidAlgebra R (Fin 4 → ℕ))
        (AddMonoidAlgebra R e11EvenExponentSubmonoid) x =
      e11EvenSquareAlgHom R x :=
  rfl

/-- Compatibility of the parity decomposition with scalar multiplication on
monomial generators. -/
theorem e11EvenParityDecompositionLinearEquiv_square_single_smul_single
    (R : Type*) [CommRing R] (q : Fin 4 → ℕ) (b : R)
    (a : e11EvenExponentSubmonoid) (c : R) :
    e11EvenParityDecompositionLinearEquiv R
        ((AddMonoidAlgebra.single q b) • (AddMonoidAlgebra.single a c)) =
      (AddMonoidAlgebra.single q b) •
        e11EvenParityDecompositionLinearEquiv R
          (AddMonoidAlgebra.single a c) := by
  classical
  have hsplit := e11EvenExponentSquareParityEquiv_square_add q a
  have hquot := congrArg Prod.fst hsplit
  have hpar := congrArg Prod.snd hsplit
  change e11EvenSquareQuotient (e11EvenSquareEmbedding q + a) =
    q + e11EvenSquareQuotient a at hquot
  change e11EvenParity (e11EvenSquareEmbedding q + a) =
    e11EvenParity a at hpar
  ext p q'
  by_cases hp : e11EvenParity a = p
  · subst p
    simp [Algebra.smul_def, e11EvenSquareAlgHom,
      hquot, hpar]
  · simp [Algebra.smul_def, e11EvenSquareAlgHom,
      hpar, hp]

/-- The parity decomposition respects arbitrary scalars from the
coordinate-square monoid algebra. -/
theorem e11EvenParityDecompositionLinearEquiv_map_smul
    (R : Type*) [CommRing R]
    (b : AddMonoidAlgebra R (Fin 4 → ℕ))
    (x : AddMonoidAlgebra R e11EvenExponentSubmonoid) :
    e11EvenParityDecompositionLinearEquiv R (b • x) =
      b • e11EvenParityDecompositionLinearEquiv R x := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp [add_smul, hb, hb']
  | single q c =>
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x x' hx hx' => simp [smul_add, hx, hx']
      | single a d =>
          exact
            e11EvenParityDecompositionLinearEquiv_square_single_smul_single
              R q c a d

/-- The even monoid algebra is a finite parity-indexed free module over the
coordinate-square monoid algebra. -/
noncomputable def e11EvenParityDecompositionLinearEquivOverSquares
    (R : Type*) [CommRing R] :
    AddMonoidAlgebra R e11EvenExponentSubmonoid ≃ₗ[
      AddMonoidAlgebra R (Fin 4 → ℕ)]
      E11EvenParity →₀ AddMonoidAlgebra R (Fin 4 → ℕ) := by
  refine { e11EvenParityDecompositionLinearEquiv R with map_smul' := ?_ }
  exact e11EvenParityDecompositionLinearEquiv_map_smul R

noncomputable instance e11EvenModuleFreeOverSquares
    (R : Type*) [CommRing R] :
    Module.Free (AddMonoidAlgebra R (Fin 4 → ℕ))
      (AddMonoidAlgebra R e11EvenExponentSubmonoid) :=
  Module.Free.of_equiv
    (e11EvenParityDecompositionLinearEquivOverSquares R).symm

noncomputable instance e11EvenModuleFiniteOverSquares
    (R : Type*) [CommRing R] :
    Module.Finite (AddMonoidAlgebra R (Fin 4 → ℕ))
      (AddMonoidAlgebra R e11EvenExponentSubmonoid) :=
  Module.Finite.equiv
    (e11EvenParityDecompositionLinearEquivOverSquares R).symm

/-- There are exactly eight even binary parity vectors in four variables. -/
theorem fintypeCard_e11EvenParity : Fintype.card E11EvenParity = 8 := by
  decide

/-- The parity vector of the squarefree monomial `x₀x₁x₂x₃`. -/
def e11EvenTopParity : E11EvenParity := by
  refine ⟨fun _ ↦ 1, ?_⟩
  decide

/-- The explicit parity basis of the even algebra over its square
subalgebra. -/
noncomputable def e11EvenParityBasisOverSquares
    (R : Type*) [CommRing R] :
    Module.Basis E11EvenParity (AddMonoidAlgebra R (Fin 4 → ℕ))
      (AddMonoidAlgebra R e11EvenExponentSubmonoid) :=
  Finsupp.basisSingleOne.map
    (e11EvenParityDecompositionLinearEquivOverSquares R).symm

/-- The Frobenius functional: extract the coefficient belonging to the top
squarefree parity vector. -/
noncomputable def e11EvenFrobeniusFunctional
    (R : Type*) [CommRing R] :
    AddMonoidAlgebra R e11EvenExponentSubmonoid →ₗ[
      AddMonoidAlgebra R (Fin 4 → ℕ)]
      AddMonoidAlgebra R (Fin 4 → ℕ) :=
  (Finsupp.lapply e11EvenTopParity).comp
    (e11EvenParityDecompositionLinearEquivOverSquares R).toLinearMap

@[simp]
theorem e11EvenFrobeniusFunctional_apply
    (R : Type*) [CommRing R]
    (x : AddMonoidAlgebra R e11EvenExponentSubmonoid) :
    e11EvenFrobeniusFunctional R x =
      e11EvenParityDecompositionLinearEquiv R x e11EvenTopParity :=
  rfl

@[simp]
theorem e11EvenFrobeniusFunctional_single
    (R : Type*) [CommRing R] (a : e11EvenExponentSubmonoid) (c : R) :
    e11EvenFrobeniusFunctional R (AddMonoidAlgebra.single a c) =
      if e11EvenParity a = e11EvenTopParity then
        AddMonoidAlgebra.single (e11EvenSquareQuotient a) c
      else 0 := by
  simp [e11EvenFrobeniusFunctional,
    e11EvenParityDecompositionLinearEquivOverSquares]

/-- Coordinatewise binary complement.  Because there are four coordinates,
the complement of an even parity vector again has even parity. -/
def e11EvenParityComplement (p : E11EvenParity) : E11EvenParity := by
  refine ⟨fun i ↦ ⟨1 - (p.1 i).val, by omega⟩, ?_⟩
  have hp := p.property
  change
    ((1 - (p.1 0).val) + (1 - (p.1 1).val) +
      (1 - (p.1 2).val) + (1 - (p.1 3).val)) % 2 = 0
  change
    ((p.1 0).val + (p.1 1).val + (p.1 2).val + (p.1 3).val) % 2 = 0 at hp
  have h0 := (p.1 0).isLt
  have h1 := (p.1 1).isLt
  have h2 := (p.1 2).isLt
  have h3 := (p.1 3).isLt
  omega

@[simp]
theorem e11EvenParityComplement_apply_val (p : E11EvenParity) (i : Fin 4) :
    ((e11EvenParityComplement p).1 i).val = 1 - (p.1 i).val :=
  rfl

@[simp]
theorem e11EvenParityComplement_involutive (p : E11EvenParity) :
    e11EvenParityComplement (e11EvenParityComplement p) = p := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change 1 - (1 - (p.1 i).val) = (p.1 i).val
  have hi := (p.1 i).isLt
  omega

/-- Complementation as the permutation controlling the Frobenius pairing. -/
def e11EvenParityComplementEquiv : E11EvenParity ≃ E11EvenParity where
  toFun := e11EvenParityComplement
  invFun := e11EvenParityComplement
  left_inv := e11EvenParityComplement_involutive
  right_inv := e11EvenParityComplement_involutive

/-- The squarefree even exponent represented by a parity vector. -/
def e11EvenParityExponent (p : E11EvenParity) :
    e11EvenExponentSubmonoid :=
  e11EvenRecombine (0, p)

@[simp]
theorem e11EvenSquareQuotient_parityExponent (p : E11EvenParity) :
    e11EvenSquareQuotient (e11EvenParityExponent p) = 0 := by
  have h := congrArg Prod.fst (e11Even_split_recombine (0, p))
  exact h

@[simp]
theorem e11EvenParity_parityExponent (p : E11EvenParity) :
    e11EvenParity (e11EvenParityExponent p) = p := by
  have h := congrArg Prod.snd (e11Even_split_recombine (0, p))
  exact h

@[simp]
theorem e11EvenParityDecompositionLinearEquiv_parityExponent_single
    (R : Type*) [CommRing R] (p : E11EvenParity) (c : R) :
    e11EvenParityDecompositionLinearEquiv R
        (AddMonoidAlgebra.single (e11EvenParityExponent p) c) =
      Finsupp.single p (AddMonoidAlgebra.single 0 c) := by
  classical
  ext p' q
  by_cases hp : p = p' <;> by_cases hq : (0 : Fin 4 → ℕ) = q <;>
    simp [hp, hq]

theorem e11EvenParityBasisOverSquares_apply
    (R : Type*) [CommRing R] (p : E11EvenParity) :
    e11EvenParityBasisOverSquares R p =
      AddMonoidAlgebra.single (e11EvenParityExponent p) 1 := by
  apply (e11EvenParityDecompositionLinearEquivOverSquares R).injective
  simp [e11EvenParityBasisOverSquares,
    e11EvenParityDecompositionLinearEquivOverSquares,
    AddMonoidAlgebra.one_def]

@[simp]
theorem e11EvenParityExponent_add_complement (p : E11EvenParity) :
    e11EvenParityExponent p +
        e11EvenParityExponent (e11EvenParityComplement p) =
      e11EvenParityExponent e11EvenTopParity := by
  apply Subtype.ext
  funext i
  simp only [e11EvenParityExponent, e11EvenRecombine,
    AddSubmonoid.coe_add, Pi.add_apply, Pi.zero_apply, mul_zero, zero_add]
  rw [e11EvenParityComplement_apply_val]
  change (p.1 i).val + (1 - (p.1 i).val) = 1
  have hi := (p.1 i).isLt
  omega

/-- Each parity basis vector pairs to one with its binary complement under
the top-coefficient functional. -/
@[simp]
theorem e11EvenFrobeniusFunctional_basis_mul_complement
    (R : Type*) [CommRing R] (p : E11EvenParity) :
    e11EvenFrobeniusFunctional R
        (e11EvenParityBasisOverSquares R p *
          e11EvenParityBasisOverSquares R (e11EvenParityComplement p)) = 1 := by
  rw [e11EvenParityBasisOverSquares_apply,
    e11EvenParityBasisOverSquares_apply,
    AddMonoidAlgebra.single_mul_single,
    e11EvenParityExponent_add_complement]
  simp [AddMonoidAlgebra.one_def]

/-- Two squarefree parity exponents have top parity exactly when the second
parity vector is the binary complement of the first. -/
theorem e11EvenParity_add_parityExponent_eq_top_iff
    (p q : E11EvenParity) :
    e11EvenParity
        (e11EvenParityExponent p + e11EvenParityExponent q) =
        e11EvenTopParity ↔
      q = e11EvenParityComplement p := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := congrArg (fun r : E11EvenParity ↦ ((r.1 i).val)) h
    simp only [e11EvenParity, e11EvenParityExponent, e11EvenRecombine,
      AddSubmonoid.coe_add, Pi.add_apply, Pi.zero_apply, mul_zero, zero_add,
      e11EvenTopParity] at hi
    rw [e11EvenParityComplement_apply_val]
    have hp := (p.1 i).isLt
    have hq := (q.1 i).isLt
    omega
  · rintro rfl
    rw [e11EvenParityExponent_add_complement]
    exact e11EvenParity_parityExponent e11EvenTopParity

/-- The matrix of the top-coefficient pairing in the parity basis is the
permutation matrix defined by binary complementation. -/
@[simp]
theorem e11EvenFrobeniusFunctional_basis_mul_basis
    (R : Type*) [CommRing R] (p q : E11EvenParity) :
    e11EvenFrobeniusFunctional R
        (e11EvenParityBasisOverSquares R p *
          e11EvenParityBasisOverSquares R q) =
      if q = e11EvenParityComplement p then 1 else 0 := by
  rw [e11EvenParityBasisOverSquares_apply,
    e11EvenParityBasisOverSquares_apply,
    AddMonoidAlgebra.single_mul_single]
  by_cases hq : q = e11EvenParityComplement p
  · subst q
    simp [AddMonoidAlgebra.one_def]
  · have htop :
        e11EvenParity
            (e11EvenParityExponent p + e11EvenParityExponent q) ≠
          e11EvenTopParity := by
      intro ht
      exact hq ((e11EvenParity_add_parityExponent_eq_top_iff p q).mp ht)
    simp [hq, htop]

/-- The canonical map associated with the Frobenius functional:
`x` is sent to the functional `y ↦ λ (x * y)`. -/
noncomputable def e11EvenFrobeniusToDual
    (R : Type*) [CommRing R] :
    AddMonoidAlgebra R e11EvenExponentSubmonoid →ₗ[
      AddMonoidAlgebra R (Fin 4 → ℕ)]
      Module.Dual (AddMonoidAlgebra R (Fin 4 → ℕ))
        (AddMonoidAlgebra R e11EvenExponentSubmonoid) where
  toFun x := (e11EvenFrobeniusFunctional R).comp
    (LinearMap.mulLeft (AddMonoidAlgebra R (Fin 4 → ℕ)) x)
  map_add' x x' := by
    ext y
    simp [add_mul]
  map_smul' b x := by
    apply LinearMap.ext
    intro y
    change e11EvenFrobeniusFunctional R ((b • x) * y) =
      b • e11EvenFrobeniusFunctional R (x * y)
    rw [smul_mul_assoc]
    exact (e11EvenFrobeniusFunctional R).map_smul b (x * y)

@[simp]
theorem e11EvenFrobeniusToDual_apply_apply
    (R : Type*) [CommRing R]
    (x y : AddMonoidAlgebra R e11EvenExponentSubmonoid) :
    e11EvenFrobeniusToDual R x y =
      e11EvenFrobeniusFunctional R (x * y) :=
  rfl

@[simp]
theorem e11EvenFrobeniusToDual_basis_apply_basis
    (R : Type*) [CommRing R] (p q : E11EvenParity) :
    e11EvenFrobeniusToDual R (e11EvenParityBasisOverSquares R p)
        (e11EvenParityBasisOverSquares R q) =
      if q = e11EvenParityComplement p then 1 else 0 := by
  change e11EvenFrobeniusFunctional R
      (e11EvenParityBasisOverSquares R p *
        e11EvenParityBasisOverSquares R q) = _
  exact e11EvenFrobeniusFunctional_basis_mul_basis R p q

/-- The linear automorphism of the even algebra that permutes the parity
basis by binary complementation. -/
noncomputable def e11EvenParityComplementLinearEquiv
    (R : Type*) [CommRing R] :
    AddMonoidAlgebra R e11EvenExponentSubmonoid ≃ₗ[
      AddMonoidAlgebra R (Fin 4 → ℕ)]
      AddMonoidAlgebra R e11EvenExponentSubmonoid :=
  (e11EvenParityBasisOverSquares R).repr |>.trans
    ((Finsupp.domLCongr e11EvenParityComplementEquiv).trans
      (e11EvenParityBasisOverSquares R).repr.symm)

@[simp]
theorem e11EvenParityComplementLinearEquiv_basis
    (R : Type*) [CommRing R] (p : E11EvenParity) :
    e11EvenParityComplementLinearEquiv R
        (e11EvenParityBasisOverSquares R p) =
      e11EvenParityBasisOverSquares R (e11EvenParityComplement p) := by
  classical
  simp [e11EvenParityComplementLinearEquiv,
    e11EvenParityComplementEquiv]

/-- Explicit self-duality: complement the parity basis and then pass to its
dual basis. -/
noncomputable def e11EvenFrobeniusLinearEquiv
    (R : Type*) [CommRing R] :
    AddMonoidAlgebra R e11EvenExponentSubmonoid ≃ₗ[
      AddMonoidAlgebra R (Fin 4 → ℕ)]
      Module.Dual (AddMonoidAlgebra R (Fin 4 → ℕ))
        (AddMonoidAlgebra R e11EvenExponentSubmonoid) :=
  (e11EvenParityComplementLinearEquiv R).trans
    (e11EvenParityBasisOverSquares R).toDualEquiv

@[simp]
theorem e11EvenFrobeniusLinearEquiv_basis_apply_basis
    (R : Type*) [CommRing R] (p q : E11EvenParity) :
    e11EvenFrobeniusLinearEquiv R (e11EvenParityBasisOverSquares R p)
        (e11EvenParityBasisOverSquares R q) =
      if q = e11EvenParityComplement p then 1 else 0 := by
  classical
  change (e11EvenParityBasisOverSquares R).toDual
      (e11EvenParityComplementLinearEquiv R
        (e11EvenParityBasisOverSquares R p))
      (e11EvenParityBasisOverSquares R q) = _
  rw [e11EvenParityComplementLinearEquiv_basis,
    Module.Basis.toDual_apply_right]
  by_cases hq : q = e11EvenParityComplement p <;> simp [hq]

/-- The canonical multiplication pairing is the explicit duality
equivalence, hence is bijective. -/
theorem e11EvenFrobeniusLinearEquiv_toLinearMap
    (R : Type*) [CommRing R] :
    (e11EvenFrobeniusLinearEquiv R).toLinearMap =
      e11EvenFrobeniusToDual R := by
  apply (e11EvenParityBasisOverSquares R).ext
  intro p
  apply (e11EvenParityBasisOverSquares R).ext
  intro q
  calc
    ((e11EvenFrobeniusLinearEquiv R).toLinearMap
        (e11EvenParityBasisOverSquares R p))
        (e11EvenParityBasisOverSquares R q) =
        if q = e11EvenParityComplement p then 1 else 0 :=
      e11EvenFrobeniusLinearEquiv_basis_apply_basis R p q
    _ = (e11EvenFrobeniusToDual R
        (e11EvenParityBasisOverSquares R p))
        (e11EvenParityBasisOverSquares R q) :=
      (e11EvenFrobeniusToDual_basis_apply_basis R p q).symm

/-- The canonical Frobenius map is bijective. -/
theorem e11EvenFrobeniusToDual_bijective
    (R : Type*) [CommRing R] :
    Function.Bijective (e11EvenFrobeniusToDual R) := by
  rw [← e11EvenFrobeniusLinearEquiv_toLinearMap]
  exact (e11EvenFrobeniusLinearEquiv R).bijective

/-- Balance over the full even algebra.  This is the module-linearity
identity for the natural right action on the square-subalgebra dual, stated
without installing a competing global scalar-action instance. -/
theorem e11EvenFrobeniusToDual_balanced
    (R : Type*) [CommRing R]
    (a x y : AddMonoidAlgebra R e11EvenExponentSubmonoid) :
  e11EvenFrobeniusToDual R (a * x) y =
      e11EvenFrobeniusToDual R x (a * y) := by
  simp only [e11EvenFrobeniusToDual_apply_apply]
  rw [← mul_assoc, mul_comm a x, mul_assoc]

end E11Paper1
