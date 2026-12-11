module

public import E11Paper1.SmoothQuadraticFreePresentation

@[expose] public section

namespace E11Paper1

/-!
# Free-monoid presentation of the E11 quadratic chart

The first coordinate is the exponent monoid of
`A_E = ℂ[x₁,x₂,x₃,x₄]^{±I}`: nonnegative exponent vectors of even total
degree.  The second coordinate is the free exponent of `s`.  The relation
is `(1,1,1,1) = 2s`.
-/

def e11EvenExponentSubmonoid : AddSubmonoid (Fin 4 → ℕ) where
  carrier := fun a => e11ExponentSum a % 2 = 0
  zero_mem' := by
    change e11ExponentSum (0 : Fin 4 → ℕ) % 2 = 0
    norm_num [e11ExponentSum]
  add_mem' := by
    intro a b ha hb
    change e11ExponentSum (a + b) % 2 = 0
    change e11ExponentSum a % 2 = 0 at ha
    change e11ExponentSum b % 2 = 0 at hb
    have hsum : e11ExponentSum (a + b) =
        e11ExponentSum a + e11ExponentSum b := by
      simp only [e11ExponentSum, Pi.add_apply]
      omega
    rw [hsum, Nat.add_mod, ha, hb]

abbrev E11QuadraticFreeMonoid := e11EvenExponentSubmonoid × ℕ

theorem e11QuadraticMonomialNormalForm_ext
    {x y : E11QuadraticMonomialNormalForm}
    (hquotient : x.quotient = y.quotient)
    (hparity : x.parity = y.parity) : x = y := by
  cases x with
  | mk xquotient xsum xparity =>
    cases y with
    | mk yquotient ysum yparity =>
      simp only [E11QuadraticMonomialNormalForm.mk.injEq]
      exact ⟨hquotient, hparity⟩

def e11FreeNormalForm (u : E11QuadraticFreeMonoid) :
    E11QuadraticMonomialNormalForm where
  quotient := fun i => u.1.1 i + u.2 / 2
  quotientSumEven := by
    have hu := u.1.2
    have hsum : e11ExponentSum (fun i => u.1.1 i + u.2 / 2) =
        e11ExponentSum u.1.1 + 4 * (u.2 / 2) := by
      simp only [e11ExponentSum]
      omega
    rw [hsum, Nat.add_mod, Nat.mul_mod, hu]
    norm_num
  parity := ⟨u.2 % 2, Nat.mod_lt _ (by decide)⟩

theorem e11FreeNormalForm_zero :
    e11FreeNormalForm (0 : E11QuadraticFreeMonoid) = e11NormalFormZero := by
  apply e11QuadraticMonomialNormalForm_ext
  · funext i
    simp [e11FreeNormalForm, e11NormalFormZero]
  · apply Fin.ext
    simp [e11FreeNormalForm, e11NormalFormZero]

theorem e11FreeNormalForm_add (u v : E11QuadraticFreeMonoid) :
    e11FreeNormalForm (u + v) =
      e11NormalFormAdd (e11FreeNormalForm u) (e11FreeNormalForm v) := by
  apply e11QuadraticMonomialNormalForm_ext
  · funext i
    simp only [e11FreeNormalForm, e11NormalFormAdd,
      quadraticParityCarry, quadraticParitySum, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, AddSubmonoid.coe_add]
    omega
  · apply Fin.ext
    simp only [e11FreeNormalForm, e11NormalFormAdd,
      quadraticParitySum, Prod.snd_add]
    omega

def e11FreeNormalFormHom :
    E11QuadraticFreeMonoid →+ E11QuadraticMonomialNormalForm where
  toFun := e11FreeNormalForm
  map_zero' := e11FreeNormalForm_zero
  map_add' := e11FreeNormalForm_add

theorem e11FreeNormalForm_surjective :
    Function.Surjective e11FreeNormalForm := by
  intro form
  let a : e11EvenExponentSubmonoid :=
    ⟨form.quotient, form.quotientSumEven⟩
  refine ⟨(a, form.parity.val), ?_⟩
  apply e11QuadraticMonomialNormalForm_ext
  · funext i
    simp only [e11FreeNormalForm, a]
    have hp := form.parity.isLt
    omega
  · apply Fin.ext
    simp only [e11FreeNormalForm]
    have hp := form.parity.isLt
    omega

theorem e11FreeNormalForm_eq_iff (u v : E11QuadraticFreeMonoid) :
    e11FreeNormalForm u = e11FreeNormalForm v ↔
      (∀ i, u.1.1 i + u.2 / 2 = v.1.1 i + v.2 / 2) ∧
        u.2 % 2 = v.2 % 2 := by
  constructor
  · intro h
    constructor
    · intro i
      exact congrFun (congrArg E11QuadraticMonomialNormalForm.quotient h) i
    · exact congrArg Fin.val
        (congrArg E11QuadraticMonomialNormalForm.parity h)
  · rintro ⟨hquotient, hparity⟩
    apply e11QuadraticMonomialNormalForm_ext
    · funext i
      exact hquotient i
    · apply Fin.ext
      exact hparity

def e11EvenAllOne : e11EvenExponentSubmonoid :=
  ⟨fun _ => 1, by
    change e11ExponentSum (fun _ : Fin 4 => 1) % 2 = 0
    norm_num [e11ExponentSum]⟩

def e11FreeRelationLeft : E11QuadraticFreeMonoid :=
  (e11EvenAllOne, 0)

def e11FreeRelationRight : E11QuadraticFreeMonoid :=
  (0, 2)

theorem e11FreeNormalForm_defining_relation :
    e11FreeNormalForm e11FreeRelationLeft =
      e11FreeNormalForm e11FreeRelationRight := by
  apply e11QuadraticMonomialNormalForm_ext
  · funext i
    simp [e11FreeNormalForm, e11FreeRelationLeft,
      e11FreeRelationRight, e11EvenAllOne]
  · apply Fin.ext
    simp [e11FreeNormalForm, e11FreeRelationLeft,
      e11FreeRelationRight]

def E11FreeDefiningRelation :
    E11QuadraticFreeMonoid → E11QuadraticFreeMonoid → Prop :=
  fun u v => u = e11FreeRelationRight ∧ v = e11FreeRelationLeft

theorem e11Free_definingRelation_step
    (a : e11EvenExponentSubmonoid) (n : ℕ) :
    AddConGen.Rel E11FreeDefiningRelation
      (a, n + 2) (a + e11EvenAllOne, n) := by
  have hrelation : AddConGen.Rel E11FreeDefiningRelation
      e11FreeRelationRight e11FreeRelationLeft :=
    AddConGen.Rel.of _ _ ⟨rfl, rfl⟩
  have hcontext : AddConGen.Rel E11FreeDefiningRelation
      (a, n) (a, n) := AddConGen.Rel.refl _
  have hadd := AddConGen.Rel.add hcontext hrelation
  simpa [e11FreeRelationLeft, e11FreeRelationRight, add_comm,
    add_left_comm, add_assoc] using hadd

theorem e11Free_reduce_even_power
    (a : e11EvenExponentSubmonoid) (q p : ℕ) :
    AddConGen.Rel E11FreeDefiningRelation
      (a, 2 * q + p) (a + q • e11EvenAllOne, p) := by
  induction q generalizing a with
  | zero =>
      simpa using (AddConGen.Rel.refl (r := E11FreeDefiningRelation) (a, p))
  | succ q ih =>
      have hstep := e11Free_definingRelation_step a (2 * q + p)
      have htail : AddConGen.Rel E11FreeDefiningRelation
          (a + e11EvenAllOne, 2 * q + p)
          (a + (q + 1) • e11EvenAllOne, p) := by
        have hfun : a + e11EvenAllOne + q • e11EvenAllOne =
            a + (q + 1) • e11EvenAllOne := by
          rw [add_nsmul]
          simp [add_comm, add_assoc]
        rw [← hfun]
        exact ih (a + e11EvenAllOne)
      rw [show 2 * (q + 1) + p = 2 * q + p + 2 by omega]
      exact hstep.trans htail

def e11FreeCanonicalRepresentative
    (u : E11QuadraticFreeMonoid) : E11QuadraticFreeMonoid :=
  (u.1 + (u.2 / 2) • e11EvenAllOne, u.2 % 2)

theorem e11Free_reduce_even_power_of_eq
    (a : e11EvenExponentSubmonoid) (n q p : ℕ)
    (hn : n = 2 * q + p) :
    AddConGen.Rel E11FreeDefiningRelation
      (a, n) (a + q • e11EvenAllOne, p) := by
  subst n
  exact e11Free_reduce_even_power a q p

theorem e11Free_generatedRelation_to_canonical
    (u : E11QuadraticFreeMonoid) :
    AddConGen.Rel E11FreeDefiningRelation u
      (e11FreeCanonicalRepresentative u) := by
  rcases u with ⟨a, n⟩
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  change AddConGen.Rel E11FreeDefiningRelation (a, n)
    (a + (n / 2) • e11EvenAllOne, n % 2)
  exact e11Free_reduce_even_power_of_eq a n (n / 2) (n % 2) hn

/-- The congruence generated by the single E11 relation has exactly the
kernel pairs of the canonical normal-form map. -/
theorem e11Free_generatedRelation_iff_sameNormalForm
    (u v : E11QuadraticFreeMonoid) :
    AddConGen.Rel E11FreeDefiningRelation u v ↔
      e11FreeNormalForm u = e11FreeNormalForm v := by
  constructor
  · intro h
    induction h with
    | of x y hxy =>
        rcases hxy with ⟨rfl, rfl⟩
        exact e11FreeNormalForm_defining_relation.symm
    | refl x => rfl
    | symm h ih => exact ih.symm
    | trans hxy hyz ihxy ihyz => exact ihxy.trans ihyz
    | add h₁ h₂ ih₁ ih₂ =>
        rw [e11FreeNormalForm_add, e11FreeNormalForm_add, ih₁, ih₂]
  · intro hnormal
    have hdata := (e11FreeNormalForm_eq_iff u v).mp hnormal
    have hcanonical : e11FreeCanonicalRepresentative u =
        e11FreeCanonicalRepresentative v := by
      change (u.1 + (u.2 / 2) • e11EvenAllOne, u.2 % 2) =
        (v.1 + (v.2 / 2) • e11EvenAllOne, v.2 % 2)
      apply Prod.ext
      · apply Subtype.ext
        funext i
        simpa [e11EvenAllOne] using hdata.1 i
      · exact hdata.2
    have hu := e11Free_generatedRelation_to_canonical u
    have hv := e11Free_generatedRelation_to_canonical v
    rw [hcanonical] at hu
    exact hu.trans hv.symm

/-- The additive congruence generated by the E11 relation
`ℓ1ℓ2ℓ3ℓ4 = s²` is the kernel congruence of normal form. -/
theorem e11Free_addConGen_eq_ker :
    addConGen E11FreeDefiningRelation =
      AddCon.ker e11FreeNormalFormHom := by
  apply AddCon.ext
  intro u v
  change AddConGen.Rel E11FreeDefiningRelation u v ↔
    e11FreeNormalForm u = e11FreeNormalForm v
  exact e11Free_generatedRelation_iff_sameNormalForm u v

/-- First-isomorphism-theorem realization of the E11 quadratic monoid
presentation by its single defining relation. -/
noncomputable def e11PresentedMonoidEquivNormalForm :
    (addConGen E11FreeDefiningRelation).Quotient ≃+
      E11QuadraticMonomialNormalForm := by
  rw [e11Free_addConGen_eq_ker]
  exact AddCon.quotientKerEquivOfSurjective e11FreeNormalFormHom
    e11FreeNormalForm_surjective

/-- The presented E11 monoid is the invariant-exponent monoid already
identified by the explicit quadratic normal form. -/
noncomputable def e11PresentedMonoidEquivInvariantExponent :
    (addConGen E11FreeDefiningRelation).Quotient ≃+
      e11InvariantExponentSubmonoid :=
  e11PresentedMonoidEquivNormalForm.trans
    e11InvariantExponentNormalFormAddEquiv

/-- Algebra-level presentation of the E11 invariant monomial ring by the
quotient monoid generated by the even base exponents and `s`, subject to
the relation `ℓ1ℓ2ℓ3ℓ4 = s²`. -/
noncomputable def e11PresentedMonoidAlgebraEquivInvariantExponent
    (R : Type*) [CommSemiring R] :
    AddMonoidAlgebra R
        (addConGen E11FreeDefiningRelation).Quotient ≃ₐ[R]
      AddMonoidAlgebra R e11InvariantExponentSubmonoid :=
  AddMonoidAlgebra.domCongr R R
    e11PresentedMonoidEquivInvariantExponent

end E11Paper1
