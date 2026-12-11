module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

namespace E11Paper1
noncomputable section

/-! A localization criterion for actual nested additive semigroups.
The clearing condition is proved separately for each geometric face;
it is not a substitute for proving that condition. -/

structure AddSemigroupLocalizationData {G : Type*} [AddCommGroup G]
    (P Q : AddSubmonoid G) where
  inclusion : P ≤ Q
  denominator : P
  negative_mem : -denominator.val ∈ Q
  clearing : ∀ q : Q, ∃ n : ℕ, q.val + n • denominator.val ∈ P

variable {G : Type*} [AddCommGroup G] {P Q : AddSubmonoid G}

def addSemigroupInclusion (d : AddSemigroupLocalizationData P Q) : P →+ Q where
  toFun m := ⟨m.val, d.inclusion m.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def addSemigroupFaceMap (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) :
    AddMonoidAlgebra R P →+* AddMonoidAlgebra R Q :=
  AddMonoidAlgebra.mapDomainRingHom R (addSemigroupInclusion d)

theorem addSemigroupFaceMap_injective (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) :
    Function.Injective (addSemigroupFaceMap R d) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro m n h
  apply Subtype.ext
  exact congrArg (fun z : Q => z.val) h

def addSemigroupDenominator (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) : AddMonoidAlgebra R P :=
  AddMonoidAlgebra.single d.denominator 1

def addSemigroupFaceDenominatorUnit (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) : (AddMonoidAlgebra R Q)ˣ where
  val := AddMonoidAlgebra.single (addSemigroupInclusion d d.denominator) 1
  inv := AddMonoidAlgebra.single ⟨-d.denominator.val, d.negative_mem⟩ 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single]
    have h : addSemigroupInclusion d d.denominator +
        (⟨-d.denominator.val, d.negative_mem⟩ : Q) = 0 := by
      apply Subtype.ext
      exact add_neg_cancel _
    rw [h, one_mul, AddMonoidAlgebra.one_def]
  inv_val := by
    rw [mul_comm]
    rw [AddMonoidAlgebra.single_mul_single]
    have h : addSemigroupInclusion d d.denominator +
        (⟨-d.denominator.val, d.negative_mem⟩ : Q) = 0 := by
      apply Subtype.ext
      exact add_neg_cancel _
    rw [h, one_mul, AddMonoidAlgebra.one_def]

theorem addSemigroupFaceMap_denominator (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) :
    addSemigroupFaceMap R d (addSemigroupDenominator R d) =
      (addSemigroupFaceDenominatorUnit R d : AddMonoidAlgebra R Q) := by
  change AddMonoidAlgebra.mapDomain (addSemigroupInclusion d)
    (AddMonoidAlgebra.single d.denominator (1 : R)) = _
  exact AddMonoidAlgebra.mapDomain_single

def addSemigroupClearingPower (d : AddSemigroupLocalizationData P Q) (q : Q) : ℕ :=
  (d.clearing q).choose

def addSemigroupClearedExponent (d : AddSemigroupLocalizationData P Q) (q : Q) : P :=
  ⟨q.val + addSemigroupClearingPower d q • d.denominator.val, (d.clearing q).choose_spec⟩

theorem addSemigroupInclusion_cleared (d : AddSemigroupLocalizationData P Q) (q : Q) :
    addSemigroupInclusion d (addSemigroupClearedExponent d q) =
      q + addSemigroupClearingPower d q • addSemigroupInclusion d d.denominator := by
  apply Subtype.ext
  rfl

theorem addSemigroupFace_monomial_cleared (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) (q : Q) (r : R) :
    AddMonoidAlgebra.single q r *
      addSemigroupFaceMap R d (addSemigroupDenominator R d) ^
        addSemigroupClearingPower d q =
      addSemigroupFaceMap R d
        (AddMonoidAlgebra.single (addSemigroupClearedExponent d q) r) := by
  rw [addSemigroupFaceMap_denominator]
  change AddMonoidAlgebra.single q r *
    AddMonoidAlgebra.single (addSemigroupInclusion d d.denominator) 1 ^ _ =
      AddMonoidAlgebra.mapDomain (addSemigroupInclusion d)
        (AddMonoidAlgebra.single (addSemigroupClearedExponent d q) r)
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.mapDomain_single, addSemigroupInclusion_cleared]
  simp

def addSemigroupLocalizationToFace (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) :
    Localization.Away (addSemigroupDenominator R d) →+* AddMonoidAlgebra R Q :=
  IsLocalization.Away.lift (addSemigroupDenominator R d) (g := addSemigroupFaceMap R d)
    (by rw [addSemigroupFaceMap_denominator]; exact (addSemigroupFaceDenominatorUnit R d).isUnit)

theorem addSemigroupLocalizationToFace_injective (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) :
    Function.Injective (addSemigroupLocalizationToFace R d) := by
  unfold addSemigroupLocalizationToFace IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro x y
  constructor
  · intro h
    have h' := congrArg (addSemigroupLocalizationToFace R d) h
    simpa [addSemigroupLocalizationToFace] using h'
  · intro h
    have hxy := addSemigroupFaceMap_injective R d h
    subst y
    rfl

theorem addSemigroupLocalizationToFace_surjective (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) :
    Function.Surjective (addSemigroupLocalizationToFace R d) := by
  unfold addSemigroupLocalizationToFace IsLocalization.Away.lift
  rw [IsLocalization.lift_surjective_iff]
  intro v
  induction v using AddMonoidAlgebra.induction_on with
  | of q =>
      let n := addSemigroupClearingPower d q
      refine ⟨⟨AddMonoidAlgebra.single (addSemigroupClearedExponent d q) 1,
        ⟨addSemigroupDenominator R d ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
      rw [AddMonoidAlgebra.of_apply]
      change AddMonoidAlgebra.single q 1 *
        addSemigroupFaceMap R d (addSemigroupDenominator R d ^ n) = _
      rw [map_pow]
      exact addSemigroupFace_monomial_cleared R d q 1
  | add x y hx hy =>
      rcases hx with ⟨⟨a, ⟨s, hs⟩⟩, ha⟩
      rcases hy with ⟨⟨b, ⟨t, ht⟩⟩, hb⟩
      refine ⟨⟨a * t + b * s, ⟨s * t, mul_mem hs ht⟩⟩, ?_⟩
      simp only [map_mul, map_add]
      calc
        (x + y) * (addSemigroupFaceMap R d s * addSemigroupFaceMap R d t) =
            (x * addSemigroupFaceMap R d s) * addSemigroupFaceMap R d t +
              (y * addSemigroupFaceMap R d t) * addSemigroupFaceMap R d s := by ring
        _ = addSemigroupFaceMap R d a * addSemigroupFaceMap R d t +
              addSemigroupFaceMap R d b * addSemigroupFaceMap R d s := by rw [ha, hb]
  | smul r x hx =>
      rcases hx with ⟨⟨a, ⟨s, hs⟩⟩, ha⟩
      refine ⟨⟨r • a, ⟨s, hs⟩⟩, ?_⟩
      have hmap : addSemigroupFaceMap R d (r • a) = r • addSemigroupFaceMap R d a := by
        let f := AddMonoidAlgebra.mapDomainLinearMap R R (addSemigroupInclusion d)
        change f (r • a) = r • f a
        exact f.map_smul r a
      rw [hmap]
      calc
        (r • x) * addSemigroupFaceMap R d s = r • (x * addSemigroupFaceMap R d s) :=
          smul_mul_assoc r x _
        _ = r • addSemigroupFaceMap R d a := by rw [ha]

def addSemigroupFaceLocalizationEquiv (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) :
    Localization.Away (addSemigroupDenominator R d) ≃+* AddMonoidAlgebra R Q :=
  RingEquiv.ofBijective (addSemigroupLocalizationToFace R d)
    ⟨addSemigroupLocalizationToFace_injective R d,
      addSemigroupLocalizationToFace_surjective R d⟩

theorem addSemigroupFaceLocalizationEquiv_comp (R : Type*) [CommRing R]
    (d : AddSemigroupLocalizationData P Q) :
    (addSemigroupFaceLocalizationEquiv R d).toRingHom.comp
      (algebraMap (AddMonoidAlgebra R P) (Localization.Away (addSemigroupDenominator R d))) =
      addSemigroupFaceMap R d := by
  exact IsLocalization.Away.lift_comp (x := addSemigroupDenominator R d)
    (S := Localization.Away (addSemigroupDenominator R d))
    (g := addSemigroupFaceMap R d)
    (by rw [addSemigroupFaceMap_denominator]; exact (addSemigroupFaceDenominatorUnit R d).isUnit)

end
end E11Paper1
