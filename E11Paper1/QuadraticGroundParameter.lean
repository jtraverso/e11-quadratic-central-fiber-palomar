module

public import E11Paper1.QuadraticUnitFamilyBaseChange

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {K B : Type} [CommRing K] [CommRing B]

/-- The literal equation parameter, with the original ground coefficients. -/
def quadraticGroundParameterHom (β : K →+* B) (q : B) :
    Polynomial K →+* QuadraticEquationAlgebra q :=
  Polynomial.eval₂RingHom ((AdjoinRoot.of (X ^ 2 - C q)).comp β)
    (AdjoinRoot.root (X ^ 2 - C q))

@[simp] theorem quadraticGroundParameterHom_C (β : K →+* B) (q : B) (a : K) :
    quadraticGroundParameterHom β q (C a) = AdjoinRoot.of _ (β a) := by
  simp [quadraticGroundParameterHom]

@[simp] theorem quadraticGroundParameterHom_X (β : K →+* B) (q : B) :
    quadraticGroundParameterHom β q X = AdjoinRoot.root _ := by
  simp [quadraticGroundParameterHom]

theorem quadraticGroundParameterHom_baseChange {S : Type} [CommRing S]
    (β : K →+* B) (ρ : B →+* S) (q : B) :
    (quadraticEquationBaseChangeHom ρ q).comp (quadraticGroundParameterHom β q) =
      quadraticGroundParameterHom (ρ.comp β) (ρ q) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp
  · simp

/-- On the normalized cover, the original parameter is the root-unit times
the normalized parameter. It is not the normalized parameter itself. -/
def quadraticUnitScaledGroundParameterHom (β : K →+* B) (u : Bˣ) (q : B) :
    Polynomial K →+* QuadraticEquationAlgebra (algebraMap B (QuadraticUnitCover u) q) :=
  Polynomial.eval₂RingHom
    ((AdjoinRoot.of _).comp ((algebraMap B (QuadraticUnitCover u)).comp β))
    (algebraMap (QuadraticUnitCover u) _ (quadraticUnitCoverRootUnit u : QuadraticUnitCover u) *
      AdjoinRoot.root _)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem quadraticUnitScaledGroundParameterHom_C
    (β : K →+* B) (u : Bˣ) (q : B) (a : K) :
    quadraticUnitScaledGroundParameterHom β u q (C a) =
      AdjoinRoot.of _ (algebraMap B (QuadraticUnitCover u) (β a)) := by
  simp [quadraticUnitScaledGroundParameterHom]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem quadraticUnitScaledGroundParameterHom_X
    (β : K →+* B) (u : Bˣ) (q : B) :
    quadraticUnitScaledGroundParameterHom β u q X =
      algebraMap (QuadraticUnitCover u) _ (quadraticUnitCoverRootUnit u : QuadraticUnitCover u) *
        AdjoinRoot.root _ := by
  simp [quadraticUnitScaledGroundParameterHom]

set_option backward.isDefEq.respectTransparency false in
theorem quadraticUnitBaseChangeEquiv_groundParameter
    (β : K →+* B) (u : Bˣ) (q : B) :
    (quadraticUnitBaseChangeEquiv u q).toRingHom.comp
      ((quadraticEquationBaseChangeHom (algebraMap B (QuadraticUnitCover u)) ((u : B) * q)).comp
        (quadraticGroundParameterHom β ((u : B) * q))) =
      quadraticUnitScaledGroundParameterHom β u q := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, quadraticGroundParameterHom_C,
      quadraticEquationBaseChangeHom_of, quadraticUnitScaledGroundParameterHom_C]
    exact (quadraticUnitBaseChangeEquiv u q).commutes _
  · rw [RingHom.comp_apply, RingHom.comp_apply, quadraticGroundParameterHom_X,
      quadraticUnitScaledGroundParameterHom_X]
    change quadraticUnitBaseChangeEquiv u q
      ((quadraticEquationBaseChangeHom (algebraMap B (QuadraticUnitCover u)) ((u : B) * q))
        (AdjoinRoot.root (X ^ 2 - C ((u : B) * q)))) = _
    exact quadraticUnitBaseChangeEquiv_parameter u q

@[reassoc (attr := simp)]
theorem quadraticUnitTrivializedFamilyMap_over_groundParameter
    (β : K →+* B) (u : Bˣ) (q : B) :
    quadraticUnitTrivializedFamilyMap u q ≫
        Spec.map (CommRingCat.ofHom (quadraticGroundParameterHom β ((u : B) * q))) =
      Spec.map (CommRingCat.ofHom (quadraticUnitScaledGroundParameterHom β u q)) := by
  change (Spec.map (CommRingCat.ofHom (quadraticUnitBaseChangeEquiv u q).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (quadraticEquationBaseChangeHom
      (algebraMap B (QuadraticUnitCover u)) ((u : B) * q)))) ≫ _ = _
  simp only [← Spec.map_comp]
  rw [Spec.map_inj]
  apply CommRingCat.hom_ext
  exact quadraticUnitBaseChangeEquiv_groundParameter β u q

end
end E11Paper1
