module

public import E11Paper1.QuadraticSemilinearInvolution
public import E11Paper1.E11RootChoiceSubdivision

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

set_option maxHeartbeats 800000

variable {B : Type} [CommRing B] (u : Bˣ) (q : B)

def quadraticUnitDeckIso : Spec (CommRingCat.of (QuadraticUnitCover u)) ≅
    Spec (CommRingCat.of (QuadraticUnitCover u)) :=
  Scheme.Spec.mapIso (quadraticUnitDeckEquiv u).toRingEquiv.toCommRingCatIso.op

def quadraticUnitNormalizedDeckIso :
    Spec (CommRingCat.of (QuadraticEquationAlgebra (algebraMap B (QuadraticUnitCover u) q))) ≅
      Spec (CommRingCat.of (QuadraticEquationAlgebra (algebraMap B (QuadraticUnitCover u) q))) :=
  Scheme.Spec.mapIso (quadraticUnitNormalizedDeckEquiv u q).toCommRingCatIso.op

theorem quadraticUnitNormalizedDeckIso_sq :
    (quadraticUnitNormalizedDeckIso u q).hom ≫ (quadraticUnitNormalizedDeckIso u q).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (quadraticUnitNormalizedDeckEquiv u q).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (quadraticUnitNormalizedDeckEquiv u q).toRingHom) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact quadraticUnitNormalizedDeckEquiv_involutive u q

theorem quadraticUnitDeckIso_over_base :
    (quadraticUnitDeckIso u).hom ≫ quadraticUnitCoverMap u = quadraticUnitCoverMap u := by
  change Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv u).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B (QuadraticUnitCover u))) =
      Spec.map (CommRingCat.ofHom (algebraMap B (QuadraticUnitCover u)))
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (quadraticUnitDeckEquiv u).commutes

theorem quadraticUnitNormalizedDeckIso_over_cover :
    (quadraticUnitNormalizedDeckIso u q).hom ≫
        Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (algebraMap B (QuadraticUnitCover u) q)))) =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (algebraMap B (QuadraticUnitCover u) q)))) ≫
        (quadraticUnitDeckIso u).hom := by
  change Spec.map (CommRingCat.ofHom (quadraticUnitNormalizedDeckEquiv u q).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫
        Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv u).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact quadraticUnitNormalizedDeckEquiv_of u q

theorem quadraticUnitTrivializedFamilyMap_eq_hom :
    quadraticUnitTrivializedFamilyMap u q =
      Spec.map (CommRingCat.ofHom (quadraticUnitTrivializedFamilyHom u q)) := by
  change Spec.map (CommRingCat.ofHom (quadraticUnitBaseChangeEquiv u q).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (quadraticEquationBaseChangeHom
      (algebraMap B (QuadraticUnitCover u)) ((u : B) * q))) = _
  rw [← Spec.map_comp]
  rfl

theorem quadraticUnitNormalizedDeckIso_over_twisted :
    (quadraticUnitNormalizedDeckIso u q).hom ≫ quadraticUnitTrivializedFamilyMap u q =
      quadraticUnitTrivializedFamilyMap u q := by
  rw [quadraticUnitTrivializedFamilyMap_eq_hom]
  change Spec.map (CommRingCat.ofHom (quadraticUnitNormalizedDeckEquiv u q).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (quadraticUnitTrivializedFamilyHom u q)) = _
  rw [← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (quadraticUnitNormalizedDeckEquiv_over_twisted u q)

variable (K : Type) [CommRing K] (φ : E11EvenBaseAlgebra K →+* B)

/-- The covered normalized involution lies over the sign action on the
universal equation, even for an arbitrary specialized coefficient homomorphism. -/
theorem e11UnitUntwistedCoverMap_deck :
    (quadraticUnitNormalizedDeckIso u (φ (e11BaseQuarticMonomial K))).hom ≫
        e11UnitUntwistedCoverMap K φ u =
      e11UnitUntwistedCoverMap K φ u ≫
        (e11EquationCharacterSchemeIso K (-1) (by simp)).hom := by
  change Spec.map (CommRingCat.ofHom
      (quadraticUnitNormalizedDeckEquiv u (φ (e11BaseQuarticMonomial K))).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (quadraticEquationBaseChangeHom
      ((algebraMap B (QuadraticUnitCover u)).comp φ) (e11BaseQuarticMonomial K))) =
    Spec.map (CommRingCat.ofHom (quadraticEquationBaseChangeHom
      ((algebraMap B (QuadraticUnitCover u)).comp φ) (e11BaseQuarticMonomial K))) ≫
      Spec.map (CommRingCat.ofHom (e11EquationCharacterAlgEquiv K (-1) (by simp)).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change quadraticUnitNormalizedDeckEquiv u (φ (e11BaseQuarticMonomial K))
      (quadraticEquationBaseChangeHom ((algebraMap B (QuadraticUnitCover u)).comp φ)
        (e11BaseQuarticMonomial K) (AdjoinRoot.of (X ^ 2 - C (e11BaseQuarticMonomial K)) a)) =
        quadraticEquationBaseChangeHom ((algebraMap B (QuadraticUnitCover u)).comp φ)
          (e11BaseQuarticMonomial K) (e11EquationCharacterAlgEquiv K (-1) (by simp)
            (AdjoinRoot.of (X ^ 2 - C (e11BaseQuarticMonomial K)) a))
    rw [quadraticEquationBaseChangeHom_of]
    change quadraticUnitNormalizedDeckEquiv u _
      (AdjoinRoot.of _ (algebraMap B (QuadraticUnitCover u) (φ a))) = _
    rw [quadraticUnitNormalizedDeckEquiv_of]
    rw [show e11EquationCharacterAlgEquiv K (-1) (by simp)
      (AdjoinRoot.of (X ^ 2 - C (e11BaseQuarticMonomial K)) a) =
        AdjoinRoot.of (X ^ 2 - C (e11BaseQuarticMonomial K)) a from
          (e11EquationCharacterAlgEquiv K (-1) (by simp)).commutes a]
    rw [quadraticEquationBaseChangeHom_of, AlgEquiv.commutes]
    rfl
  · change quadraticUnitNormalizedDeckEquiv u (φ (e11BaseQuarticMonomial K))
      (quadraticEquationBaseChangeHom ((algebraMap B (QuadraticUnitCover u)).comp φ)
        (e11BaseQuarticMonomial K) (AdjoinRoot.root _)) =
        quadraticEquationBaseChangeHom ((algebraMap B (QuadraticUnitCover u)).comp φ)
          (e11BaseQuarticMonomial K) (e11EquationCharacterAlgEquiv K (-1) (by simp)
            (AdjoinRoot.root _))
    rw [quadraticEquationBaseChangeHom_root]
    dsimp only [RingHom.comp_apply]
    rw [quadraticUnitNormalizedDeckEquiv_root, e11EquationCharacterAlgEquiv_root]
    simp
    let f := quadraticEquationBaseChangeHom ((algebraMap B (QuadraticUnitCover u)).comp φ)
      (e11BaseQuarticMonomial K)
    exact (congrArg Neg.neg (quadraticEquationBaseChangeHom_root
      ((algebraMap B (QuadraticUnitCover u)).comp φ)
      (e11BaseQuarticMonomial K)).symm).trans (map_neg f _).symm

/-- Simultaneous deck action on the actual specialized pullback model. The
unit u belongs to B; it is not assumed to come from the ground ring K. -/
def e11UnitTwistedExceptionalDeck :
    e11UnitTwistedExceptionalModel K φ u ⟶ e11UnitTwistedExceptionalModel K φ u :=
  pullback.map _ _ _ _ (e11ExceptionalCharacterIso K (-1)).hom
    (quadraticUnitNormalizedDeckIso u (φ (e11BaseQuarticMonomial K))).hom
    (e11EquationCharacterSchemeIso K (-1) (by simp)).hom
    (e11ExceptionalEquationSubdivisionMap_character K (-1) (by simp)).symm
    (e11UnitUntwistedCoverMap_deck u K φ).symm

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalDeck_fst :
    e11UnitTwistedExceptionalDeck u K φ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (e11ExceptionalCharacterIso K (-1)).hom :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalDeck_snd :
    e11UnitTwistedExceptionalDeck u K φ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (quadraticUnitNormalizedDeckIso u (φ (e11BaseQuarticMonomial K))).hom :=
  pullback.lift_snd _ _ _

theorem e11UnitTwistedExceptionalDeck_sq :
    e11UnitTwistedExceptionalDeck u K φ ≫ e11UnitTwistedExceptionalDeck u K φ = 𝟙 _ := by
  apply pullback.hom_ext
  · erw [Category.assoc, e11UnitTwistedExceptionalDeck_fst u K φ,
      ← Category.assoc, e11UnitTwistedExceptionalDeck_fst u K φ, Category.assoc,
      e11ExceptionalCharacterIso_involution K (-1) (by simp), Category.comp_id]
  · erw [Category.assoc, e11UnitTwistedExceptionalDeck_snd u K φ,
      ← Category.assoc, e11UnitTwistedExceptionalDeck_snd u K φ, Category.assoc,
      quadraticUnitNormalizedDeckIso_sq, Category.comp_id]

def e11UnitTwistedExceptionalDeckIso :
    e11UnitTwistedExceptionalModel K φ u ≅ e11UnitTwistedExceptionalModel K φ u where
  hom := e11UnitTwistedExceptionalDeck u K φ
  inv := e11UnitTwistedExceptionalDeck u K φ
  hom_inv_id := e11UnitTwistedExceptionalDeck_sq u K φ
  inv_hom_id := e11UnitTwistedExceptionalDeck_sq u K φ

/-- Unlike the action on normalized sigma alone, this action preserves the
map to the original twisted family, including its literal parameter. -/
theorem e11UnitTwistedExceptionalDeck_over_twisted :
    e11UnitTwistedExceptionalDeck u K φ ≫ e11UnitTwistedExceptionalMap K φ u =
      e11UnitTwistedExceptionalMap K φ u := by
  unfold e11UnitTwistedExceptionalMap
  erw [← Category.assoc, e11UnitTwistedExceptionalDeck_snd u K φ, Category.assoc]
  exact congrArg (fun f => pullback.snd (e11ExceptionalEquationSubdivisionMap K)
    (e11UnitUntwistedCoverMap K φ u) ≫ f)
      (quadraticUnitNormalizedDeckIso_over_twisted u (φ (e11BaseQuarticMonomial K)))

/-- The actual coefficient-cover projection of the specialized model. -/
def e11UnitTwistedExceptionalCoverProjection :
    e11UnitTwistedExceptionalModel K φ u ⟶ Spec (CommRingCat.of (QuadraticUnitCover u)) :=
  pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of
    (X ^ 2 - C (algebraMap B (QuadraticUnitCover u) (φ (e11BaseQuarticMonomial K))))))

/-- The lifted involution covers the nontrivial sheet exchange, rather than
being only an automorphism of the source over an unrelated base. -/
theorem e11UnitTwistedExceptionalDeck_over_cover :
    e11UnitTwistedExceptionalDeck u K φ ≫ e11UnitTwistedExceptionalCoverProjection u K φ =
      e11UnitTwistedExceptionalCoverProjection u K φ ≫ (quadraticUnitDeckIso u).hom := by
  unfold e11UnitTwistedExceptionalCoverProjection
  erw [← Category.assoc, e11UnitTwistedExceptionalDeck_snd u K φ, Category.assoc,
    quadraticUnitNormalizedDeckIso_over_cover, Category.assoc]

end
end E11Paper1
