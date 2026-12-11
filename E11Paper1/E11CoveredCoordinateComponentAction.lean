module

public import E11Paper1.E11CoordinateComponentCharacter
public import E11Paper1.E11CoveredCentralFiberChartBoundary

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

/-- Pull an actual affine coordinate into global sections, retaining the
canonical Spec counit rather than choosing coordinates on the source. -/
def affineSchemePullbackSectionHom {A : Type} [CommRing A] {X : Scheme}
    (p : X ⟶ Spec (CommRingCat.of A)) : A →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop).hom

theorem affineSchemePullbackSectionHom_equivariant {A : Type} [CommRing A]
    {X : Scheme} (p : X ⟶ Spec (CommRingCat.of A)) (e : X ≅ X) (τ : A ≃+* A)
    (hp : e.hom ≫ p = p ≫ Spec.map (CommRingCat.ofHom τ.toRingHom)) (a : A) :
    quadraticSchemeSectionAction e (affineSchemePullbackSectionHom p a) =
      affineSchemePullbackSectionHom p (τ a) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop ≫ e.hom.appTop =
      CommRingCat.ofHom τ.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop := by
    rw [← Scheme.Hom.comp_appTop, hp, Scheme.Hom.comp_appTop]
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact congrArg (fun f : CommRingCat.of A ⟶ Γ(X, ⊤) => f.hom a) h

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

def e11UnitCoveredExceptionalChartCoordinate (i : Fin 16) (k : Fin 4) :
    Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) :=
  affineSchemePullbackSectionHom (e11UnitCoveredExceptionalChartToricMap K u φ i)
    (e11AffineChartCoordinate K (e11ExceptionalChartIndex i) k)

def e11UnitCoveredExceptionalCoordinateCharacterUnit (i : Fin 16) (k : Fin 4) :
    Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤)ˣ :=
  Units.map (affineSchemePullbackSectionHom (e11UnitCoveredExceptionalChartToricMap K u φ i))
    (e11AffineChartCoordinateCharacterUnit K (e11ExceptionalChartIndex i) (-1) k)

theorem e11UnitTwistedExceptionalChartDeck_coordinate (i : Fin 16) (k : Fin 4) :
    quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)
        (e11UnitCoveredExceptionalChartCoordinate K u φ i k) =
      (e11UnitCoveredExceptionalCoordinateCharacterUnit K u φ i k : _) *
        e11UnitCoveredExceptionalChartCoordinate K u φ i k := by
  have hp : (e11UnitTwistedExceptionalChartDeckIso u K φ i).hom ≫
        e11UnitCoveredExceptionalChartToricMap K u φ i =
      e11UnitCoveredExceptionalChartToricMap K u φ i ≫
        Spec.map (CommRingCat.ofHom
          (e11ChartCharacterTwist K (e11ExceptionalChartIndex i) (-1)).toRingHom) :=
    e11UnitTwistedExceptionalChartDeck_fst u K φ i
  unfold e11UnitCoveredExceptionalChartCoordinate
  rw [affineSchemePullbackSectionHom_equivariant _ _ _ hp, e11ChartCharacterTwist_coordinate,
    map_mul]
  rfl

def e11UnitCoveredExceptionalCoordinateComponentIdeal (i : Fin 16) (k : Fin 4) :
    Ideal Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) :=
  Ideal.span {e11UnitCoveredExceptionalChartCoordinate K u φ i k}

theorem e11UnitTwistedExceptionalChartDeck_componentIdeal (i : Fin 16) (k : Fin 4) :
    Ideal.map (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)).toRingHom
      (e11UnitCoveredExceptionalCoordinateComponentIdeal K u φ i k) =
        e11UnitCoveredExceptionalCoordinateComponentIdeal K u φ i k := by
  unfold e11UnitCoveredExceptionalCoordinateComponentIdeal
  rw [Ideal.map_span]
  refine (congrArg Ideal.span Set.image_singleton).trans ?_
  change Ideal.span (Set.singleton
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)
      (e11UnitCoveredExceptionalChartCoordinate K u φ i k))) = _
  erw [e11UnitTwistedExceptionalChartDeck_coordinate K u φ i k]
  exact Ideal.span_singleton_mul_left_unit
    (e11UnitCoveredExceptionalCoordinateCharacterUnit K u φ i k).isUnit _

def e11UnitCoveredExceptionalCoordinateStratumIdeal (i : Fin 16) (T : Finset (Fin 4)) :
    Ideal Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) :=
  ⨆ k ∈ T, e11UnitCoveredExceptionalCoordinateComponentIdeal K u φ i k

theorem e11UnitTwistedExceptionalChartDeck_stratumIdeal (i : Fin 16) (T : Finset (Fin 4)) :
    Ideal.map (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)).toRingHom
      (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T) =
        e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T := by
  simp only [e11UnitCoveredExceptionalCoordinateStratumIdeal, Ideal.map_iSup,
    e11UnitTwistedExceptionalChartDeck_componentIdeal]

end
end E11Paper1
