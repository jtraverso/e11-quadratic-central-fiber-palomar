module

public import E11Paper1.QuadraticAffineSchemeDescent
public import E11Paper1.QuadraticFixedRingFunctor

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable {X Y : Scheme} (d : X ≅ X) (e : Y ≅ Y) (f : X ⟶ Y)
  (hf : d.hom ≫ f = f ≫ e.hom)

include hf in
theorem quadraticEquivariantSchemeSections (a : Γ(Y, ⊤)) :
    quadraticSchemeSectionAction d (f.appTop.hom a) =
      f.appTop.hom (quadraticSchemeSectionAction e a) := by
  have h := congrArg (fun g : X ⟶ Y => g.appTop) hf
  simp only [Scheme.Hom.comp_appTop] at h
  exact congrArg (fun g : Γ(Y, ⊤) ⟶ Γ(X, ⊤) => g.hom a) h

def quadraticEquivariantSchemeFixedHom :
    quadraticFixedSubring (quadraticSchemeSectionAction e) →+*
      quadraticFixedSubring (quadraticSchemeSectionAction d) :=
  quadraticFixedSubringMap (quadraticSchemeSectionAction e) (quadraticSchemeSectionAction d)
    f.appTop.hom (quadraticEquivariantSchemeSections d e f hf)

def quadraticEquivariantSchemeDescendedMap :
    Spec (CommRingCat.of (quadraticFixedSubring (quadraticSchemeSectionAction d))) ⟶
      Spec (CommRingCat.of (quadraticFixedSubring (quadraticSchemeSectionAction e))) :=
  Spec.map (CommRingCat.ofHom (quadraticEquivariantSchemeFixedHom d e f hf))

include hf in
/-- Descent of the actual equivariant morphism, with its section maps retained. -/
theorem quadraticEquivariantSchemeDescendedMap_factor [IsAffine X] [IsAffine Y] :
    quadraticAffineSchemeDescentMap d ≫ quadraticEquivariantSchemeDescendedMap d e f hf =
      f ≫ quadraticAffineSchemeDescentMap e := by
  unfold quadraticAffineSchemeDescentMap quadraticEquivariantSchemeDescendedMap
  rw [Category.assoc, ← Spec.map_comp]
  change X.isoSpec.hom ≫ Spec.map
      (CommRingCat.ofHom (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype ≫
        f.appTop) = _
  rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc]

end
end E11Paper1
