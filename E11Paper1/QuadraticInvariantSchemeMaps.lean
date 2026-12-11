module

public import E11Paper1.QuadraticAffineSchemeDescent

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable {X Y : Scheme} (e : X ≅ X) (f : X ⟶ Y)
  (hf : e.hom ≫ f = f)

/-- An invariant morphism induces a map into the literal fixed section ring. -/
def quadraticInvariantSchemeSectionHom :
    Γ(Y, ⊤) →+* quadraticFixedSubring (quadraticSchemeSectionAction e) :=
  f.appTop.hom.codRestrict _ (by
    intro a
    have h := congrArg (fun g : X ⟶ Y => g.appTop) hf
    simp only [Scheme.Hom.comp_appTop] at h
    exact congrArg (fun g : Γ(Y, ⊤) ⟶ Γ(X, ⊤) => g.hom a) h)

/-- The descended morphism to an affine target is explicitly constructed. -/
def quadraticInvariantSchemeDescendedMap [IsAffine Y] :
    Spec (CommRingCat.of (quadraticFixedSubring (quadraticSchemeSectionAction e))) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (quadraticInvariantSchemeSectionHom e f hf)) ≫ Y.isoSpec.inv

include hf in
theorem quadraticInvariantSchemeDescendedMap_factor [IsAffine X] [IsAffine Y] :
    quadraticAffineSchemeDescentMap e ≫ quadraticInvariantSchemeDescendedMap e f hf = f := by
  unfold quadraticAffineSchemeDescentMap quadraticInvariantSchemeDescendedMap
  rw [Category.assoc, ← Spec.map_comp_assoc]
  change X.isoSpec.hom ≫ Spec.map f.appTop ≫ Y.isoSpec.inv = f
  rw [Scheme.isoSpec_hom_naturality_assoc]
  simp

end
end E11Paper1
