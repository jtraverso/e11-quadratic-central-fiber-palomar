module

public import E11Paper1.QuadraticAffineDescentBaseChange

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable {X Y Z : Scheme} (d : X ≅ X) (e : Y ≅ Y) (l : Z ≅ Z)

theorem quadraticEquivariantSchemeDescendedMap_id :
    quadraticEquivariantSchemeDescendedMap d d (𝟙 X) (by simp) = 𝟙 _ := by
  unfold quadraticEquivariantSchemeDescendedMap
  rw [← Spec.map_id, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply Subtype.ext
  change (𝟙 X : X ⟶ X).appTop.hom (a : Γ(X, ⊤)) = (a : Γ(X, ⊤))
  simp

theorem quadraticEquivariantSchemeDescendedMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : d.hom ≫ f = f ≫ e.hom) (hg : e.hom ≫ g = g ≫ l.hom)
    (hfg : d.hom ≫ (f ≫ g) = (f ≫ g) ≫ l.hom) :
    quadraticEquivariantSchemeDescendedMap d e f hf ≫
        quadraticEquivariantSchemeDescendedMap e l g hg =
      quadraticEquivariantSchemeDescendedMap d l (f ≫ g) hfg := by
  unfold quadraticEquivariantSchemeDescendedMap
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply Subtype.ext
  change f.appTop.hom (g.appTop.hom (a : Γ(Z, ⊤))) =
    (f ≫ g).appTop.hom (a : Γ(Z, ⊤))
  simp only [Scheme.Hom.comp_appTop]
  rfl

theorem quadraticEquivariantSchemeIso_inv (f : X ≅ Y)
    (hf : d.hom ≫ f.hom = f.hom ≫ e.hom) :
    e.hom ≫ f.inv = f.inv ≫ d.hom := by
  apply (cancel_mono f.hom).mp
  simp only [Category.assoc, f.inv_hom_id, Category.comp_id]
  rw [hf, Iso.inv_hom_id_assoc]

/-- Restricting an actual equivariant isomorphism gives an actual isomorphism
of the fixed-section spectra. No isomorphism property is assumed downstairs. -/
def quadraticEquivariantSchemeDescendedIso (f : X ≅ Y)
    (hf : d.hom ≫ f.hom = f.hom ≫ e.hom) :
    Spec (CommRingCat.of (quadraticFixedSubring (quadraticSchemeSectionAction d))) ≅
      Spec (CommRingCat.of (quadraticFixedSubring (quadraticSchemeSectionAction e))) where
  hom := quadraticEquivariantSchemeDescendedMap d e f.hom hf
  inv := quadraticEquivariantSchemeDescendedMap e d f.inv
    (quadraticEquivariantSchemeIso_inv d e f hf)
  hom_inv_id := by
    rw [quadraticEquivariantSchemeDescendedMap_comp d e d f.hom f.inv hf
      (quadraticEquivariantSchemeIso_inv d e f hf) (by simp)]
    simpa using quadraticEquivariantSchemeDescendedMap_id d
  inv_hom_id := by
    rw [quadraticEquivariantSchemeDescendedMap_comp e d e f.inv f.hom
      (quadraticEquivariantSchemeIso_inv d e f hf) hf (by simp)]
    simpa using quadraticEquivariantSchemeDescendedMap_id e

end
end E11Paper1
