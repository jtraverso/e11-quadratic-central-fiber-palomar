module

public import E11Paper1.ToricSchemeGluing
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

@[expose] public section

/-!
# Generic gluing tools for the original cross-sector comparison

* A morphism out of a glued scheme which is an open immersion on every chart and injective on
  points is an open immersion.
* A pullback square stays a pullback square after composing the cospan with a monomorphism.
-/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- A morphism from a glued scheme which is an open immersion on every chart of the canonical
cover and injective on underlying points is an open immersion. -/
theorem isOpenImmersion_of_glued_injective (D : Scheme.GlueData.{u}) {X : Scheme.{u}}
    (F : D.glued ⟶ X) (hF : ∀ i, IsOpenImmersion (D.ι i ≫ F))
    (hinj : Function.Injective F) : IsOpenImmersion F := by
  have hopen : IsOpenMap F := by
    intro U hU
    have hU' : (F : D.glued → X) '' U =
        ⋃ i, ((D.ι i ≫ F : D.U i ⟶ X) : D.U i → X) '' ((D.ι i : D.U i → D.glued) ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, z, rfl⟩ := D.ι_jointly_surjective x
        exact Set.mem_iUnion.mpr ⟨i, z, hx, by rw [Scheme.Hom.comp_apply]⟩
      · intro hy
        obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
        exact ⟨D.ι i z, hz, by rw [Scheme.Hom.comp_apply]⟩
    rw [hU']
    exact isOpen_iUnion fun i =>
      (hF i).base_open.isOpenMap _ (hU.preimage (D.ι i).continuous)
  have hemb : Topology.IsOpenEmbedding F :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap F.continuous hinj hopen
  haveI : ∀ x, IsIso (F.stalkMap x) := by
    intro x
    obtain ⟨i, z, rfl⟩ := D.ι_jointly_surjective x
    have h := Scheme.Hom.stalkMap_comp (D.ι i) F z
    haveI : IsIso ((D.ι i ≫ F).stalkMap z) := by
      haveI := hF i
      infer_instance
    haveI hc : IsIso (F.stalkMap ((D.ι i) z) ≫ (D.ι i).stalkMap z) := h ▸ this
    exact IsIso.of_isIso_comp_right _ ((D.ι i).stalkMap z)
  exact IsOpenImmersion.of_isIso_stalkMap F hemb

/-- A pullback square remains one after composing both legs of the cospan with a mono. -/
theorem isPullback_comp_mono {C : Type*} [Category C] {P X Y Z W : C}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g)
    (i : Z ⟶ W) [Mono i] : IsPullback a b (f ≫ i) (g ≫ i) :=
  IsPullback.of_isLimit (PullbackCone.isLimitOfCompMono f g i _ h.isLimit)

end
end E11Paper1
