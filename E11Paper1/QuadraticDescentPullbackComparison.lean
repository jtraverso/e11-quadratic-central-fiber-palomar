module

public import E11Paper1.QuadraticAffineSchemeDescentEpi

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- Pulling back a cartesian cospan morphism gives a cartesian map on its
intersections. This is a categorical pasting argument, not an assumed
preservation-of-intersections property for fixed rings. -/
theorem pullbackMap_isPullback_fst
    {X Y Z X' Y' Z' : Scheme}
    (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g')
    (hy : IsPullback g b c g') :
    IsPullback (pullback.map f g f' g' a b c hf hg)
      (pullback.fst f g) (pullback.fst f' g') a := by
  have whole : IsPullback
      (pullback.map f g f' g' a b c hf hg ≫ pullback.snd f' g')
      (pullback.fst f g) g' (a ≫ f') := by
    have hsnd : pullback.map f g f' g' a b c hf hg ≫ pullback.snd f' g' =
        pullback.snd f g ≫ b := by simp [pullback.map]
    rw [hsnd, ← hf]
    exact ((IsPullback.of_hasPullback f g).paste_vert hy).flip
  exact whole.of_right (by simp [pullback.map])
    (IsPullback.of_hasPullback f' g').flip

/-- Two cartesian comparison squares identify their descended objects
when the comparison upstairs is fpqc. The identity upstairs, not a presumed
isomorphism downstairs, supplies the isomorphism descent theorem. -/
theorem isIso_of_fpqc_cartesian_comparison
    {A V V' D D' : Scheme}
    (f : A ⟶ V) (q : A ⟶ D) (p : A ⟶ D') (v : V ⟶ V')
    (r : D ⟶ V') (s : D' ⟶ V') (γ : D ⟶ D')
    (hγ : γ ≫ s = r) (hq : q ≫ γ = p)
    (h₁ : IsPullback f q v r) (h₂ : IsPullback f p v s)
    (hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) p) :
    IsIso γ := by
  have whole : IsPullback ((𝟙 A) ≫ f) q v (γ ≫ s) := by
    simpa only [Category.id_comp, hγ] using h₁
  have left : IsPullback (𝟙 A) q p γ :=
    whole.of_right (by simpa only [Category.id_comp] using hq.symm) h₂
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) left hp (inferInstanceAs (IsIso (𝟙 A)))

end
end E11Paper1
