module

public import E11Paper1.RetainedReesCrossImages

@[expose] public section

/-! Glue open comparisons along the certified full intersection. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 100000
namespace RetainedReesSpan

variable {U A B X : Scheme.{0}} (i : U ⟶ A) (j : U ⟶ B)
  [IsOpenImmersion i] [IsOpenImmersion j]
  (a : A ⟶ X) (b : B ⟶ X) [IsOpenImmersion a] [IsOpenImmersion b]
  (h : i ≫ a = j ≫ b) (hp : IsPullback i j a b)

include h hp in
omit [IsOpenImmersion a] in
theorem cross_point (x : A) (y : B) (he : a x = b y) : spanι₁ i j x = spanι₂ i j y := by
  have hx : x ∈ Set.range i := by
    rw [schemePullback_range_snd hp.flip]
    exact ⟨y, he.symm⟩
  obtain ⟨u, rfl⟩ := hx
  have hy : j u = y := b.isOpenEmbedding.injective
    ((congrArg (fun f => f u) h).symm.trans he)
  have hs := congrArg (fun f => f u) (span_glue_condition i j)
  change spanι₁ i j (i u) = spanι₂ i j (j u) at hs
  exact hs.trans (congrArg (spanι₂ i j) hy)

include hp in
theorem injective : Function.Injective (spanDesc i j a b h) := by
  intro x y he
  rcases span_jointly_surjective i j x with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rcases span_jointly_surjective i j y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · change (spanι₁ i j ≫ spanDesc i j a b h) x = (spanι₁ i j ≫ spanDesc i j a b h) y at he
      rw [spanι₁_desc] at he
      exact congrArg (spanι₁ i j) (a.isOpenEmbedding.injective he)
    · change (spanι₁ i j ≫ spanDesc i j a b h) x = (spanι₂ i j ≫ spanDesc i j a b h) y at he
      rw [spanι₁_desc, spanι₂_desc] at he
      exact cross_point i j a b h hp x y he
  · rcases span_jointly_surjective i j y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · change (spanι₂ i j ≫ spanDesc i j a b h) x = (spanι₁ i j ≫ spanDesc i j a b h) y at he
      rw [spanι₁_desc, spanι₂_desc] at he
      exact (cross_point i j a b h hp y x he.symm).symm
    · change (spanι₂ i j ≫ spanDesc i j a b h) x = (spanι₂ i j ≫ spanDesc i j a b h) y at he
      rw [spanι₂_desc] at he
      exact congrArg (spanι₂ i j) (b.isOpenEmbedding.injective he)

include hp in
theorem isOpenImmersion : IsOpenImmersion (spanDesc i j a b h) := by
  apply isOpenImmersion_of_glued_injective (spanGlueData i j)
  · intro c
    cases c
    · change IsOpenImmersion (spanι₁ i j ≫ spanDesc i j a b h)
      rw [spanι₁_desc]
      infer_instance
    · change IsOpenImmersion (spanι₂ i j ≫ spanDesc i j a b h)
      rw [spanι₂_desc]
      infer_instance
  · exact injective i j a b h hp

end RetainedReesSpan
end
end E11Paper1
