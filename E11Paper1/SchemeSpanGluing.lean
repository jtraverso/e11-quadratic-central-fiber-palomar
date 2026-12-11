module

public import E11Paper1.SmoothTwoActiveGluing

@[expose] public section

/-!
# Gluing two schemes along a common open subscheme

Given a span `X ← U → Y` of open immersions we build genuine `Scheme.GlueData` with index type
`Bool` (`false ↦ X`, `true ↦ Y`), overlap `U` on both sides and identity transition.  For two
pieces the triple-overlap cocycle is vacuous (there are no three pairwise distinct booleans).

This is a generic tool used to build iterated scheme constructions; it carries no geometric
assumption beyond the two open immersions.
-/

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

theorem bool_no_three_distinct (i j k : Bool) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : False := by
  cases i <;> cases j <;> cases k <;> simp_all

variable {X Y U : Scheme.{0}} (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]

/-- The two pieces. -/
abbrev spanGluePiece (X Y : Scheme.{0}) : Bool → Scheme.{0} := fun b => cond b Y X

/-- The overlap inclusions. -/
def spanGlueInclusion : (b : Bool) → (U ⟶ spanGluePiece X Y b)
  | false => i
  | true => j

instance spanGlueInclusion_isOpenImmersion (b : Bool) :
    IsOpenImmersion (spanGlueInclusion i j b) := by
  cases b
  · change IsOpenImmersion i; infer_instance
  · change IsOpenImmersion j; infer_instance

/-- Off-diagonal glue data of a span of open immersions. -/
def spanCategoryGlueData' : CategoryTheory.GlueData' Scheme.{0} where
  J := Bool
  U := spanGluePiece X Y
  V _ _ _ := U
  f b _ _ := spanGlueInclusion i j b
  f_mono _ _ _ := inferInstance
  f_hasPullback _ _ _ _ _ := inferInstance
  t _ _ _ := 𝟙 U
  t' a b c hab hac hbc := (bool_no_three_distinct a b c hab hac hbc).elim
  t_fac a b c hab hac hbc := (bool_no_three_distinct a b c hab hac hbc).elim
  t_inv _ _ _ := Category.comp_id _
  cocycle a b c hab hac hbc := (bool_no_three_distinct a b c hab hac hbc).elim

/-- Genuine scheme glue data of a span of open immersions. -/
def spanGlueData : Scheme.GlueData where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (spanCategoryGlueData' i j)
  f_open a b := by
    classical
    change IsOpenImmersion ((spanCategoryGlueData' i j).f' a b)
    dsimp only [CategoryTheory.GlueData'.f']
    split_ifs with h
    · subst b
      infer_instance
    · haveI : IsOpenImmersion ((spanCategoryGlueData' i j).f a b h) :=
        spanGlueInclusion_isOpenImmersion i j a
      exact IsOpenImmersion.comp _ _

/-- The glued scheme. -/
abbrev spanGlued : Scheme.{0} := (spanGlueData i j).glued

/-- The open embedding of the first piece. -/
def spanι₁ : X ⟶ spanGlued i j := (spanGlueData i j).ι false

/-- The open embedding of the second piece. -/
def spanι₂ : Y ⟶ spanGlued i j := (spanGlueData i j).ι true

instance spanι₁_isOpenImmersion : IsOpenImmersion (spanι₁ i j) := by
  exact (spanGlueData i j).ι_isOpenImmersion false

instance spanι₂_isOpenImmersion : IsOpenImmersion (spanι₂ i j) := by
  exact (spanGlueData i j).ι_isOpenImmersion true

/-- The glue condition: the two embeddings agree on the overlap. -/
@[reassoc]
theorem span_glue_condition : i ≫ spanι₁ i j = j ≫ spanι₂ i j := by
  have h := (spanGlueData i j).glue_condition false true
  simp [spanGlueData, CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
    spanCategoryGlueData', spanGlueInclusion] at h
  exact (cancel_epi _).mp h.symm

/-- The overlap is the intersection: the square is a pullback. -/
theorem span_isPullback : IsPullback i j (spanι₁ i j) (spanι₂ i j) := by
  have h := IsPullback.of_isLimit ((spanGlueData i j).vPullbackConeIsLimit false true)
  simp [Scheme.GlueData.vPullbackCone, spanGlueData, CategoryTheory.GlueData.ofGlueData',
    CategoryTheory.GlueData'.f', spanCategoryGlueData', spanGlueInclusion] at h
  exact h.of_iso (eqToIso (by simp)) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
    (by simp)
    (by
      change (spanι₁ i j) ≫ 𝟙 _ = 𝟙 _ ≫ spanι₁ i j
      simp)
    (by
      change (spanι₂ i j) ≫ 𝟙 _ = 𝟙 _ ≫ spanι₂ i j
      simp)

/-- Every point of the glued scheme lies in one of the two pieces. -/
theorem span_jointly_surjective (x : spanGlued i j) :
    (∃ y, spanι₁ i j y = x) ∨ (∃ y, spanι₂ i j y = x) := by
  obtain ⟨b, y, hy⟩ := (spanGlueData i j).ι_jointly_surjective x
  cases b
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

section desc

variable {Z : Scheme.{0}} (g₁ : X ⟶ Z) (g₂ : Y ⟶ Z) (hg : i ≫ g₁ = j ≫ g₂)

/-- The family of morphisms on the pieces. -/
def spanGlueFamily : (b : Bool) → (spanGluePiece X Y b ⟶ Z)
  | false => g₁
  | true => g₂

include hg in
theorem spanGlue_compatible (a b : Bool) :
    (spanGlueData i j).f a b ≫ spanGlueFamily g₁ g₂ a =
      ((spanGlueData i j).t a b ≫ (spanGlueData i j).f b a) ≫ spanGlueFamily g₁ g₂ b := by
  apply glueData'_ofGlueData'_compatible (spanCategoryGlueData' i j)
  intro a b hab
  cases a <;> cases b
  · exact (hab rfl).elim
  · change i ≫ g₁ = 𝟙 _ ≫ j ≫ g₂
    rw [Category.id_comp, hg]
  · change j ≫ g₂ = 𝟙 _ ≫ i ≫ g₁
    rw [Category.id_comp, hg]
  · exact (hab rfl).elim

/-- Morphisms out of the glued scheme from compatible morphisms on the pieces. -/
def spanDesc : spanGlued i j ⟶ Z :=
  glueCompatibleMorphisms (spanGlueData i j) (spanGlueFamily g₁ g₂)
    (spanGlue_compatible i j g₁ g₂ hg)

@[reassoc (attr := simp)]
theorem spanι₁_desc : spanι₁ i j ≫ spanDesc i j g₁ g₂ hg = g₁ :=
  ι_glueCompatibleMorphisms (spanGlueData i j) _ _ false

@[reassoc (attr := simp)]
theorem spanι₂_desc : spanι₂ i j ≫ spanDesc i j g₁ g₂ hg = g₂ :=
  ι_glueCompatibleMorphisms (spanGlueData i j) _ _ true

end desc

/-- The open cover of the glued scheme by the two pieces. -/
abbrev spanOpenCover : (spanGlued i j).OpenCover := (spanGlueData i j).openCover

theorem span_hom_ext {Z : Scheme.{0}} (a b : spanGlued i j ⟶ Z)
    (h₁ : spanι₁ i j ≫ a = spanι₁ i j ≫ b) (h₂ : spanι₂ i j ≫ a = spanι₂ i j ≫ b) :
    a = b := by
  apply (spanOpenCover i j).hom_ext
  intro c
  cases c
  · exact h₁
  · exact h₂

/-- Zariski-local properties of morphisms out of the glued scheme are checked on the pieces. -/
theorem span_of_pieces (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    {Z : Scheme.{0}} (f : spanGlued i j ⟶ Z)
    (h₁ : P (spanι₁ i j ≫ f)) (h₂ : P (spanι₂ i j ≫ f)) : P f := by
  apply IsZariskiLocalAtSource.of_openCover (spanOpenCover i j)
  intro c
  cases c
  · exact h₁
  · exact h₂

end

end E11Paper1
