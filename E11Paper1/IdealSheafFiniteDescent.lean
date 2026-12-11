module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

@[expose] public section

namespace E11Paper1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/-!
# Effective ideal-sheaf descent on a finite affine atlas

Compatible chart ideals are realized by the finite intersection of their
scheme-theoretic pushforwards. Open restriction preserves this intersection,
and open base change identifies each pairwise restriction with its overlap.
-/

/-- Restriction to an open subscheme preserves finite intersections. -/
theorem idealSheaf_comap_iInf_of_isOpenImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type*} [Finite ι] (I : ι → Y.IdealSheafData) :
    (⨅ i, I i).comap f = ⨅ i, (I i).comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  rw [Scheme.IdealSheafData.ideal_iInf]
  simp only [iInf_apply]
  rw [Ideal.comap_iInf]
  rw [Scheme.IdealSheafData.ideal_iInf]
  simp only [iInf_apply]
  exact iInf_congr fun i =>
    (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I i) f U).symm

/-- The kernel of a quasi-compact morphism commutes with open base change. -/
theorem schemeKer_comap_of_isOpenImmersion
    {X Y Z : Scheme.{u}} (f : Z ⟶ Y) [QuasiCompact f]
    (g : X ⟶ Y) [IsOpenImmersion g] :
    f.ker.comap g = (pullback.fst g f).ker := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    f (pullback.fst g f) (pullback.snd g f) g
    (IsPullback.of_hasPullback g f) U]

/-- Scheme-theoretic pushforward commutes with open base change. -/
theorem idealSheaf_map_comap_of_isOpenImmersion
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : Z ⟶ Y) (I : Z.IdealSheafData)
    [QuasiCompact (I.subschemeι ≫ g)] :
    (I.map g).comap f =
      (I.comap (pullback.snd f g)).map (pullback.fst f g) := by
  rw [Scheme.IdealSheafData.map]
  rw [schemeKer_comap_of_isOpenImmersion]
  rw [Scheme.IdealSheafData.map]
  let e := (I.comapIso (pullback.snd f g)) ≪≫
    (pullbackLeftPullbackSndIso f g I.subschemeι)
  have he : e.hom ≫ pullback.fst f (I.subschemeι ≫ g) =
      (I.comap (pullback.snd f g)).subschemeι ≫ pullback.fst f g := by
    simp [e, Category.assoc]
  rw [← he, Scheme.Hom.ker_comp_of_isIso]

/-- Overlap compatibility implies the pairwise inclusion needed for descent. -/
theorem idealSheaf_le_comap_map_of_pullback_compatible
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : Z ⟶ Y) (J : X.IdealSheafData) (I : Z.IdealSheafData)
    [QuasiCompact (I.subschemeι ≫ g)]
    (h : J.comap (pullback.fst f g) =
      I.comap (pullback.snd f g)) :
    J ≤ (I.map g).comap f := by
  rw [idealSheaf_map_comap_of_isOpenImmersion f g I]
  rw [← h]
  exact Scheme.IdealSheafData.le_map_comap J (pullback.fst f g)

set_option backward.isDefEq.respectTransparency false in
/-- Transport compatibility from the given overlap to the canonical pullback. -/
theorem idealSheaf_overlapCompatible_on_pullback
    (D : Scheme.GlueData) (I : ∀ i : D.J, (D.U i).IdealSheafData)
    (h : ∀ i j, (I i).comap (D.f i j) =
      (I j).comap (D.t i j ≫ D.f j i))
    (i j : D.J) :
    (I i).comap (pullback.fst (D.ι i) (D.ι j)) =
      (I j).comap (pullback.snd (D.ι i) (D.ι j)) := by
  let e := IsLimit.conePointUniqueUpToIso
    (D.vPullbackConeIsLimit i j) (pullback.isLimit (D.ι i) (D.ι j))
  have he₁ : e.hom ≫ pullback.fst (D.ι i) (D.ι j) = D.f i j := by
    simpa [e, Scheme.GlueData.vPullbackCone] using
      (IsLimit.conePointUniqueUpToIso_hom_comp
        (D.vPullbackConeIsLimit i j)
        (pullback.isLimit (D.ι i) (D.ι j)) WalkingCospan.left)
  have he₂ : e.hom ≫ pullback.snd (D.ι i) (D.ι j) =
      D.t i j ≫ D.f j i := by
    simpa [e, Scheme.GlueData.vPullbackCone] using
      (IsLimit.conePointUniqueUpToIso_hom_comp
        (D.vPullbackConeIsLimit i j)
        (pullback.isLimit (D.ι i) (D.ι j)) WalkingCospan.right)
  have hh := h i j
  rw [← he₁, ← he₂, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp] at hh
  have := congrArg (fun K : (D.V (i, j)).IdealSheafData => K.comap e.inv) hh
  simpa only [← Scheme.IdealSheafData.comap_comp, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp] using this

/-- A finite compatible family is exactly the restriction of the intersection
of its pushforward ideals, provided the chart inclusions are quasi-compact. -/
theorem idealSheaf_finiteDescent_chart_eq
    (D : Scheme.GlueData) [Finite D.J]
    (I : ∀ i : D.J, (D.U i).IdealSheafData)
    (h : ∀ i j, (I i).comap (D.f i j) =
      (I j).comap (D.t i j ≫ D.f j i))
    (hqc : ∀ j, QuasiCompact (D.ι j)) :
    ∀ i, (I i) = (⨅ j, (I j).map (D.ι j)).comap (D.ι i) := by
  intro i
  apply le_antisymm
  · rw [idealSheaf_comap_iInf_of_isOpenImmersion]
    apply le_iInf
    intro j
    letI : QuasiCompact (D.ι j) := hqc j
    exact idealSheaf_le_comap_map_of_pullback_compatible (D.ι i) (D.ι j) (I i) (I j)
      (idealSheaf_overlapCompatible_on_pullback D I h i j)
  · apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
    exact iInf_le _ i

set_option backward.isDefEq.respectTransparency.types false in
/-- Affine charts with affine pairwise overlaps have quasi-compact inclusions
into the glued scheme. -/
theorem schemeGlueData_ι_quasiCompact_of_affine_overlaps
    (D : Scheme.GlueData)
    (hU : ∀ i, IsAffine (D.U i))
    (hV : ∀ i j, IsAffine (D.V (i, j)))
    (i : D.J) : QuasiCompact (D.ι i) := by
  letI : ∀ j : D.openCover.I₀, IsAffine (D.openCover.X j) := fun j => hU j
  apply HasAffineProperty.of_openCover (P := @QuasiCompact) D.openCover
  intro j
  change CompactSpace (pullback (D.ι i) (D.ι j) : Scheme).carrier
  let e := IsLimit.conePointUniqueUpToIso
    (D.vPullbackConeIsLimit i j) (pullback.isLimit (D.ι i) (D.ι j))
  letI : IsAffine (D.vPullbackCone i j).pt := hV i j
  letI : IsAffine (pullback (D.ι i) (D.ι j)) := IsAffine.of_isIso e.inv
  infer_instance

end

end E11Paper1

