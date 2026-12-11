module

public import E11Paper1.QuadraticAffineEffectiveDescent
public import E11Paper1.E11SpecializedDeckInvolution

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {B : Type} [CommRing B] (u : Bˣ)
variable {X : Scheme} (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u)))
  (e : X ≅ X)

/-- The action on the actual global sections of the given scheme. -/
def quadraticSchemeSectionAction : Γ(X, ⊤) ≃+* Γ(X, ⊤) :=
  (Scheme.Γ.mapIso e.op).commRingCatIsoToRingEquiv

/-- The coefficient-cover map on sections, with the Spec counit inserted. -/
def quadraticSchemeCoverHom : QuadraticUnitCover u →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (QuadraticUnitCover u))).inv ≫ p.appTop).hom

def quadraticSchemeBaseHom : B →+* Γ(X, ⊤) :=
  (quadraticSchemeCoverHom u p).comp (algebraMap B (QuadraticUnitCover u))

def quadraticSchemeRootUnit : Γ(X, ⊤)ˣ :=
  Units.map (quadraticSchemeCoverHom u p).toMonoidHom (quadraticUnitCoverRootUnit u)

theorem quadraticSchemeSectionAction_involutive
    (hsq : e.hom ≫ e.hom = 𝟙 X) :
    Function.Involutive (quadraticSchemeSectionAction e) := by
  intro a
  have h := congrArg (fun f : X ⟶ X => f.appTop) hsq
  simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
  exact congrArg (fun f : Γ(X, ⊤) ⟶ Γ(X, ⊤) => f.hom a) h

theorem quadraticSchemeSectionAction_semilinear
    (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom)
    (a : QuadraticUnitCover u) :
    quadraticSchemeSectionAction e (quadraticSchemeCoverHom u p a) =
      quadraticSchemeCoverHom u p (quadraticUnitDeckEquiv u a) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of (QuadraticUnitCover u))).inv ≫
      p.appTop ≫ e.hom.appTop =
      CommRingCat.ofHom (quadraticUnitDeckEquiv u).toRingHom ≫
        (Scheme.ΓSpecIso (CommRingCat.of (QuadraticUnitCover u))).inv ≫ p.appTop := by
    rw [← Scheme.Hom.comp_appTop, hp, Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso (CommRingCat.of (QuadraticUnitCover u))).inv ≫
      (Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv u).toRingHom)).appTop ≫
        p.appTop = _
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact congrArg (fun f : CommRingCat.of (QuadraticUnitCover u) ⟶ Γ(X, ⊤) => f.hom a) h

theorem quadraticSchemeBaseHom_fixed
    (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom) (b : B) :
    quadraticSchemeSectionAction e (quadraticSchemeBaseHom u p b) =
      quadraticSchemeBaseHom u p b := by
  change quadraticSchemeSectionAction e
    (quadraticSchemeCoverHom u p (algebraMap B (QuadraticUnitCover u) b)) = _
  rw [quadraticSchemeSectionAction_semilinear u p e hp,
    (quadraticUnitDeckEquiv u).commutes]
  rfl

theorem quadraticSchemeRootUnit_neg
    (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom) :
    quadraticSchemeSectionAction e (quadraticSchemeRootUnit u p : Γ(X, ⊤)) =
      -(quadraticSchemeRootUnit u p : Γ(X, ⊤)) := by
  change quadraticSchemeSectionAction e
    (quadraticSchemeCoverHom u p (quadraticUnitCoverRootUnit u : QuadraticUnitCover u)) =
      -(quadraticSchemeCoverHom u p (quadraticUnitCoverRootUnit u : QuadraticUnitCover u))
  rw [quadraticUnitCoverRootUnit, IsUnit.unit_spec,
    quadraticSchemeSectionAction_semilinear u p e hp, quadraticUnitDeckEquiv_root, map_neg]

theorem quadraticSchemeRootUnit_sq :
    (quadraticSchemeRootUnit u p : Γ(X, ⊤)) ^ 2 = quadraticSchemeBaseHom u p (u : B) := by
  change (quadraticSchemeCoverHom u p (quadraticUnitCoverRootUnit u : QuadraticUnitCover u)) ^ 2 = _
  rw [← map_pow, quadraticUnitCoverRootUnit_sq]
  rfl

theorem quadraticSchemeCoverHom_eq_reconstruction :
    quadraticSchemeCoverHom u p =
      quadraticAffineCoverHom (quadraticSchemeBaseHom u p) u (quadraticSchemeRootUnit u p)
        (quadraticSchemeRootUnit_sq u p) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro b
    simp only [RingHom.comp_apply]
    rw [quadraticAffineCoverHom_of]
    rfl
  · rw [quadraticAffineCoverHom_root]
    change quadraticSchemeCoverHom u p (AdjoinRoot.root _) =
      quadraticSchemeCoverHom u p (quadraticUnitCoverRootUnit u : QuadraticUnitCover u)
    rw [quadraticUnitCoverRootUnit, IsUnit.unit_spec]

def quadraticAffineSchemeDescendedBaseHom
    (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom) :
    B →+* quadraticFixedSubring (quadraticSchemeSectionAction e) :=
  quadraticFixedBaseHom (quadraticSchemeSectionAction e) (quadraticSchemeBaseHom u p)
    (quadraticSchemeBaseHom_fixed u p e hp)

def quadraticAffineSchemeDescentMap [IsAffine X] :
    X ⟶ Spec (CommRingCat.of (quadraticFixedSubring (quadraticSchemeSectionAction e))) :=
  X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
    (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype)

theorem quadraticSchemeCoverHom_spec [IsAffine X] :
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (quadraticSchemeCoverHom u p)) = p := by
  change X.isoSpec.hom ≫
    Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (QuadraticUnitCover u))).inv ≫ p.appTop) = p
  rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality]
  simp

/-- An actual affine scheme with the specified semilinear involution descends
to Spec of its fixed global sections. Its cover projection is literally p. -/
theorem quadraticAffineSchemeEffectiveDescent_isPullback [IsAffine X]
    [Invertible (2 : B)]
    (hsq : e.hom ≫ e.hom = 𝟙 X)
    (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom) :
    IsPullback (quadraticAffineSchemeDescentMap e) p
      (Spec.map (CommRingCat.ofHom (quadraticAffineSchemeDescendedBaseHom u p e hp)))
      (quadraticUnitCoverMap u) := by
  have htwo := (isUnit_of_invertible (2 : B)).map (quadraticSchemeBaseHom u p)
  rw [map_ofNat] at htwo
  letI := htwo.invertible
  have h := quadraticAffineEffectiveDescent_isPullback
    (quadraticSchemeSectionAction e) (quadraticSchemeSectionAction_involutive e hsq)
    (quadraticSchemeBaseHom u p) (quadraticSchemeBaseHom_fixed u p e hp)
    u (quadraticSchemeRootUnit u p) (quadraticSchemeRootUnit_neg u p e hp)
    (quadraticSchemeRootUnit_sq u p)
  rw [← quadraticSchemeCoverHom_eq_reconstruction u p] at h
  apply h.of_iso' X.isoSpec (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · simpa using quadraticSchemeCoverHom_spec u p
  · rfl
  · rfl

end
end E11Paper1
