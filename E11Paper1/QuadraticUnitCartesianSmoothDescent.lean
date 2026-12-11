module

public import E11Paper1.QuadraticUnitSmoothDescent
public import E11Paper1.QuadraticBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- Smoothness descends through an actual cartesian unit-root cover. The
ground map on the target is retained; neither a target involution nor an
abstract identification of coordinate rings is assumed. -/
theorem quadraticUnitCartesian_smooth_descend {K B C : Type}
    [CommRing K] [CommRing B] [CommRing C] [IsNoetherianRing K] [Invertible (2 : K)]
    (u : Bˣ) (κ : B →+* C) (β : K →+* C) {X : Scheme}
    (q : X ⟶ Spec (CommRingCat.of C))
    (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u)))
    (hsq : IsPullback q p (Spec.map (CommRingCat.ofHom κ)) (quadraticUnitCoverMap u))
    (h : Smooth (q ≫ Spec.map (CommRingCat.ofHom β))) :
    Smooth (Spec.map (CommRingCat.ofHom β)) := by
  let v : Cˣ := Units.map κ u
  let e : X ≅ Spec (CommRingCat.of (QuadraticUnitCover v)) :=
    hsq.isoPullback ≪≫ (quadraticEquation_isPullback κ (u : B)).isoPullback.symm
  have he : e.hom ≫ quadraticUnitCoverMap v = q := by
    have hi : (quadraticEquation_isPullback κ (u : B)).isoPullback.inv ≫
        quadraticUnitCoverMap v =
        pullback.fst (Spec.map (CommRingCat.ofHom κ)) (quadraticUnitCoverMap u) := by
      exact ((quadraticEquation_isPullback κ (u : B)).isoPullback.inv_comp_eq).2
        (quadraticEquation_isPullback κ (u : B)).isoPullback_hom_fst.symm
    calc
      e.hom ≫ quadraticUnitCoverMap v =
          hsq.isoPullback.hom ≫ ((quadraticEquation_isPullback κ (u : B)).isoPullback.inv ≫
            quadraticUnitCoverMap v) := Category.assoc _ _ _
      _ = hsq.isoPullback.hom ≫
          pullback.fst (Spec.map (CommRingCat.ofHom κ)) (quadraticUnitCoverMap u) :=
        congrArg (hsq.isoPullback.hom ≫ ·) hi
      _ = q := hsq.isoPullback_hom_fst
  have hs : Smooth (quadraticUnitCoverMap v ≫ Spec.map (CommRingCat.ofHom β)) := by
    have heq : quadraticUnitCoverMap v ≫ Spec.map (CommRingCat.ofHom β) =
        e.inv ≫ (q ≫ Spec.map (CommRingCat.ofHom β)) := by
      rw [← he]
      simp
    rw [heq]
    letI := h
    infer_instance
  letI : Algebra K C := β.toAlgebra
  have hA : Algebra.Smooth K (QuadraticUnitCover v) := by
    unfold quadraticUnitCoverMap at hs
    rw [← Spec.map_comp] at hs
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  letI := hA
  have hC : Algebra.Smooth K C := quadraticUnitCover_smooth_descend v
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hC)

end
end E11Paper1
