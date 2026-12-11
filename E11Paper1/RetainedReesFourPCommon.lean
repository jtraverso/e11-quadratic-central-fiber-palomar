module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourPCharts

@[expose] public section

/-! The retained P charts embedded in the common graph quotient. -/
namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesP
open OriginalSectorGraphEmbeddings
open RetainedReesR (χ χ_zero χ_add χ_mul)

theorem χ_value (m : UniversalSectorFan.Lattice) :
    (χ m : Common) = quotientLocal 3 (AddMonoidAlgebra.single m 1) := rfl

-- Use the proved character identities while elaborating the following proofs.
-- This local transparency choice does not change the definition or the kernel.
attribute [local irreducible] RetainedReesR.χ

def legacyEmbedding (c : BZeroSSChart) : BZeroSSChartRing c →+* Common :=
  (embedding 3 (index c)).comp (chartIso c).symm.toRingHom

theorem legacyEmbedding_injective (c : BZeroSSChart) : Function.Injective (legacyEmbedding c) :=
  (embedding_injective 3 (index c)).comp (chartIso c).symm.injective

theorem legacyEmbedding_scalar (c : BZeroSSChart) (a : ℂ) :
    legacyEmbedding c (algebraMap ℂ _ a) = algebraMap ℂ Common a := by
  change embedding 3 (index c) ((chartIso c).symm (algebraMap ℂ _ a)) = _
  rw [(chartIso c).symm.commutes]
  exact OriginalSectorOriginalBase.graph_embedding_scalar 3 (index c) a

theorem legacyEmbedding_signed (c : BZeroSSChart) (l : Fin 5) :
    legacyEmbedding c (Ideal.Quotient.mk _ (C (UniversalSectorFan.coordinateSign (index c) l) * X l)) =
      (χ (UniversalSectorFan.dual (index c) l) : Common) := by
  rw [← chartIso_dual]
  change embedding 3 (index c) ((chartIso c).symm (chartIso c _)) = _
  rw [AlgEquiv.symm_apply_apply, embedding_mk, RetainedReesSparse.dualMonomial,
    UniversalSectorFan.embed_single]
  exact (χ_value _).symm

theorem legacyEmbedding_X (c : BZeroSSChart) (l : Fin 5) :
    legacyEmbedding c (ssX l) = algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) *
      (χ (UniversalSectorFan.dual (index c) l) : Common) := by
  have h := legacyEmbedding_signed c l
  simp only [map_mul] at h
  change legacyEmbedding c (algebraMap ℂ _ (UniversalSectorFan.coordinateSign (index c) l)) *
    legacyEmbedding c (ssX l) = (χ (UniversalSectorFan.dual (index c) l) : Common) at h
  rw [legacyEmbedding_scalar] at h
  have hs : algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) *
      algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) = 1 :=
    (map_mul (algebraMap ℂ Common) _ _).symm.trans
      ((congrArg (algebraMap ℂ Common) (UniversalSectorFan.coordinateSign_sq (index c) l)).trans
        (map_one (algebraMap ℂ Common)))
  calc
    _ = 1 * legacyEmbedding c (ssX l) := (one_mul _).symm
    _ = (algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) *
        algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l)) *
          legacyEmbedding c (ssX l) := congrArg (fun u : Common => u * legacyEmbedding c (ssX l)) hs.symm
    _ = algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) *
        (algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) l) *
          legacyEmbedding c (ssX l)) := mul_assoc _ _ _
    _ = _ := congrArg (fun u : Common => algebraMap ℂ Common
      (UniversalSectorFan.coordinateSign (index c) l) * u) h

theorem legacyEmbedding_X_unit (c : BZeroSSChart) (l : Fin 5) :
    IsUnit (legacyEmbedding c (ssX l)) := by
  rw [legacyEmbedding_X]
  apply IsUnit.mul
  · have hs : IsUnit (UniversalSectorFan.coordinateSign (index c) l) := by
      unfold UniversalSectorFan.coordinateSign
      split_ifs <;> norm_num
    exact hs.map (algebraMap ℂ Common)
  · exact (χ _).isUnit


def χHom : Multiplicative UniversalSectorFan.Lattice →* Commonˣ where
  toFun m := χ m.toAdd
  map_one' := χ_zero
  map_mul' m n := χ_add m.toAdd n.toAdd

theorem χ_zsmul (n : ℤ) (m : UniversalSectorFan.Lattice) : χ (n • m) = χ m ^ n :=
  χHom.map_zpow (Multiplicative.ofAdd m) n

theorem χ_sum {J : Type} (s : Finset J) (f : J → UniversalSectorFan.Lattice) :
    χ (∑ j ∈ s, f j) = ∏ j ∈ s, χ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, χ_zero]
  | @insert j s hj ih =>
    calc
      _ = χ (f j + ∑ k ∈ s, f k) := congrArg χ (Finset.sum_insert hj)
      _ = χ (f j) * χ (∑ k ∈ s, f k) := χ_add _ _
      _ = χ (f j) * ∏ k ∈ s, χ (f k) := congrArg (fun u : Commonˣ => χ (f j) * u) ih
      _ = _ := (Finset.prod_insert (f := fun k => χ (f k)) hj).symm

theorem legacyEmbedding_reference (l : Fin 5) : legacyEmbedding .u3 (ssX l) =
    (χ (UniversalSectorFan.dual 10 l) : Common) := by
  have h := legacyEmbedding_X .u3 l
  rw [sign_reference, map_one, one_mul] at h
  exact h

theorem torusElt_unit : IsUnit (legacyEmbedding .u3 ssTorusElt) := by
  simp only [map_mul]
  exact ((legacyEmbedding_X_unit .u3 1).mul (legacyEmbedding_X_unit .u3 2)).mul
    (legacyEmbedding_X_unit .u3 3)

def torusEmbedding : BZeroSSTorusRing →+* Common :=
  kLoc (legacyEmbedding .u3) ssTorusElt torusElt_unit

theorem torusEmbedding_injective : Function.Injective torusEmbedding :=
  kLoc_injective _ (legacyEmbedding_injective .u3) _ torusElt_unit

theorem torusEmbedding_base (x : BZeroSSChartRing .u3) :
    torusEmbedding (algebraMap _ BZeroSSTorusRing x) = legacyEmbedding .u3 x := kLoc_algebraMap _ _ _ x

theorem torusEmbedding_scalar (a : ℂ) :
    torusEmbedding (algebraMap ℂ BZeroSSTorusRing a) = algebraMap ℂ Common a := by
  rw [IsScalarTower.algebraMap_apply ℂ (BZeroSSChartRing .u3) BZeroSSTorusRing,
    torusEmbedding_base, legacyEmbedding_scalar]

theorem torusEmbedding_U3 (l : Fin 3) :
    Units.map torusEmbedding.toMonoidHom (ssU3 l) = χ (UniversalSectorFan.dual 10 (ssI l)) := by
  apply Units.ext
  change torusEmbedding (ssU3 l) = _
  exact (congrArg torusEmbedding (ssU3_val l)).trans
    ((torusEmbedding_base (ssX (ssI l))).trans (legacyEmbedding_reference (ssI l)))

theorem χ_character (m : Fin 3 → ℤ) :
    χ (character m) = ∏ l : Fin 3, χ (UniversalSectorFan.dual 10 (ssI l)) ^ m l := by
  exact (χ_sum Finset.univ (fun l : Fin 3 => m l • UniversalSectorFan.dual 10 (ssI l))).trans
    (Finset.prod_congr rfl (fun l _ => χ_zsmul (m l) _))

theorem torusEmbedding_character (m : Fin 3 → ℤ) :
    Units.map torusEmbedding.toMonoidHom (ssChi .u3 m) = χ (character m) := by
  have h : ssChi .u3 m = ∏ l : Fin 3, ssU3 l ^ m l :=
    Finset.prod_congr rfl (fun l _ => congrArg (fun u : BZeroSSTorusRingˣ => u ^ m l) (ssU3_eq l))
  calc
    _ = Units.map torusEmbedding.toMonoidHom (∏ l : Fin 3, ssU3 l ^ m l) :=
      congrArg (Units.map torusEmbedding.toMonoidHom) h
    _ = ∏ l : Fin 3, Units.map torusEmbedding.toMonoidHom (ssU3 l ^ m l) :=
      map_prod (Units.map torusEmbedding.toMonoidHom) _ Finset.univ
    _ = ∏ l : Fin 3, Units.map torusEmbedding.toMonoidHom (ssU3 l) ^ m l :=
      Finset.prod_congr rfl (fun l _ => map_zpow (Units.map torusEmbedding.toMonoidHom) _ _)
    _ = ∏ l : Fin 3, χ (UniversalSectorFan.dual 10 (ssI l)) ^ m l :=
      Finset.prod_congr rfl (fun l _ => congrArg (fun u : Commonˣ => u ^ m l) (torusEmbedding_U3 l))
    _ = _ := (χ_character m).symm

theorem torusEmbedding_ssChi (c : BZeroSSChart) (m : Fin 3 → ℤ) :
    torusEmbedding (ssChi c m) = algebraMap ℂ Common (ssSign c m) * (χ (character m) : Common) := by
  rw [ssChi_sign, map_mul, torusEmbedding_scalar]
  exact congrArg (fun x : Common => algebraMap ℂ Common (ssSign c m) * x)
    (congrArg Units.val (torusEmbedding_character m))

theorem torusEmbedding_chart (c : BZeroSSChart) :
    torusEmbedding.comp (ssPhi c).toRingHom = legacyEmbedding c := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change torusEmbedding (ssPhi c (algebraMap ℂ _ a)) = legacyEmbedding c (algebraMap ℂ _ a)
    rw [(ssPhi c).commutes, torusEmbedding_scalar, legacyEmbedding_scalar]
  · intro k
    change torusEmbedding (ssPhi c (ssX k)) = legacyEmbedding c (ssX k)
    rw [ssPhi_X, legacyEmbedding_X]
    fin_cases k
    · change torusEmbedding (ssK 0) = _
      rw [torusEmbedding_base, legacyEmbedding_reference]
      change (χ (UniversalSectorFan.dual 10 0) : Common) =
        algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) 0) *
          (χ (UniversalSectorFan.dual (index c) 0) : Common)
      rw [sign_zero c, dual_zero c, map_one, one_mul]
    · change torusEmbedding (ssChi c (ssDual c 0)) = _
      rw [torusEmbedding_ssChi, character_dual, sign_dual]
      rfl
    · change torusEmbedding (ssChi c (ssDual c 1)) = _
      rw [torusEmbedding_ssChi, character_dual, sign_dual]
      rfl
    · change torusEmbedding (ssChi c (ssDual c 2)) = _
      rw [torusEmbedding_ssChi, character_dual, sign_dual]
      rfl
    · change torusEmbedding (ssK 4) = _
      rw [torusEmbedding_base, legacyEmbedding_reference]
      change (χ (UniversalSectorFan.dual 10 4) : Common) =
        algebraMap ℂ Common (UniversalSectorFan.coordinateSign (index c) 4) *
          (χ (UniversalSectorFan.dual (index c) 4) : Common)
      rw [sign_four c, dual_four c, map_one, one_mul]

end RetainedReesP
end
end E11Paper1.Chart4
