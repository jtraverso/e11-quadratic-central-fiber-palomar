module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourSparseCharts

@[expose] public section

/-! The retained sparse torus embeds injectively in the graph comparison ring.
It agrees with every one of the eight WHOLE retained chart embeddings. -/
namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesSparse
open OriginalSectorSparseLattice OriginalSectorGraphEmbeddings
attribute [local instance] legacyCommRing legacySelfAction

theorem localizationEmbedding_base (c : Fin 8) (a : BZeroSpChartRing (chart c)) :
    localizationEmbedding c (algebraMap (BZeroSpChartRing (chart c)) _ a) = legacyEmbedding c a :=
  kLoc_algebraMap _ _ _ a

theorem legacyPhiProd_unit (c : BZeroSpChart) : IsUnit (spPhi c (spProdY c)) := by
  have h := spPhi_spH_isUnit c Finset.univ
  simp only [spH, Fin.prod_univ_four] at h
  exact h

def localizationToTorus (c : BZeroSpChart) : Localization.Away (spProdY c) →+* BZeroSpTorusRing :=
  kLoc (spPhi c).toRingHom (spProdY c) (legacyPhiProd_unit c)

theorem torusLocalization_inverse (c : BZeroSpChart) :
    (localizationToTorus c).comp (spPsi c) = RingHom.id BZeroSpTorusRing := by
  apply IsLocalization.ringHom_ext (Submonoid.powers spTorusElt)
  apply RingHom.ext
  intro a
  change localizationToTorus c (spPsi c (algebraMap BZeroSparseSubstRing BZeroSpTorusRing a)) = _
  rw [spPsi_algebraMap]
  change kLoc (spPhi c).toRingHom (spProdY c) _
    (algebraMap (BZeroSpChartRing c) _ (bZeroSpFromSubst c a)) = _
  rw [kLoc_algebraMap]
  exact RingHom.congr_fun (spPhi_comp_fromSubst_ringHom c) a

theorem torusLocalization_injective (c : BZeroSpChart) : Function.Injective (spPsi c) := by
  intro a b hab
  have h := congrArg (localizationToTorus c) hab
  change ((localizationToTorus c).comp (spPsi c)) a =
    ((localizationToTorus c).comp (spPsi c)) b at h
  rw [torusLocalization_inverse] at h
  exact h

def torusEmbedding : BZeroSpTorusRing →+* Common :=
  (localizationEmbedding 0).comp (spPsi (chart 0))

theorem torusEmbedding_injective : Function.Injective torusEmbedding :=
  (localizationEmbedding_injective 0).comp (torusLocalization_injective (chart 0))

theorem torusEmbedding_reference :
    torusEmbedding.comp (spPhi (chart 0)).toRingHom = legacyEmbedding 0 := by
  rw [torusEmbedding, RingHom.comp_assoc, spPsi_comp_phi]
  apply RingHom.ext
  intro a
  exact localizationEmbedding_base 0 a

def commonCharacter (m : Fin 4 → ℤ) : Commonˣ :=
  (OriginalSectorOriginalBase.characterUnit (character m)).map (quotientLocal 3)

theorem commonCharacter_zero : commonCharacter 0 = 1 := by
  apply Units.ext
  change quotientLocal 3 (AddMonoidAlgebra.single (character 0) 1) = 1
  rw [map_zero]
  exact map_one (quotientLocal 3)

theorem commonCharacter_add (m n : Fin 4 → ℤ) :
    commonCharacter (m + n) = commonCharacter m * commonCharacter n := by
  apply Units.ext
  change quotientLocal 3 (AddMonoidAlgebra.single (character (m + n)) 1) =
    quotientLocal 3 (AddMonoidAlgebra.single (character m) 1) *
      quotientLocal 3 (AddMonoidAlgebra.single (character n) 1)
  rw [map_add, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

def commonCharacterHom : Multiplicative (Fin 4 → ℤ) →* Commonˣ where
  toFun m := commonCharacter m.toAdd
  map_one' := commonCharacter_zero
  map_mul' m n := commonCharacter_add m.toAdd n.toAdd

theorem commonCharacter_zsmul (n : ℤ) (m : Fin 4 → ℤ) :
    commonCharacter (n • m) = commonCharacter m ^ n :=
  commonCharacterHom.map_zpow (Multiplicative.ofAdd m) n

theorem commonCharacter_sum {J : Type} (s : Finset J) (f : J → Fin 4 → ℤ) :
    commonCharacter (∑ j ∈ s, f j) = ∏ j ∈ s, commonCharacter (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, commonCharacter_zero]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, commonCharacter_add, ih]

theorem localizationEmbedding_unit (c : Fin 8) (l : Fin 4) :
    Units.map (localizationEmbedding c).toMonoidHom (spYu (chart c) l) =
      commonCharacter (spDual (chart c) l) := by
  apply Units.ext
  change localizationEmbedding c (spYu (chart c) l) = _
  rw [spYu_val, localizationEmbedding_base, legacyEmbedding_coordinate, ← dual_bridge]
  rfl

theorem localizationEmbedding_character (c : Fin 8) (m : Fin 4 → ℤ) :
    (spChiY (chart c) m).map (localizationEmbedding c) = commonCharacter m := by
  change (Units.map (localizationEmbedding c).toMonoidHom)
    (∏ l : Fin 4, spYu (chart c) l ^ spPair m (spRayVec (spChartRay (chart c) l))) = _
  simp only [map_prod, map_zpow, localizationEmbedding_unit, ← commonCharacter_zsmul]
  rw [← commonCharacter_sum, spDual_expansion]

theorem torusEmbedding_character (m : Fin 4 → ℤ) :
    torusEmbedding (spChi m) = (commonCharacter m : Common) := by
  change localizationEmbedding 0 (spPsi (chart 0) (spChi m)) = _
  rw [spPsi_spChi]
  exact congrArg Units.val (localizationEmbedding_character 0 m)

theorem torusEmbedding_scalar (a : ℂ) :
    torusEmbedding (algebraMap ℂ BZeroSpTorusRing a) = algebraMap ℂ Common a := by
  rw [← (spPhi (chart 0)).commutes]
  exact (RingHom.congr_fun torusEmbedding_reference _).trans (legacyEmbedding_scalar 0 a)

theorem torusEmbedding_x0 : torusEmbedding (spK 0) =
    quotientLocal 3 (AddMonoidAlgebra.single (UniversalSectorFan.character 0) 1) := by
  change localizationEmbedding 0 (spPsi (chart 0) (spK 0)) = _
  rw [spPsi_spK]
  change localizationEmbedding 0 (algebraMap (BZeroSpChartRing (chart 0)) _ (spX 0)) = _
  rw [localizationEmbedding_base, legacyEmbedding_x0]

theorem torusEmbedding_chart (c : Fin 8) :
    torusEmbedding.comp (spPhi (chart c)).toRingHom = legacyEmbedding c := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change torusEmbedding (spPhi (chart c) (algebraMap ℂ _ a)) = legacyEmbedding c (algebraMap ℂ _ a)
    rw [(spPhi (chart c)).commutes, torusEmbedding_scalar, legacyEmbedding_scalar]
  · intro l
    change torusEmbedding (spPhi (chart c) (spX l)) = legacyEmbedding c (spX l)
    rw [spPhi_mk, aeval_X]
    refine Fin.cases ?_ (fun k => ?_) l
    · change torusEmbedding (spK 0) = legacyEmbedding c (spX 0)
      rw [torusEmbedding_x0, legacyEmbedding_x0]
    · rw [spVals_succ, torusEmbedding_character, legacyEmbedding_coordinate, ← dual_bridge]
      rfl

end RetainedReesSparse
end
end E11Paper1.Chart4
