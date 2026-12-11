module

public import E11Paper1.OriginalMixedCoveredAgreement
public import E11Paper1.OriginalSectorSmoothCocycle

@[expose] public section

namespace E11Paper1
noncomputable section
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace OriginalMixedSmoothFace
open OriginalSectorFaces
open OriginalCrossedSmoothAmbientBranches (L selected)
open OriginalExceptionalActualFace (atlasIndex boundaryFace face_lt_three)
open OriginalExceptionalFaceLattice (exceptionalIndex exceptionalCoefficientMatrix)
open OriginalMixedSignedCharacters (basePart)
open OriginalCrossedSmoothGraphBranches (i)

def localRay (r : RefinedRay) : Fin 4 → ℤ :=
  let g := refinedRayGlobalLatticeCoord r
  ![g 0 + g 3, g 1, g 2, -g 3]

def liftedRay (r : RefinedRay) : L :=
  let g := localRay r
  let s := g 0 + g 1 + g 2 + g 3
  ![2 * s, g 1 + g 3, g 2 + g 3, g 3, s]

def character : L →+ (Fin 4 → ℤ) where
  toFun z := e11LocalToGlobalCharacter
    (exceptionalCoefficientMatrix.mulVec (basePart z) + z 4 • (fun _ => 1))
  map_zero' := by
    rw [show basePart (0 : L) = 0 from rfl, Matrix.mulVec_zero]
    simp
  map_add' z w := by
    rw [show basePart (z + w) = basePart z + basePart w from rfl, Matrix.mulVec_add]
    simp only [Pi.add_apply, add_smul, map_add]
    abel

theorem pairing (r : RefinedRay) (z : L) :
    refinedRayCharacterPairing (character z) r = UniversalSectorFan.pair (liftedRay r) z := by
  have hs : z 4 • (fun _ : Fin 4 => (1 : ℤ)) = fun _ : Fin 4 => z 4 := by
    funext j
    change z 4 * 1 = z 4
    rw [mul_one]
  change refinedRayCharacterPairing (e11LocalToGlobalCharacter
    (exceptionalCoefficientMatrix.mulVec (basePart z) + z 4 • (fun _ => 1))) r = _
  rw [hs]
  simp [liftedRay, localRay, refinedRayCharacterPairing, UniversalSectorFan.pair,
    e11LocalToGlobalCharacter, exceptionalCoefficientMatrix, basePart,
    dotProduct, Fin.sum_univ_four, Fin.sum_univ_five]
  dsimp [Matrix.vecHead, Matrix.vecTail]
  ring

def pos : Fin 4 → Fin 3 → Fin 5 := ![![1,2,3], ![1,2,3], ![1,2,3], ![1,4,3]]

theorem lifted_chart (k f : Fin 4) (l : Fin 3) :
    liftedRay (e11AffineChartGlobalCell (atlasIndex k f) l.castSucc) =
      liftRay (i k) (UniversalSectorFan.ray (selected f) (pos f l)) := by
  unfold atlasIndex
  rw [e11ExceptionalChart_localCell]
  fin_cases k <;> fin_cases f <;> fin_cases l <;> decide +kernel

def common (a f b g : Fin 4) : Finset RayCode :=
  chartCodes (i a) (selected f) ∩ chartCodes (i b) (selected g)

theorem lifted_mem (a f b g : Fin 4) {r : RefinedRay} (hr : r ∈ OriginalMixedRawFace.rays a f b g) :
    liftedRay r ∈ globalRays (common a f b g) := by
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hr
  rw [common, globalRays_inter, Finset.mem_inter]
  have hl (k d : Fin 4) (h : r ∈ boundaryFace.image (e11AffineChartGlobalCell (atlasIndex k d))) :
      liftedRay r ∈ globalRays (chartCodes (i k) (selected d)) := by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
    let p : Fin 3 := ⟨l.val, face_lt_three l hl⟩
    have hp : p.castSucc = l := Fin.ext rfl
    rw [← hp, lifted_chart]
    exact Finset.mem_image.mpr ⟨rayCode (i k) (selected d) (pos d p),
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, rayCode_original _ _ _⟩
  exact ⟨hl a f ha, hl b g hb⟩

theorem restricted (a f b g : Fin 4) :
    common a f b g ⊆ restrictedCodes (i a) (i b) (selected f) := by
  intro r hr
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hr
  exact Finset.mem_filter.mpr ⟨ha, chartCodes_support _ _ hb⟩

def restrictCharacter (a f b g : Fin 4) :
    UniversalSectorFan.dualMonoid (globalRays (common a f b g)) →+
      refinedFaceDualSemigroup (OriginalMixedRawFace.rays a f b g) where
  toFun z := ⟨character z.val, fun r hr => by
    rw [pairing]
    exact z.property _ (lifted_mem a f b g hr)⟩
  map_zero' := Subtype.ext character.map_zero
  map_add' z w := Subtype.ext (character.map_add z.val w.val)

end OriginalMixedSmoothFace
end
end E11Paper1


