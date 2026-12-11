module

public import E11Paper1.OriginalSmoothActualFaceLocalization

@[expose] public section

/-! The ACTUAL common B-unit coefficient ring is the principal gamma-open
of the original exceptional coefficient ring. All scheme points are included. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalCommonPrincipalOpen
local instance awayOpen (R : Type) [CommRing R] (a : R) :
    IsOpenImmersion (localizationAwaySpecι R a) := localizationAwaySpecι_isOpenImmersion R a
open OriginalExceptionalCommonRoot OriginalExceptionalCartier
abbrev A := OriginalPencilConeAlgebra 0
abbrev B := OriginalPencilOpenCoefficients 0

def gamma (k : Fin 4) : A := AddMonoidAlgebra.single (originalPencilDualGenerator 0 k) 1

theorem face_denominator (k : Fin 4) : originalPencilRayFaceCoefficientDenominator 0
    (originalPencilCommonRays 0 (neighbor k)) Finset.inter_subset_left = gamma k := by
  erw [originalPencilRayFaceCoefficientDenominator_eq_prod 0
    (originalPencilCommonRays 0 (neighbor k)) Finset.inter_subset_left]
  have h : (originalPencilRayFacePositions 0 (originalPencilCommonRays 0 (neighbor k)))ᶜ = {k} := by
    fin_cases k <;> decide +kernel
  rw [h, Finset.prod_singleton]
  rfl

def faceMap (k : Fin 4) := Spec.map (CommRingCat.ofHom (originalPencilCommonFaceLeft 0 (neighbor k)))
instance (k : Fin 4) : IsOpenImmersion (faceMap k) := originalPencilCommonFaceLeft_isOpenImmersion _ _

theorem face_range (k : Fin 4) : Set.range (faceMap k) = (PrimeSpectrum.basicOpen (gamma k) : Set (PrimeSpectrum A)) := by
  change Set.range (Spec.map (CommRingCat.ofHom (originalPencilRayFaceRestriction 0 _ _))) = _
  erw [← originalPencilRayFaceCoefficientEquiv_comp 0
    (originalPencilCommonRays 0 (neighbor k)) Finset.inter_subset_left,
    originalPencil_range_spec_comp_iso]
  change Set.range (localizationAwaySpecι A (originalPencilRayFaceCoefficientDenominator 0 _ _)) = _
  erw [face_denominator k, range_localizationAwaySpecι]

def toCone (k : Fin 4) : Spec (CommRingCat.of (Coefficients k)) ⟶ Spec (CommRingCat.of A) :=
  localizationAwaySpecι (Face k) (rightB k) ≫ faceMap k
instance (k : Fin 4) : IsOpenImmersion (toCone k) := by unfold toCone; infer_instance

def toBase (k : Fin 4) := Spec.map (CommRingCat.ofHom (leftHom k))

@[reassoc]
theorem toBase_triangle (k : Fin 4) : toBase k ≫ localizationAwaySpecι A (originalPencilSparseSection 0) = toCone k := by
  unfold toBase toCone faceMap localizationAwaySpecι
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro a
  exact leftHom_coefficient k a

instance (k : Fin 4) : IsOpenImmersion (toBase k) := by
  haveI : IsOpenImmersion (toBase k ≫ localizationAwaySpecι A (originalPencilSparseSection 0)) := by
    rw [toBase_triangle]
    infer_instance
  exact IsOpenImmersion.of_comp _ (localizationAwaySpecι A (originalPencilSparseSection 0))

theorem cone_range (k : Fin 4) : Set.range (toCone k) =
    (PrimeSpectrum.basicOpen (originalPencilSparseSection 0 * gamma k) : Set (PrimeSpectrum A)) := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    let y := localizationAwaySpecι (Face k) (rightB k) z
    have hright : rightB k ∉ y.asIdeal := by
      have hy : y ∈ Set.range (localizationAwaySpecι (Face k) (rightB k)) := ⟨z,rfl⟩
      rw [range_localizationAwaySpecι] at hy
      exact hy
    have hleft : originalPencilCommonFaceLeft 0 (neighbor k) (originalPencilSparseSection 0) ∉ y.asIdeal := by
      rw [sparse_transition_square]
      intro h
      rcases y.isPrime.mem_or_mem h with h | h
      · exact y.isPrime.ne_top (y.asIdeal.eq_top_of_isUnit_mem h ((rootUnit k).isUnit.pow 2))
      · exact hright h
    have hg : gamma k ∉ (toCone k z).asIdeal := by
      have h : toCone k z ∈ Set.range (faceMap k) := ⟨y,rfl⟩
      rw [face_range] at h
      exact h
    have hB : originalPencilSparseSection 0 ∉ (toCone k z).asIdeal := hleft
    exact fun h => ((toCone k z).isPrime.mem_or_mem h).elim hB hg
  · intro hp
    have hB : originalPencilSparseSection 0 ∉ p.asIdeal :=
      fun h => hp (p.asIdeal.mul_mem_right (gamma k) h)
    have hg : gamma k ∉ p.asIdeal :=
      fun h => hp (p.asIdeal.mul_mem_left (originalPencilSparseSection 0) h)
    have hr : p ∈ Set.range (faceMap k) := by rw [face_range]; exact hg
    obtain ⟨y,hy⟩ := hr
    have hleft : originalPencilCommonFaceLeft 0 (neighbor k) (originalPencilSparseSection 0) ∉ y.asIdeal := by
      change originalPencilSparseSection 0 ∉ (faceMap k y).asIdeal
      rw [hy]
      exact hB
    have hright : rightB k ∉ y.asIdeal := by
      intro h
      apply hleft
      rw [sparse_transition_square]
      exact y.asIdeal.mul_mem_left _ h
    have hr : y ∈ Set.range (localizationAwaySpecι (Face k) (rightB k)) := by
      rw [range_localizationAwaySpecι]
      exact hright
    obtain ⟨z,hz⟩ := hr
    refine ⟨z,?_⟩
    change faceMap k (localizationAwaySpecι (Face k) (rightB k) z) = p
    rw [hz]
    exact hy

def gammaBase (k : Fin 4) : B := algebraMap A B (gamma k)

theorem base_range (k : Fin 4) : Set.range (toBase k) =
    (PrimeSpectrum.basicOpen (gammaBase k) : Set (PrimeSpectrum B)) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    have h : toCone k z ∈ Set.range (toCone k) := ⟨z,rfl⟩
    rw [cone_range] at h
    have hg : gamma k ∉ (toCone k z).asIdeal :=
      fun hh => h ((toCone k z).asIdeal.mul_mem_left (originalPencilSparseSection 0) hh)
    change gamma k ∉ (localizationAwaySpecι A (originalPencilSparseSection 0) (toBase k z)).asIdeal
    have he := congrArg (fun f => f z) (toBase_triangle k)
    change localizationAwaySpecι A (originalPencilSparseSection 0) (toBase k z) = toCone k z at he
    rw [he]
    exact hg
  · intro hx
    let p := localizationAwaySpecι A (originalPencilSparseSection 0) x
    have hB : originalPencilSparseSection 0 ∉ p.asIdeal := by
      have h : p ∈ Set.range (localizationAwaySpecι A (originalPencilSparseSection 0)) := ⟨x,rfl⟩
      rw [range_localizationAwaySpecι] at h
      exact h
    have hg : gamma k ∉ p.asIdeal := hx
    have hr : p ∈ Set.range (toCone k) := by
      rw [cone_range]
      exact fun h => (p.isPrime.mem_or_mem h).elim hB hg
    obtain ⟨z,hz⟩ := hr
    refine ⟨z,(localizationAwaySpecι A (originalPencilSparseSection 0)).isOpenEmbedding.injective ?_⟩
    have he := congrArg (fun f => f z) (toBase_triangle k)
    exact he.trans hz

/-- Identification of the fixed common coefficients with the literal open of
B; no alternative coefficient ring or chosen square root is substituted. -/
def principalOpenIso (k : Fin 4) : Spec (CommRingCat.of (Coefficients k)) ≅
    Spec (CommRingCat.of (Localization.Away (gammaBase k))) :=
  IsOpenImmersion.isoOfRangeEq (toBase k) (localizationAwaySpecι B (gammaBase k))
    ((base_range k).trans (range_localizationAwaySpecι (gammaBase k)).symm)

end OriginalExceptionalCommonPrincipalOpen
end
end E11Paper1
