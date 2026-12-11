module

public import E11Paper1.OriginalSectorSignedCharacters
public import E11Paper1.UniversalSectorPolynomialCharts

@[expose] public section

/-! One original face character across the fifteen ambient charts. Its
principal opens retain exactly the full original common face. -/

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorFaceOpens
open OriginalSectorFaces OriginalSectorSigned

def outside (i j : Fin 10) : Finset (Fin 4) :=
  Finset.univ.filter fun k => originalPencilCone i.succ k ∉ sectorRays j

def exponent (i j : Fin 10) : UniversalSectorFan.Lattice :=
  ∑ k ∈ outside i j, xCharacter k

theorem x_pair (r : UniversalSectorFan.Lattice) (k : Fin 4) :
    UniversalSectorFan.pair r (xCharacter k) = baseWeights r k := by
  fin_cases k <;> simp [UniversalSectorFan.pair, xCharacter,
    UniversalSectorFan.character, baseWeights, Fin.sum_univ_five]
  ring

theorem exponent_nonnegative (i j : Fin 10) (c : Fin 15) (l : Fin 5) :
    0 ≤ UniversalSectorFan.pair (UniversalSectorFan.ray c l) (exponent i j) := by
  rw [exponent, map_sum]
  apply Finset.sum_nonneg
  intro k _
  rw [x_pair]
  exact baseWeights_nonnegative c l k

def coneExponent (i j : Fin 10) (c : Fin 15) : UniversalSectorFan.Cone c :=
  ⟨exponent i j, by
    intro r hr
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr
    exact exponent_nonnegative i j c l⟩

def element (i j : Fin 10) (c : Fin 15) : UniversalSectorFan.A c :=
  AddMonoidAlgebra.single (coneExponent i j c) 1

theorem element_common (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.embed (UniversalSectorFan.rays c) (element i j c) =
      AddMonoidAlgebra.single (exponent i j) 1 := UniversalSectorFan.embed_single _ _ _

def weight (i j : Fin 10) (c : Fin 15) : Fin 5 → ℕ :=
  UniversalSectorFan.exponentEquiv c (coneExponent i j c)

theorem weight_pair (i j : Fin 10) (c : Fin 15) (l : Fin 5) :
    (weight i j c l : ℤ) = UniversalSectorFan.pair (UniversalSectorFan.ray c l) (exponent i j) :=
  UniversalSectorFan.exponentEquiv_apply c (coneExponent i j c) l

theorem element_denominator (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.monomialDenominator c (weight i j c) = element i j c := by
  have h : UniversalSectorFan.denominator c (weight i j c) = coneExponent i j c := by
    apply Subtype.ext
    apply (UniversalSectorFan.pairingEquiv c).injective
    funext l
    change UniversalSectorFan.pairingEquiv c (UniversalSectorFan.separator c (weight i j c)) l = _
    rw [UniversalSectorFan.pairingEquiv_apply, UniversalSectorFan.separator_pairing,
      UniversalSectorFan.pairingEquiv_apply]
    exact weight_pair i j c l
  rw [UniversalSectorFan.monomialDenominator, h]
  rfl

theorem weight_zero (i j : Fin 10) (c : Fin 15) (l : Fin 5) :
    weight i j c l = 0 ↔ faceWeight i j c l = 0 := by
  have hn : ∀ k ∈ outside i j,
      0 ≤ UniversalSectorFan.pair (UniversalSectorFan.ray c l) (xCharacter k) := by
    intro k _
    rw [x_pair]
    exact baseWeights_nonnegative c l k
  constructor
  · intro hz
    have hs : ∑ k ∈ outside i j,
        UniversalSectorFan.pair (UniversalSectorFan.ray c l) (xCharacter k) = 0 := by
      rw [← map_sum]
      change UniversalSectorFan.pair (UniversalSectorFan.ray c l) (exponent i j) = 0
      rw [← weight_pair, hz]
      rfl
    have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs
    apply (faceWeight_original i j c l).mpr
    intro k hk
    rw [← x_pair]
    exact he k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  · intro hz
    have hs : UniversalSectorFan.pair (UniversalSectorFan.ray c l) (exponent i j) = 0 := by
      rw [exponent, map_sum]
      apply Finset.sum_eq_zero
      intro k hk
      rw [x_pair]
      exact (faceWeight_original i j c l).mp hz k (Finset.mem_filter.mp hk).2
    have h : (weight i j c l : ℤ) = 0 := (weight_pair i j c l).trans hs
    exact_mod_cast h

theorem zeroRays_eq (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.zeroRays c (weight i j c) =
      UniversalSectorFan.zeroRays c (faceWeight i j c) := by
  unfold UniversalSectorFan.zeroRays
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, weight_zero]

end OriginalSectorFaceOpens
end
end E11Paper1
