module

public import E11Paper1.E11ExceptionalGluedFamily
public import E11Paper1.E11LocalSubdivisionParameter

@[expose] public section

namespace E11Paper1

noncomputable section

/-- Dual change from the original cone's local basis to the ambient basis.
It is integral and involutive; no saturation or rational lattice is used. -/
def e11LocalToGlobalCharacter : (Fin 4 → ℤ) ≃+ (Fin 4 → ℤ) where
  toFun m := ![m 0, m 1, m 2, m 0 - m 3]
  invFun m := ![m 0, m 1, m 2, m 0 - m 3]
  left_inv m := by ext k; fin_cases k <;> simp
  right_inv m := by ext k; fin_cases k <;> simp
  map_add' m n := by ext k; fin_cases k <;> simp <;> ring

private theorem fin_four_succ_two : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide

theorem e11LocalToGlobalCharacter_pairing (m : Fin 4 → ℤ) (r : Ray) :
    refinedRayCharacterPairing (e11LocalToGlobalCharacter m) (e11RayMap r) =
      ∑ k : Fin 4, e11RelativeRayCoord r k * m k := by
  cases r <;> norm_num [refinedRayCharacterPairing, e11LocalToGlobalCharacter,
    e11RayMap, refinedRayGlobalLatticeCoord, e11RelativeRayCoord,
    Fin.sum_univ_succ, fin_four_succ_two] <;> ring

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
theorem e11ExceptionalChart_localCell :
    ∀ i : Fin 16, ∀ k : Fin 4,
      e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k =
        e11RayMap ((localCells.get ⟨i.val, by rw [localCells_length]; exact i.isLt⟩) k) := by
  decide

theorem e11ExceptionalChart_rays_local (i : Fin 16) (k : Fin 4) :
    ∃ r : Ray, e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k = e11RayMap r :=
  ⟨_, e11ExceptionalChart_localCell i k⟩

theorem e11ExceptionalCharacter_pairing_nonneg
    (i : Fin 16) (m : E11OriginalLocalDualSemigroup) (k : Fin 4) :
    0 ≤ (e11AffineChartPairingEquiv (e11ExceptionalChartIndex i))
      (e11LocalToGlobalCharacter m.val) k := by
  rw [e11AffineChartPairingEquiv_apply, e11AffineChartMatrix_eq_globalCellMatrix]
  change 0 ≤ refinedRayCharacterPairing (e11LocalToGlobalCharacter m.val)
    (e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k)
  obtain ⟨r, hr⟩ := e11ExceptionalChart_rays_local i k
  rw [hr, e11LocalToGlobalCharacter_pairing]
  exact e11OriginalLocalDual_nonnegative_on_ray m r

def e11ExceptionalCharacterInFace (i : Fin 16) (face : Finset (Fin 4)) :
    E11OriginalLocalDualSemigroup →+ e11AffineChartFaceDualSemigroup
      (e11ExceptionalChartIndex i) face where
  toFun m := ⟨e11LocalToGlobalCharacter m.val, by
    rw [mem_e11AffineChartFaceDualSemigroup_iff_chartMatrix]
    intro k _
    rw [← e11AffineChartPairingEquiv_apply]
    exact e11ExceptionalCharacter_pairing_nonneg i m k⟩
  map_zero' := by apply Subtype.ext; exact map_zero e11LocalToGlobalCharacter
  map_add' m n := by apply Subtype.ext; exact map_add e11LocalToGlobalCharacter m.val n.val

def e11ExceptionalCharacterExponentHom (i : Fin 16) :
    E11OriginalLocalDualSemigroup →+ (Fin 4 →₀ ℕ) where
  toFun m := Finsupp.equivFunOnFinite.symm (fun k =>
    ((e11AffineChartPairingEquiv (e11ExceptionalChartIndex i))
      (e11LocalToGlobalCharacter m.val) k).toNat)
  map_zero' := by ext k; simp
  map_add' m n := by
    ext k
    change ((e11AffineChartPairingEquiv (e11ExceptionalChartIndex i))
      (e11LocalToGlobalCharacter (m.val + n.val)) k).toNat = _
    rw [map_add, map_add]
    exact Int.toNat_add (e11ExceptionalCharacter_pairing_nonneg i m k)
      (e11ExceptionalCharacter_pairing_nonneg i n k)

theorem e11ExceptionalCharacterExponentHom_face
    (i : Fin 16) (face : Finset (Fin 4)) (m : E11OriginalLocalDualSemigroup) :
    (e11AffineChartFaceDualSemigroupEquiv (e11ExceptionalChartIndex i) face).symm
      (finsuppNatToFaceIntegralOrthant face (e11ExceptionalCharacterExponentHom i m)) =
        e11ExceptionalCharacterInFace i face m := by
  apply (e11AffineChartFaceDualSemigroupEquiv (e11ExceptionalChartIndex i) face).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  ext k
  exact Int.toNat_of_nonneg (e11ExceptionalCharacter_pairing_nonneg i m k)

theorem e11ExceptionalCharacterExponentHom_height (i : Fin 16) :
    e11ExceptionalCharacterExponentHom i e11OriginalLocalHeightCharacter =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => 1) := by
  have h : e11LocalToGlobalCharacter e11OriginalLocalHeightCharacter.val =
      e11ExceptionalHeightCharacter := by
    ext k; fin_cases k <;> simp [e11LocalToGlobalCharacter,
      e11OriginalLocalHeightCharacter, e11ExceptionalHeightCharacter]
  ext k
  change ((e11AffineChartPairingEquiv (e11ExceptionalChartIndex i))
    (e11LocalToGlobalCharacter e11OriginalLocalHeightCharacter.val) k).toNat = 1
  rw [h, e11AffineChartPairingEquiv_apply, e11ExceptionalChart_height_pairing]
  rfl

end
end E11Paper1
