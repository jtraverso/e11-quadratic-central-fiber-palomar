module

public import E11Paper1.Chart4.BZeroSPOverlapPreimage

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP, SP3: the scheme isomorphism of the WHOLE resolved preimages

`bZeroSPIso : S'.toScheme ≅ P'.toScheme`, where `S' = bZeroSPPreimageS` is the WHOLE preimage of
the quadratic S/P overlap in the EXISTING `BZeroSparseResolved` and `P' = bZeroSPPreimageP` the
WHOLE preimage in the EXISTING `BZeroSecondSlopeResolved`.  It is glued (Mathlib
`Scheme.Cover.glueMorphisms`) from the four explicit affine comparisons `spoE p` over the
all-point four-piece covers.  Agreement on EVERY actual cross intersection of two pieces is
derived (`KGlueInput.pieces_compat`) from the EXISTING glue data of both models (their actual
overlap pullback squares and transitions) and the identities `spoC1`, `spoC2` in the common rings
`K_P[1/h]`, `K_S`, together with the unit conditions `spoUnitsP`, `spoUnitsS`.

No smoothness, surjectivity, normality, separatedness or comparison hypothesis is used.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- The WHOLE preimage `S'` as a scheme. -/
abbrev BZeroSPWholeS : Scheme := bZeroSPPreimageS.toScheme
/-- The WHOLE preimage `P'` as a scheme. -/
abbrev BZeroSPWholeP : Scheme := bZeroSPPreimageP.toScheme

theorem spoPhiS_spoA (p : BZeroSPPiece) : bZeroSpGlueInput.φ (spoS p) (spoA p) = spK 5 :=
  spPhi_spoA p

theorem spoPhiP_spoH (p : BZeroSPPiece) : bZeroSSGlueInput.φ (spoP p) (spoH p) = ssK 4 := by
  show ssPhi (spoP p) (ssX 4) = ssK 4
  rw [ssPhi_X]; rfl

/-! ## Agreement on the cross intersections -/

/-- **Agreement of the S-pieces mapped to `P`**, on every cone over two pieces. -/
theorem bZeroSP_hgS {Y : Scheme} (p q : BZeroSPPiece) (a : Y ⟶ Spec (CommRingCat.of (SPOS p)))
    (b : Y ⟶ Spec (CommRingCat.of (SPOS q))) (h : a ≫ bZeroSPjS p = b ≫ bZeroSPjS q) :
    a ≫ Spec.map (CommRingCat.ofHom (spoF p).toRingHom) ≫ bZeroSSι (spoP p) =
      b ≫ Spec.map (CommRingCat.ofHom (spoF q).toRingHom) ≫ bZeroSSι (spoP q) := by
  rw [← bZeroSSFullIso_ι, ← bZeroSSFullIso_ι]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  exact bZeroSpGlueInput.pieces_compat spoS spoA (spK 5) spoPhiS_spoA bZeroSSGlueInput
    (RingHom.id _) spK5_isUnit (fun i => spPhi_injective (spoS i)) spoThetaPS spoP
    (fun i => (spoF i).toRingHom)
    (fun i => by
      refine Eq.trans ?_ (spoC2 i)
      congr 1)
    spoUnitsS p q a b h

/-- **Agreement of the P-pieces mapped to `S`**, on every cone over two pieces. -/
theorem bZeroSP_hgP {Y : Scheme} (p q : BZeroSPPiece) (a : Y ⟶ Spec (CommRingCat.of (SPOP p)))
    (b : Y ⟶ Spec (CommRingCat.of (SPOP q))) (h : a ≫ bZeroSPjP p = b ≫ bZeroSPjP q) :
    a ≫ Spec.map (CommRingCat.ofHom (spoG p).toRingHom) ≫ bZeroSpι (spoS p) =
      b ≫ Spec.map (CommRingCat.ofHom (spoG q).toRingHom) ≫ bZeroSpι (spoS q) := by
  rw [bZeroSPjP_eq_piece, bZeroSPjP_eq_piece] at h
  have hpieces : a ≫ bZeroSSGlueInput.piece spoP spoH p =
      b ≫ bZeroSSGlueInput.piece spoP spoH q :=
    (cancel_mono bZeroSSFullIso.hom).mp
      ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm))
  exact bZeroSSGlueInput.pieces_compat spoP spoH (ssK 4) spoPhiP_spoH bZeroSpGlueInput
    spoEpsP (show IsUnit (spoEpsP (ssK 4)) from IsLocalization.Away.algebraMap_isUnit _)
    spoEpsP_phi_injective spoThetaSP spoS
    (fun i => (spoG i).toRingHom)
    (fun i => by
      refine Eq.trans ?_ (spoC1 i)
      congr 1)
    spoUnitsP p q a b hpieces

/-! ## The two comparison morphisms -/

theorem spoE_comp (p : BZeroSPPiece) :
    Spec.map (CommRingCat.ofHom (spoE p).toAlgHom.toRingHom) ≫ bZeroSPjP p =
      Spec.map (CommRingCat.ofHom (spoF p).toRingHom) ≫ bZeroSSι (spoP p) := by
  rw [bZeroSPjP, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  exact RingHom.ext fun x => spoE_algebraMap p x

theorem spoE_symm_comp (p : BZeroSPPiece) :
    Spec.map (CommRingCat.ofHom (spoE p).symm.toAlgHom.toRingHom) ≫ bZeroSPjS p =
      Spec.map (CommRingCat.ofHom (spoG p).toRingHom) ≫ bZeroSpι (spoS p) := by
  rw [bZeroSPjS, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  exact RingHom.ext fun x => spoE_symm_algebraMap p x

/-- The S-piece maps into `P'`. -/
def bZeroSPgS (p : BZeroSPPiece) : Spec (CommRingCat.of (SPOS p)) ⟶ BZeroSPWholeP :=
  Spec.map (CommRingCat.ofHom (spoE p).toAlgHom.toRingHom) ≫
    opensLift bZeroSPPreimageP (bZeroSPjP p) (bZeroSPjP_sub p)

/-- The P-piece maps into `S'`. -/
def bZeroSPgP (p : BZeroSPPiece) : Spec (CommRingCat.of (SPOP p)) ⟶ BZeroSPWholeS :=
  Spec.map (CommRingCat.ofHom (spoE p).symm.toAlgHom.toRingHom) ≫
    opensLift bZeroSPPreimageS (bZeroSPjS p) (bZeroSPjS_sub p)

theorem bZeroSPgS_compat {Y : Scheme} (p q : BZeroSPPiece) (a : Y ⟶ Spec (CommRingCat.of (SPOS p)))
    (b : Y ⟶ Spec (CommRingCat.of (SPOS q))) (h : a ≫ bZeroSPjS p = b ≫ bZeroSPjS q) :
    a ≫ bZeroSPgS p = b ≫ bZeroSPgS q := by
  rw [← cancel_mono bZeroSPPreimageP.ι]
  simp only [bZeroSPgS, Category.assoc, opensLift_ι]
  rw [spoE_comp, spoE_comp]
  exact bZeroSP_hgS p q a b h

theorem bZeroSPgP_compat {Y : Scheme} (p q : BZeroSPPiece) (a : Y ⟶ Spec (CommRingCat.of (SPOP p)))
    (b : Y ⟶ Spec (CommRingCat.of (SPOP q))) (h : a ≫ bZeroSPjP p = b ≫ bZeroSPjP q) :
    a ≫ bZeroSPgP p = b ≫ bZeroSPgP q := by
  rw [← cancel_mono bZeroSPPreimageS.ι]
  simp only [bZeroSPgP, Category.assoc, opensLift_ι]
  rw [spoE_symm_comp, spoE_symm_comp]
  exact bZeroSP_hgP p q a b h

/-- **`S' ⟶ P'`**, glued from the four `spoE p`. -/
def bZeroSPToP : BZeroSPWholeS ⟶ BZeroSPWholeP :=
  pieceGlue bZeroSPPreimageS bZeroSPjS bZeroSPjS_sub bZeroSPPreimageS_cover bZeroSPgS
    (fun p q a b h => bZeroSPgS_compat p q a b h)

/-- **`P' ⟶ S'`**, glued from the four `(spoE p)⁻¹`. -/
def bZeroSPToS : BZeroSPWholeP ⟶ BZeroSPWholeS :=
  pieceGlue bZeroSPPreimageP bZeroSPjP bZeroSPjP_sub bZeroSPPreimageP_cover bZeroSPgP
    (fun p q a b h => bZeroSPgP_compat p q a b h)

@[reassoc]
theorem bZeroSPToP_piece (p : BZeroSPPiece) :
    opensLift bZeroSPPreimageS (bZeroSPjS p) (bZeroSPjS_sub p) ≫ bZeroSPToP = bZeroSPgS p :=
  pieceMap_pieceGlue _ _ _ _ _ _ p

@[reassoc]
theorem bZeroSPToS_piece (p : BZeroSPPiece) :
    opensLift bZeroSPPreimageP (bZeroSPjP p) (bZeroSPjP_sub p) ≫ bZeroSPToS = bZeroSPgP p :=
  pieceMap_pieceGlue _ _ _ _ _ _ p

theorem bZeroSPWholeS_hom_ext {T : Scheme} (a b : BZeroSPWholeS ⟶ T)
    (e : ∀ p, opensLift bZeroSPPreimageS (bZeroSPjS p) (bZeroSPjS_sub p) ≫ a =
      opensLift bZeroSPPreimageS (bZeroSPjS p) (bZeroSPjS_sub p) ≫ b) : a = b :=
  pieceGlue_hom_ext bZeroSPPreimageS bZeroSPjS bZeroSPjS_sub bZeroSPPreimageS_cover a b e

theorem bZeroSPWholeP_hom_ext {T : Scheme} (a b : BZeroSPWholeP ⟶ T)
    (e : ∀ p, opensLift bZeroSPPreimageP (bZeroSPjP p) (bZeroSPjP_sub p) ≫ a =
      opensLift bZeroSPPreimageP (bZeroSPjP p) (bZeroSPjP_sub p) ≫ b) : a = b :=
  pieceGlue_hom_ext bZeroSPPreimageP bZeroSPjP bZeroSPjP_sub bZeroSPPreimageP_cover a b e

theorem spec_algEquiv_comp_symm {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) :
    Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

theorem spec_algEquiv_symm_comp {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) :
    Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

/-- **SP3: the unconditional scheme isomorphism between the WHOLE resolved preimages.** -/
def bZeroSPIso : BZeroSPWholeS ≅ BZeroSPWholeP where
  hom := bZeroSPToP
  inv := bZeroSPToS
  hom_inv_id := bZeroSPWholeS_hom_ext _ _ fun p => by
    rw [bZeroSPToP_piece_assoc, bZeroSPgS, Category.assoc, bZeroSPToS_piece, bZeroSPgP,
      ← Category.assoc, spec_algEquiv_comp_symm, Category.id_comp, Category.comp_id]
  inv_hom_id := bZeroSPWholeP_hom_ext _ _ fun p => by
    rw [bZeroSPToS_piece_assoc, bZeroSPgP, Category.assoc, bZeroSPToP_piece, bZeroSPgS,
      ← Category.assoc, spec_algEquiv_symm_comp, Category.id_comp, Category.comp_id]

@[reassoc]
theorem bZeroSPIso_piece (p : BZeroSPPiece) :
    opensLift bZeroSPPreimageS (bZeroSPjS p) (bZeroSPjS_sub p) ≫ bZeroSPIso.hom =
      bZeroSPgS p := bZeroSPToP_piece p

@[reassoc]
theorem bZeroSPIso_inv_piece (p : BZeroSPPiece) :
    opensLift bZeroSPPreimageP (bZeroSPjP p) (bZeroSPjP_sub p) ≫ bZeroSPIso.inv =
      bZeroSPgP p := bZeroSPToS_piece p

end
end E11Paper1.Chart4
