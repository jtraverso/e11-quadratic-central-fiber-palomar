module

public import E11Paper1.UniversalSectorFanAlgebra

@[expose] public section

/-! Effective scheme gluing of all fifteen ambient charts. Pair and triple
overlaps are full common-face localizations. No dense-open replacement is
used. The six ambient coordinate functions glue simultaneously. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
namespace UniversalSectorFan

theorem localization_range_of_eq (i : Fin 15) (w : Fin 5 → ℕ) (h : A i)
    (hu : IsUnit (embed (rays i) h)) (he : h = monomialDenominator i w) :
    Set.range (kLoc (embed (rays i)) h hu) = Set.range (embed (zeroRays i w)) := by
  subst h
  exact localization_range i w

def input : KGlueInput where
  J := Fin 15
  K := K
  A := A
  φ i := embed (rays i)
  g i j := monomialDenominator i (weight i j)
  φ_inj i := embed_injective _
  g_unit i j := monomialDenominator_unit i (weight i j)
  g_self i := by
    have hw : weight i i = 0 := by
      funext l
      have hr : ray i l ∈ rays i := Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
      simp only [weight, if_pos hr, Pi.zero_apply]
    have hd : denominator i 0 = 0 := by
      apply Subtype.ext
      simp [denominator, separator]
    rw [hw, monomialDenominator, hd]
    simpa only [AddMonoidAlgebra.one_def] using (isUnit_one : IsUnit (1 : A i))
  pair i j := by
    apply SetLike.coe_injective
    change Set.range (kLoc _ _ _) = Set.range (kLoc _ _ _)
    rw [localization_range, localization_range, zeroRays_weight, zeroRays_weight, Finset.inter_comm]
  triple i j k := by
    apply SetLike.coe_injective
    change Set.range (kLoc (embed (rays i))
      (monomialDenominator i (weight i j) * monomialDenominator i (weight i k)) _) =
      Set.range (kLoc (embed (rays j))
        (monomialDenominator j (weight j k) * monomialDenominator j (weight j i)) _)
    rw [localization_range_of_eq i (weight i j + weight i k) _ _ (monomialDenominator_add _ _ _).symm,
      localization_range_of_eq j (weight j k + weight j i) _ _ (monomialDenominator_add _ _ _).symm,
      zeroRays_add, zeroRays_add, zeroRays_weight, zeroRays_weight, zeroRays_weight, zeroRays_weight]
    have he : (rays i ∩ rays j) ∩ (rays i ∩ rays k) =
        (rays j ∩ rays k) ∩ (rays j ∩ rays i) := by
      ext r
      simp only [Finset.mem_inter]
      tauto
    rw [he]

abbrev Ambient : Scheme := input.glued
abbrev chart (c : Fin 15) : Spec (CommRingCat.of (A c)) ⟶ Ambient := input.ι c

instance (c : Fin 15) : IsOpenImmersion (chart c) := input.ι_isOpenImmersion c

theorem chart_cover (z : Ambient) : ∃ c y, chart c y = z := input.ι_jointly_surjective z

theorem intersection_isPullback (c d : Fin 15) :
    IsPullback (input.f c d) (input.t c d ≫ input.f d c) (chart c) (chart d) :=
  input.overlap_isPullback c d

def charMonomial (c : Fin 15) (v : Fin 6) : A c :=
  AddMonoidAlgebra.single ⟨character v, by
    intro r hr
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr
    exact character_nonnegative c v l⟩ 1

theorem embed_character (c : Fin 15) (v : Fin 6) :
    embed (rays c) (charMonomial c v) = AddMonoidAlgebra.single (character v) 1 := embed_single _ _ _

theorem embed_scalar (S : Finset Lattice) (a : ℂ) :
    embed S (algebraMap ℂ (AddMonoidAlgebra ℂ (dualMonoid S)) a) = algebraMap ℂ K a := by
  change embed S (AddMonoidAlgebra.single 0 a) = AddMonoidAlgebra.single 0 a
  rw [embed_single]
  rfl

def ambientAlg (c : Fin 15) : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] A c := MvPolynomial.aeval (charMonomial c)
def ambientHom (c : Fin 15) : MvPolynomial (Fin 6) ℂ →+* A c := (ambientAlg c).toRingHom
def commonAlg : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] K :=
  MvPolynomial.aeval (fun v => AddMonoidAlgebra.single (character v) 1)
def commonHom : MvPolynomial (Fin 6) ℂ →+* K := commonAlg.toRingHom

theorem ambientHom_common (c : Fin 15) : (input.φ c).comp (ambientHom c) = commonHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change embed (rays c) (ambientAlg c (algebraMap ℂ (MvPolynomial (Fin 6) ℂ) a)) =
      commonAlg (algebraMap ℂ (MvPolynomial (Fin 6) ℂ) a)
    rw [(ambientAlg c).commutes, commonAlg.commutes]
    exact embed_scalar (rays c) a
  · intro v
    change embed (rays c) (ambientAlg c (MvPolynomial.X v)) = commonAlg (MvPolynomial.X v)
    rw [ambientAlg, commonAlg, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact embed_character c v

def toAmbient : Ambient ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 6) ℂ)) :=
  input.desc commonHom ambientHom ambientHom_common

@[reassoc]
theorem chart_toAmbient (c : Fin 15) : chart c ≫ toAmbient = Spec.map (CommRingCat.ofHom (ambientHom c)) :=
  input.ι_desc commonHom ambientHom ambientHom_common c

theorem toric_identity (c : Fin 15) :
    charMonomial c 0 * charMonomial c 1 * charMonomial c 2 * charMonomial c 3 =
      charMonomial c 4 ^ 2 * charMonomial c 5 := by
  simp only [charMonomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow,
    one_mul, one_pow]
  apply congrArg (fun m : Cone c => AddMonoidAlgebra.single m (1 : ℂ))
  apply Subtype.ext
  exact character_relation

def originalCoordinates (c : Fin 15) : Fin 4 → A c :=
  ![charMonomial c 0, charMonomial c 1, charMonomial c 2, -charMonomial c 3]

theorem original_identity (c : Fin 15) :
    originalCoordinates c 0 * originalCoordinates c 1 * originalCoordinates c 2 * originalCoordinates c 3 +
      charMonomial c 4 ^ 2 * charMonomial c 5 = 0 := by
  change charMonomial c 0 * charMonomial c 1 * charMonomial c 2 * (-charMonomial c 3) + _ = 0
  have h := toric_identity c
  linear_combination -h

end UniversalSectorFan
end
end E11Paper1
