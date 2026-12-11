module

public import E11Paper1.UniversalSectorFanData
public import E11Paper1.AddSemigroupFaceLocalization
public import E11Paper1.KEmbeddingGlueData

@[expose] public section

/-! Whole-face localizations of the universal fifteen-cone atlas. Weighted
separators handle pair and triple overlaps uniformly. All range statements
refer to intrinsic dual monoids of the FULL common ray sets. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
namespace UniversalSectorFan

def dualMonoid (S : Finset Lattice) : AddSubmonoid Lattice where
  carrier := {m | ∀ r ∈ S, 0 ≤ pair r m}
  zero_mem' := by simp
  add_mem' := by intro m n hm hn r hr; rw [map_add]; exact add_nonneg (hm r hr) (hn r hr)

abbrev Cone (i : Fin 15) := dualMonoid (rays i)
abbrev A (i : Fin 15) := AddMonoidAlgebra ℂ (Cone i)
abbrev K := AddMonoidAlgebra ℂ Lattice

def embed (S : Finset Lattice) : AddMonoidAlgebra ℂ (dualMonoid S) →+* K :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (dualMonoid S).subtype

theorem embed_single (S : Finset Lattice) (m : dualMonoid S) (a : ℂ) :
    embed S (AddMonoidAlgebra.single m a) = AddMonoidAlgebra.single m.val a :=
  AddMonoidAlgebra.mapDomain_single

theorem embed_injective (S : Finset Lattice) : Function.Injective (embed S) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro m n h
  exact Subtype.ext h

def separator (i : Fin 15) (w : Fin 5 → ℕ) : Lattice := ∑ l : Fin 5, w l • dual i l

theorem separator_pairing (i : Fin 15) (w : Fin 5 → ℕ) (l : Fin 5) :
    pair (ray i l) (separator i w) = w l := by
  rw [separator, map_sum]
  simp only [map_nsmul, dual_pairing]
  simp

def zeroRays (i : Fin 15) (w : Fin 5 → ℕ) : Finset Lattice :=
  (Finset.univ.filter fun l => w l = 0).image (ray i)

def denominator (i : Fin 15) (w : Fin 5 → ℕ) : Cone i :=
  ⟨separator i w, by
    rintro r hr
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr
    rw [separator_pairing]
    exact Int.natCast_nonneg _⟩

def clearingBound (i : Fin 15) (m : Lattice) : ℕ :=
  ∑ l : Fin 5, Int.natAbs (pair (ray i l) m)

theorem clearingBound_bounds (i : Fin 15) (m : Lattice) (l : Fin 5) :
    -pair (ray i l) m ≤ (clearingBound i m : ℤ) := by
  have hn : Int.natAbs (pair (ray i l) m) ≤ clearingBound i m :=
    Finset.single_le_sum (f := fun j => Int.natAbs (pair (ray i j) m))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  calc
    -pair (ray i l) m ≤ |pair (ray i l) m| := neg_le_abs _
    _ = (Int.natAbs (pair (ray i l) m) : ℤ) := (Int.natCast_natAbs _).symm
    _ ≤ (clearingBound i m : ℤ) := by exact_mod_cast hn

def faceData (i : Fin 15) (w : Fin 5 → ℕ) :
    AddSemigroupLocalizationData (Cone i) (dualMonoid (zeroRays i w)) where
  inclusion := by
    intro m hm r hr
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr
    exact hm _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
  denominator := denominator i w
  negative_mem := by
    rintro r hr
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hr
    have hw := (Finset.mem_filter.mp hl).2
    change 0 ≤ pair (ray i l) (-separator i w)
    rw [map_neg, separator_pairing, hw]
    simp
  clearing := by
    intro m
    refine ⟨clearingBound i m.val, ?_⟩
    intro r hr
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr
    change 0 ≤ pair (ray i l) (m.val + clearingBound i m.val • separator i w)
    rw [map_add, map_nsmul, separator_pairing]
    by_cases hw : w l = 0
    · simp only [hw, Nat.cast_zero, nsmul_zero, add_zero]
      exact m.property _ (Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
    · have hw' : 1 ≤ (w l : ℤ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hw)
      have hb := clearingBound_bounds i m.val l
      have hn := Int.natCast_nonneg (clearingBound i m.val)
      simp only [nsmul_eq_mul]
      nlinarith [mul_nonneg hn (sub_nonneg.mpr hw')]

def monomialDenominator (i : Fin 15) (w : Fin 5 → ℕ) : A i :=
  AddMonoidAlgebra.single (denominator i w) 1

theorem faceMap_single (i : Fin 15) (w : Fin 5 → ℕ) (m : Cone i) (a : ℂ) :
    addSemigroupFaceMap ℂ (faceData i w) (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single (addSemigroupInclusion (faceData i w) m) a :=
  AddMonoidAlgebra.mapDomain_single

theorem faceMap_embed (i : Fin 15) (w : Fin 5 → ℕ) :
    (embed (zeroRays i w)).comp (addSemigroupFaceMap ℂ (faceData i w)) = embed (rays i) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro a
    change embed _ (addSemigroupFaceMap ℂ (faceData i w) (AddMonoidAlgebra.single 0 a)) =
      embed _ (AddMonoidAlgebra.single 0 a)
    simp only [faceMap_single, embed_single]
    rfl
  · intro m
    change embed _ (addSemigroupFaceMap ℂ (faceData i w) (AddMonoidAlgebra.single m 1)) =
      embed _ (AddMonoidAlgebra.single m 1)
    simp only [faceMap_single, embed_single]
    rfl

theorem monomialDenominator_unit (i : Fin 15) (w : Fin 5 → ℕ) :
    IsUnit (embed (rays i) (monomialDenominator i w)) := by
  let u : Kˣ :=
    { val := AddMonoidAlgebra.single (separator i w) 1
      inv := AddMonoidAlgebra.single (-separator i w) 1
      val_inv := by rw [AddMonoidAlgebra.single_mul_single]; simp [AddMonoidAlgebra.one_def]
      inv_val := by rw [AddMonoidAlgebra.single_mul_single]; simp [AddMonoidAlgebra.one_def] }
  rw [monomialDenominator, embed_single]
  change IsUnit (u : K)
  exact u.isUnit

def faceEquiv (i : Fin 15) (w : Fin 5 → ℕ) :
    Localization.Away (monomialDenominator i w) ≃+*
      AddMonoidAlgebra ℂ (dualMonoid (zeroRays i w)) :=
  addSemigroupFaceLocalizationEquiv ℂ (faceData i w)

theorem faceEquiv_comp (i : Fin 15) (w : Fin 5 → ℕ) :
    (faceEquiv i w).toRingHom.comp (algebraMap (A i) _) = addSemigroupFaceMap ℂ (faceData i w) :=
  addSemigroupFaceLocalizationEquiv_comp ℂ (faceData i w)

theorem localization_embed (i : Fin 15) (w : Fin 5 → ℕ) :
    kLoc (embed (rays i)) (monomialDenominator i w) (monomialDenominator_unit i w) =
      (embed (zeroRays i w)).comp (faceEquiv i w).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (monomialDenominator i w))
  apply RingHom.ext
  intro a
  change kLoc (embed (rays i)) (monomialDenominator i w) (monomialDenominator_unit i w)
    (algebraMap (A i) _ a) = embed _ (faceEquiv i w (algebraMap (A i) _ a))
  rw [kLoc_algebraMap]
  have he : faceEquiv i w (algebraMap (A i) _ a) = addSemigroupFaceMap ℂ (faceData i w) a :=
    RingHom.congr_fun (faceEquiv_comp i w) a
  rw [he]
  exact (RingHom.congr_fun (faceMap_embed i w) a).symm

theorem localization_range (i : Fin 15) (w : Fin 5 → ℕ) :
    Set.range (kLoc (embed (rays i)) (monomialDenominator i w) (monomialDenominator_unit i w)) =
      Set.range (embed (zeroRays i w)) := by
  rw [localization_embed]
  ext z
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨faceEquiv i w a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(faceEquiv i w).symm a, by simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.apply_symm_apply]⟩

def weight (i j : Fin 15) (l : Fin 5) : ℕ := if ray i l ∈ rays j then 0 else 1

theorem weight_eq_zero (i j : Fin 15) (l : Fin 5) : weight i j l = 0 ↔ ray i l ∈ rays j := by
  classical
  simp [weight]

theorem zeroRays_weight (i j : Fin 15) : zeroRays i (weight i j) = rays i ∩ rays j := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
      (weight_eq_zero i j l).mp (Finset.mem_filter.mp hl).2⟩
  · intro hr
    obtain ⟨hl, hj⟩ := Finset.mem_inter.mp hr
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (weight_eq_zero i j l).mpr hj⟩, rfl⟩

theorem zeroRays_add (i : Fin 15) (w v : Fin 5 → ℕ) :
    zeroRays i (w + v) = zeroRays i w ∩ zeroRays i v := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hr
    have hz : w l = 0 ∧ v l = 0 := Nat.add_eq_zero_iff.mp (Finset.mem_filter.mp hl).2
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩, rfl⟩,
       Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩, rfl⟩⟩
  · intro hr
    obtain ⟨hw, hv⟩ := Finset.mem_inter.mp hr
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hv
    have hkl := ray_injective i he
    subst k
    exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.add_eq_zero_iff.mpr ⟨(Finset.mem_filter.mp hl).2, (Finset.mem_filter.mp hk).2⟩⟩, rfl⟩

theorem denominator_add (i : Fin 15) (w v : Fin 5 → ℕ) :
    denominator i (w + v) = denominator i w + denominator i v := by
  apply Subtype.ext
  change separator i (w + v) = separator i w + separator i v
  simp only [separator, Pi.add_apply, add_nsmul, Finset.sum_add_distrib]

theorem monomialDenominator_add (i : Fin 15) (w v : Fin 5 → ℕ) :
    monomialDenominator i (w + v) = monomialDenominator i w * monomialDenominator i v := by
  simp only [monomialDenominator, AddMonoidAlgebra.single_mul_single, one_mul, denominator_add]

end UniversalSectorFan
end
end E11Paper1
