module

public import E11Paper1.QuadraticAffineEffectiveDescent

@[expose] public section

namespace E11Paper1

noncomputable section

variable {A C D : Type} [CommRing A] [CommRing C] [CommRing D]

/-- Equivariant ring maps restrict to actual maps of fixed subrings. -/
def quadraticFixedSubringMap (δ : A ≃+* A) (ε : C ≃+* C)
    (f : A →+* C) (hf : ∀ a, ε (f a) = f (δ a)) :
    quadraticFixedSubring δ →+* quadraticFixedSubring ε :=
  (f.comp (quadraticFixedSubring δ).subtype).codRestrict _ (fun a => by
    change ε (f (a : A)) = f (a : A)
    rw [hf, (mem_quadraticFixedSubring δ _).mp a.property])

@[simp] theorem quadraticFixedSubringMap_apply (δ : A ≃+* A) (ε : C ≃+* C)
    (f : A →+* C) (hf : ∀ a, ε (f a) = f (δ a)) (a : quadraticFixedSubring δ) :
    (quadraticFixedSubringMap δ ε f hf a : C) = f (a : A) := rfl

theorem quadraticFixedSubringMap_id (δ : A ≃+* A) :
    quadraticFixedSubringMap δ δ (RingHom.id A) (fun _ => rfl) = RingHom.id _ := by
  apply RingHom.ext
  intro a
  rfl

theorem quadraticFixedSubringMap_comp (δ : A ≃+* A) (ε : C ≃+* C) (η : D ≃+* D)
    (f : A →+* C) (g : C →+* D)
    (hf : ∀ a, ε (f a) = f (δ a)) (hg : ∀ c, η (g c) = g (ε c)) :
    quadraticFixedSubringMap δ η (g.comp f) (fun a => by simp [hg, hf]) =
      (quadraticFixedSubringMap ε η g hg).comp (quadraticFixedSubringMap δ ε f hf) := by
  apply RingHom.ext
  intro a
  rfl

/-- The reconstruction is natural for equivariant morphisms preserving the
chosen cover root. This is the affine compatibility needed before gluing. -/
theorem quadraticFixedReconstructionHom_natural (δ : A ≃+* A) (ε : C ≃+* C)
    (f : A →+* C) (hf : ∀ a, ε (f a) = f (δ a))
    (w : Aˣ) (v : Cˣ) (hv : f (w : A) = (v : C))
    (q : quadraticFixedSubring δ) (hq : (w : A) ^ 2 = (q : A)) :
    f.comp (quadraticFixedReconstructionHom δ w q hq) =
      (quadraticFixedReconstructionHom ε v (quadraticFixedSubringMap δ ε f hf q)
        (by change (v : C) ^ 2 = f (q : A); rw [← hv, ← map_pow, hq])).comp
          (quadraticEquationBaseChangeHom (quadraticFixedSubringMap δ ε f hf) q) := by
  have hvc : (v : C) ^ 2 = (quadraticFixedSubringMap δ ε f hf q : C) := by
    change (v : C) ^ 2 = f (q : A)
    rw [← hv, ← map_pow, hq]
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change f (quadraticFixedReconstructionHom δ w q hq (AdjoinRoot.of _ a)) =
      quadraticFixedReconstructionHom ε v (quadraticFixedSubringMap δ ε f hf q) hvc
        (quadraticEquationBaseChangeHom (quadraticFixedSubringMap δ ε f hf) q (AdjoinRoot.of _ a))
    rw [quadraticFixedReconstructionHom_of, quadraticEquationBaseChangeHom_of,
      quadraticFixedReconstructionHom_of]
    rfl
  · change f (quadraticFixedReconstructionHom δ w q hq (AdjoinRoot.root _)) =
      quadraticFixedReconstructionHom ε v (quadraticFixedSubringMap δ ε f hf q) hvc
        (quadraticEquationBaseChangeHom (quadraticFixedSubringMap δ ε f hf) q (AdjoinRoot.root _))
    rw [quadraticFixedReconstructionHom_root, quadraticEquationBaseChangeHom_root,
      quadraticFixedReconstructionHom_root]
    exact hv

/-- A map out of an affine chart is determined by its descended coefficients
and by the image of the cover root. No abstract faithfulness is assumed. -/
theorem quadraticFixedRing_hom_ext (δ : A ≃+* A) (hδ : Function.Involutive δ)
    (w : Aˣ) (hw : δ (w : A) = -(w : A)) [Invertible (2 : A)]
    (f g : A →+* C)
    (hfixed : f.comp (quadraticFixedSubring δ).subtype =
      g.comp (quadraticFixedSubring δ).subtype)
    (hroot : f (w : A) = g (w : A)) : f = g := by
  apply RingHom.ext
  intro a
  have he := RingHom.congr_fun hfixed (quadraticFixedEven δ hδ a)
  have ho := RingHom.congr_fun hfixed (quadraticFixedOdd δ hδ w hw a)
  change f (quadraticFixedEven δ hδ a : A) = g (quadraticFixedEven δ hδ a : A) at he
  change f (quadraticFixedOdd δ hδ w hw a : A) = g (quadraticFixedOdd δ hδ w hw a : A) at ho
  calc
    f a = f (quadraticFixedEven δ hδ a : A) +
        f (quadraticFixedOdd δ hδ w hw a : A) * f (w : A) := by
      rw [← map_mul, ← map_add, quadraticFixed_decompose]
    _ = g a := by
      rw [he, ho, hroot, ← map_mul, ← map_add, quadraticFixed_decompose]

end
end E11Paper1
