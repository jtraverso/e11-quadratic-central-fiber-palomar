module

public import E11Paper1.OriginalSectorWholeAmbientComparisons

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 30000

namespace OriginalSectorTripleFaceMaps
open OriginalSectorFaces OriginalSectorFaceRings OriginalSectorSigned OriginalSectorCartier
open OriginalSectorFaceChartMaps OriginalSectorFaceRestrictions

def chartHom (i : Fin 10) (c : Fin 15) (f : Finset RayCode) (h : f ⊆ chartCodes i c) :
    UniversalSectorFan.A c →+* FaceRing f :=
  (iso i c f h).toRingHom.comp (algebraMap (UniversalSectorFan.A c) _)

def chartMap (i : Fin 10) (c : Fin 15) (f : Finset RayCode) (h : f ⊆ chartCodes i c) :=
  Spec.map (CommRingCat.ofHom (chartHom i c f h)) ≫ UniversalSectorFan.chart c

def inclusion {f g : Finset RayCode} (h : f ⊆ g) :
    UniversalSectorFan.dualMonoid (globalRays g) →+ UniversalSectorFan.dualMonoid (globalRays f) where
  toFun m := ⟨m.val, fun r hr => m.property r (Finset.image_subset_image h hr)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def restrict {f g : Finset RayCode} (h : f ⊆ g) : FaceRing g →+* FaceRing f :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (inclusion h)

theorem restrict_embed {f g : Finset RayCode} (h : f ⊆ g) :
    (UniversalSectorFan.embed (globalRays f)).comp (restrict h) = UniversalSectorFan.embed (globalRays g) := by
  unfold UniversalSectorFan.embed restrict
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

def pieceHom (i j : Fin 10) (c : Fin 15) (f : Finset RayCode) (h : f ⊆ restrictedCodes i j c) :
    Piece i j c →+* FaceRing f :=
  (restrict h).comp (OriginalSectorWeightedFaces.actualIso i j c).toRingHom

theorem pieceHom_embed (i j : Fin 10) (c : Fin 15) (f : Finset RayCode) (h : f ⊆ restrictedCodes i j c) :
    (UniversalSectorFan.embed (globalRays f)).comp (pieceHom i j c f h) = embedding i j c := by
  rw [pieceHom, ← RingHom.comp_assoc, restrict_embed]
  rfl

theorem pieceHom_source (i j : Fin 10) (c : Fin 15) (f : Finset RayCode) (h : f ⊆ restrictedCodes i j c) :
    (pieceHom i j c f h).comp (algebraMap (UniversalSectorFan.A c) (Piece i j c)) =
      chartHom i c f (h.trans (OriginalSectorWeightedFaces.restricted_subset i j c)) := by
  apply RingHom.ext
  intro a
  apply UniversalSectorFan.embed_injective (globalRays f)
  have he := congrArg (fun m => m.comp (algebraMap (UniversalSectorFan.A c) (Piece i j c)))
    (pieceHom_embed i j c f h)

  rw [RingHom.comp_assoc, embedding_base, ← embedding_comp i c f (h.trans (OriginalSectorWeightedFaces.restricted_subset i j c))] at he
  exact RingHom.congr_fun he a

theorem pieceHom_target (i j : Fin 10) (c : Fin 15) (f : Finset RayCode) (h : f ⊆ restrictedCodes i j c) :
    (pieceHom i j c f h).comp (beta i j c) =
      chartHom j (matchingChart i j c) f (h.trans (target_subset i j c)) := by
  apply RingHom.ext
  intro a
  apply UniversalSectorFan.embed_injective (globalRays f)
  have he := congrArg (fun m => m.comp (beta i j c)) (pieceHom_embed i j c f h)

  rw [RingHom.comp_assoc, beta_global,
    ← embedding_comp j (matchingChart i j c) f (h.trans (target_subset i j c))] at he
  exact RingHom.congr_fun he a

theorem overlap_unit (i : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hc : f ⊆ chartCodes i c) (hd : f ⊆ chartCodes i d) :
    IsUnit (chartHom i c f hc (UniversalSectorFan.input.g c d)) := by
  let m := UniversalSectorFan.separator c (UniversalSectorFan.weight c d)
  apply isUnit_of_embed_single f _ ((characterEquiv i).symm m) ((-1 : ℂˣ) ^ m 4)
    (separator_zero i c d f hc hd)
  have he := RingHom.congr_fun (embedding_comp i c f hc) (UniversalSectorFan.input.g c d)
  change UniversalSectorFan.embed (globalRays f) (chartHom i c f hc (UniversalSectorFan.input.g c d)) =
    toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c) (UniversalSectorFan.input.g c d)) at he
  rw [he]
  change toGlobal i (UniversalSectorFan.embed _ (AddMonoidAlgebra.single (UniversalSectorFan.denominator c _) 1)) = _
  rw [UniversalSectorFan.embed_single, toGlobal_single, one_mul]
  rfl

theorem chart_independent (i : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hc : f ⊆ chartCodes i c) (hd : f ⊆ chartCodes i d) :
    chartMap i c f hc = chartMap i d f hd :=
  UniversalSectorFan.input.spec_ι_eq_of_K (UniversalSectorFan.embed (globalRays f))
    (UniversalSectorFan.embed_injective _) (toGlobal i).toRingHom
    (chartHom i c f hc) (chartHom i d f hd) (embedding_comp i c f hc) (embedding_comp i d f hd)
    (overlap_unit i c d f hc hd)

def toPair (i j : Fin 10) (c : Fin 15) (f : Finset RayCode) (h : f ⊆ restrictedCodes i j c) :=
  Spec.map (CommRingCat.ofHom (pieceHom i j c f h)) ≫
    opensLift (OriginalSectorWholeAmbient.W i j) (OriginalSectorWholeAmbient.piece i j c)
      (OriginalSectorWholeAmbient.piece_range i j c)

@[reassoc] theorem toPair_source (i j : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (h : f ⊆ restrictedCodes i j c) :
    toPair i j c f h ≫ (OriginalSectorWholeAmbient.W i j).ι =
      chartMap i c f (h.trans (OriginalSectorWeightedFaces.restricted_subset i j c)) := by
  rw [toPair, Category.assoc, opensLift_ι]
  change Spec.map (CommRingCat.ofHom (pieceHom i j c f h)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (UniversalSectorFan.A c) (Piece i j c))) ≫
      UniversalSectorFan.chart c = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, pieceHom_source]
  rfl

@[reassoc] theorem toPair_target (i j : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (h : f ⊆ restrictedCodes i j c) :
    toPair i j c f h ≫ OriginalSectorWholeAmbient.homRaw i j =
      chartMap j (matchingChart i j c) f (h.trans (target_subset i j c)) := by
  rw [toPair, Category.assoc, OriginalSectorWholeAmbient.homRaw_piece, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, pieceHom_target]
  rfl

/-- Equality of the direct and composed ambient comparisons on each whole
common face. The middle map lands in the actual pair open. -/
theorem triple_face (i j k : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hij : f ⊆ restrictedCodes i j c) (hik : f ⊆ restrictedCodes i k c)
    (hjk : f ⊆ restrictedCodes j k (matchingChart i j c)) :
    (toPair i j c f hij ≫ OriginalSectorWholeAmbient.homRaw i j =
      toPair j k (matchingChart i j c) f hjk ≫ (OriginalSectorWholeAmbient.W j k).ι) ∧
    (toPair j k (matchingChart i j c) f hjk ≫ OriginalSectorWholeAmbient.homRaw j k =
      toPair i k c f hik ≫ OriginalSectorWholeAmbient.homRaw i k) := by
  constructor
  · rw [toPair_target, toPair_source]
  · rw [toPair_target, toPair_target]
    exact chart_independent k _ _ f _ _

end OriginalSectorTripleFaceMaps
end
end E11Paper1
