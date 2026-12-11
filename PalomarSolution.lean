module

public import PalomarGeometry
public import PalomarGerm

@[expose] public section

namespace E11Palomar

/-- The witnesses are taken from the same constructed global pencil. -/
theorem quadratic_model_and_pointed_germ :
    ∃ Y : Pencil, Nonempty (QuadraticModel Y × PointedGerm Y) :=
  ⟨originalPencil, ⟨quadraticModel, pointedGerm⟩⟩

#print axioms quadratic_model_and_pointed_germ

end E11Palomar
