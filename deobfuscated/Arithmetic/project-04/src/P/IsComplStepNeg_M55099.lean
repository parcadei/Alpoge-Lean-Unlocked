module

public import P.TransformSubmoduleBot_M50951

@[expose] public section

noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R}

theorem is_compl_step_neg {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') {a : ℝ} (ha : x.exists_computable_theta_level {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := exists_orthogonal_filtration_projections h a ha
  rw [← h₁, ← h₂]
  exact int_102.Sub.idempotent_images_complementary he

end Fin_101
end Ari_102
