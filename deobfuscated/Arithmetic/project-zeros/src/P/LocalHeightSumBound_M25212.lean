module

public import P.IsIntegralOfPrimeLocalTests_M70436

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit
open Ari_102 Ari_102.MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem local_height_sum_bound (x x' z : X) : |matrix_family_bilinear_form x z - matrix_family_bilinear_form x' z| ≤ dist x x' * (isi_100 x + isi_100 x' + isi_100 z) := by
  have ha : 0 ≤ dist x 0 := dist_nonneg
  have hb : 0 ≤ dist x' 0 := dist_nonneg
  have hd : 0 ≤ dist x x' := dist_nonneg
  have he : dist x z ≤ dist x 0 + dist z 0 := (dist_triangle x 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have hf : dist x' z ≤ dist x' 0 + dist z 0 := (dist_triangle x' 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have shifted_commutator_sandwich_eq_zero : |dist x 0 ^ 2 - dist x' 0 ^ 2| ≤ dist x x' * (dist x 0 + dist x' 0) := by
    rw [show dist x 0 ^ 2 - dist x' 0 ^ 2 = (dist x 0 - dist x' 0) * (dist x 0 + dist x' 0) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' 0) (add_nonneg ha hb)
  have mul_106 : |dist x z ^ 2 - dist x' z ^ 2| ≤ dist x x' * (dist x z + dist x' z) := by
    rw [show dist x z ^ 2 - dist x' z ^ 2 = (dist x z - dist x' z) * (dist x z + dist x' z) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' z) (add_nonneg dist_nonneg dist_nonneg)
  have hsplit : matrix_family_bilinear_form x z - matrix_family_bilinear_form x' z = ((dist x 0 ^ 2 - dist x' 0 ^ 2) - (dist x z ^ 2 - dist x' z ^ 2)) / 2 := by
    simp only [matrix_family_bilinear_form, isi_100]; ring
  obtain ⟨h_arg_1157, h_arg_3683⟩ := abs_le.mp shifted_commutator_sandwich_eq_zero
  obtain ⟨h_arg_14576, h_arg_7407⟩ := abs_le.mp mul_106
  have m1 := mul_le_mul_of_nonneg_left he hd
  have dot_product_singleton_words := mul_le_mul_of_nonneg_left hf hd
  rw [hsplit, abs_le]
  simp only [isi_100]
  constructor <;> nlinarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit

end
