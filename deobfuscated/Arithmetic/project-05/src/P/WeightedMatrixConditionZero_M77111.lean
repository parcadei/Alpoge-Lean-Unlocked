module

public import P.IntegralBlockFormInjective_M84051
public import P.ExistsBoundedIndexSpanningFamily_M49599

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeSet
open MetricCone Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem interpolant_at_infinity (x y z : M.F) : exi_200 p x y z = perfect_field_interpolant p (integral_block_form K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (integral_block_form K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, integral_block_form]
  rw [exi_200, perfect_field_interpolant, nodes]
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ wed_100)
  rw [integral_block_form_injective.extend_apply]
  fin_cases i <;> simp [integral_block_form]

theorem cone_norm_eq (hM : M.paired_integrals_eq_diagonal = 1) (x y z : M.F) (s : OnePoint K) :
    MetricCone.isi_100 (perfect_field_interpolant p (integral_block_form K) ![x, y, z] s) = MetricCone.isi_100 (exi_200 p x y z) := by
  rw [interpolant_at_infinity, interpolant_norm_independent hM p integral_block_form_injective _ s]

theorem spanning_family_smul_invariant (W : NormalizedMeasureAction K) (g : configuration_permutation_subgroup) (x y z : W.M.F) : g • exi_200 p x y z = exi_200 p (g • x) (g • y) (g • z) := by
  rw [interpolant_at_infinity, interpolant_at_infinity, smul_perfect_field_interpolant p W g integral_block_form_injective]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem spanning_family_zero : exi_200 p (0 : M.F) 0 0 = 0 := by
  simp only [exi_200, ite_self, finite_point_modification_zero]

theorem triple_invariant_under_translation {n n' x y z : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hx : Mri_100.weighted_witt_matrix_condition n n' x) (hy : Mri_100.weighted_witt_matrix_condition n n' y)
    (hz : Mri_100.weighted_witt_matrix_condition n n' z) (a b c : ℝ≥0) :
    exi_200 p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = exi_200 p x y z ⊞₂ (a + b + c) • n := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := finite_modification_add_smul p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [exi_200, exi_200]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem weighted_matrix_cycle_condition {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Mri_100.compatible_ring_filtrations x₁ y₁) (o₂ : Mri_100.compatible_ring_filtrations x₂ y₂) (residue_measure_scale : Mri_100.compatible_ring_filtrations x₃ y₃)
    (h_arg_2596 : Mri_100.weighted_witt_matrix_condition x₂ y₂ x₁) (h_arg_11888 : Mri_100.weighted_witt_matrix_condition x₃ y₃ x₁) (h_arg_12206 : Mri_100.weighted_witt_matrix_condition x₃ y₃ x₂) :
    exi_200 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have zero : ∀ {n n' : M.F}, Mri_100.compatible_ring_filtrations n n' → Mri_100.weighted_witt_matrix_condition n n' 0 := fun h => h.weighted_condition_iff_elimination.2 (vanishes_iff_of_homogeneous_elimination _ _)
  have e₁ := triple_invariant_under_translation p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := triple_invariant_under_translation p o₂ h_arg_2596 (zero o₂) h_arg_2596 0 1 1
  have e₃ := triple_invariant_under_translation p residue_measure_scale h_arg_11888 h_arg_12206 (residue_measure_scale.weighted_matrix_condition_add_2 h_arg_11888 h_arg_12206) 1 1 0
  simp only [one_smul, MetricCone.nnreal_zero_smul, box_zero_eq_top, zero_box_add_1, spanning_family_zero, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem cyclic_weighted_matrix_condition {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Mri_100.compatible_ring_filtrations x₁ y₁) (o₂ : Mri_100.compatible_ring_filtrations x₂ y₂) (residue_measure_scale : Mri_100.compatible_ring_filtrations x₃ y₃)
    (h_arg_2596 : Mri_100.weighted_witt_matrix_condition x₂ y₂ x₁) (h_arg_11888 : Mri_100.weighted_witt_matrix_condition x₃ y₃ x₁) (h_arg_12206 : Mri_100.weighted_witt_matrix_condition x₃ y₃ x₂)
    (i₁₂ : MetricCone.matrix_family_bilinear_form x₁ x₂ = 0) (h_arg_890 : MetricCone.matrix_family_bilinear_form x₃ x₁ = 0) (h_arg_9427 : MetricCone.matrix_family_bilinear_form x₃ x₂ = 0) :
    MetricCone.isi_100 (exi_200 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (MetricCone.isi_100 x₁ ^ 2 + MetricCone.isi_100 x₂ ^ 2 + MetricCone.isi_100 x₃ ^ 2) := by
  rw [weighted_matrix_cycle_condition p o₁ o₂ residue_measure_scale h_arg_2596 h_arg_11888 h_arg_12206, ← smul_metric_cone_box, ← smul_metric_cone_box, gauss_valuation_smul, mul_pow, norm_add_sq_1, norm_add_sq_1,
    MetricCone.matrix_family_pairing_comm _ x₃, residue_measure_scale.pairing_add_of_complementary h_arg_11888 h_arg_12206, i₁₂, h_arg_890, h_arg_9427]
  push_cast
  ring

end Ari_102.number_field_zeta_condition.PrimeSet
