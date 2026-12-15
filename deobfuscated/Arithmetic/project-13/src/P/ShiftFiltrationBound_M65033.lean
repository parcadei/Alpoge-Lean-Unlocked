module

public import P.RepresentsUltralimitScalarAction_M84128
public import P.EvalWeightedHomogeneousScale_M22195
import P.PairingSingletonEqIntegral_M11882

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition.NumberFieldApproximationData
open MetricCone Mri_100

section Shift
variable {L : Type*} [CompleteValuedLattice L] (a : ℝ) (k : ℝ≥0) (y : Mri_100 L)

def shift : ℤ := ⌊(mid a k y).mul_volume_ball_le_lintegral_of_circle_average⌋

def ring_complexity_filtration_1 : Mri_100 L := (mid a k y).represents_ultralimit_scalar_action (-shift a k y : ℤ)

def lattice_filtration : Mri_100 L := (com_108 a k y).represents_ultralimit_scalar_action (shift a k y)

theorem filtration_components_add : lattice_filtration a k y ⊞₂ ring_complexity_filtration_1 a k y = y := by
  rw [lattice_filtration, ring_complexity_filtration_1, scalar_action_add_left, binary_sum_comm, scalar_action_add_left, binary_sum_comm, comap_add_mid_eq_self, shift_shift_1]
  simp

theorem lattice_ring_filtration_pair : filtration_pair_condition_1 (lattice_filtration a k y) (ring_complexity_filtration_1 a k y) :=
  (comap_measure_bound.represents_ultralimit_scalar_action _).filtration_pair_of_submodule_family (mid_measure_condition.represents_ultralimit_scalar_action _)

variable (hm : Ari_102.paired_integrals_eq_diagonal L = 1)
include hm

theorem abs_filtration_coordinate_le_one : |(ring_complexity_filtration_1 a k y).mul_volume_ball_le_lintegral_of_circle_average| ≤ 1 := by
  rw [ring_complexity_filtration_1, first_moment_translate, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).mul_volume_ball_le_lintegral_of_circle_average, Int.lt_floor_add_one (mid a k y).mul_volume_ball_le_lintegral_of_circle_average]

theorem weighted_integer_matrix_bound : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (RealScaleEstimates.abs_action_le_of_bounded_filtration hm (mid_bounded_filtration (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).mul_volume_ball_le_lintegral_of_circle_average, Int.lt_floor_add_one (mid a k y).mul_volume_ball_le_lintegral_of_circle_average]

theorem ring_filtration_bounded : (ring_complexity_filtration_1 a k y).BoundedFiltration (2 * k + 1) :=
  (bounded_filtration_smul mid_bounded_filtration (by simpa only [Int.cast_neg, abs_neg] using weighted_integer_matrix_bound a k y hm)).mono
    (by linarith)

theorem exists_bounded_lattice_approximation {v : Mri_100 L} {r : ℝ} (h : v.BoundedFiltration r) :
    ∃ w : Mri_100 L, w.BoundedFiltration (r + (2 * k + 1)) ∧ dist (lattice_filtration a k y) w ≤ dist y v :=
  ⟨(com_108 a k v).represents_ultralimit_scalar_action (shift a k y), (bounded_filtration_smul (bounded_filtration_comap h) (weighted_integer_matrix_bound a k y hm)).mono (by linarith),
    (dist_scalar_action_1 _ _ _).trans_le (comap_dist_le y v)⟩

theorem step_distance_le {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (ring_complexity_filtration_1 a k y).exists_maximal_ideal_of_valuation (t • algebraic_independent_of_adjoin_eq_top (y.step j)).exists_maximal_ideal_of_valuation ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have weight_sequence_bounds : dist (mid a k y) (k • algebraic_independent_of_adjoin_eq_top (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (step_difference_square_bound (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : MetricCone.isi_100 (algebraic_independent_of_adjoin_eq_top (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (matrix_norm_nonneg _)).1 ((sq_eq_val _).trans_le ((val_le_total _).trans_eq hm))
  have difference_eq_sum_self_pairings : dist (k • algebraic_independent_of_adjoin_eq_top (y.step j)) (t • algebraic_independent_of_adjoin_eq_top (y.step j)) ≤ |(k : ℝ) - t| :=
    (measure_lower_bound k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [ring_complexity_filtration_1, scalar_action_preserves_valuation hm]
  exact (dist_normalize_le_of_zero hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add weight_sequence_bounds difference_eq_sum_self_pairings))
end Shift

section AdmissibleSequenceBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem cast_ceil_le_iff (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem mid_bounded_filtration_1 (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : weighted_atlas_transform.is_bounded_integral_filtration (mid a k y) k := by
  refine .scale_radius_of_rounded_steps (fun c => ?_) mid_bounded_filtration
  have low := cast_ceil_le_iff c 0
  have high := cast_ceil_le_iff c k
  push_cast at low high
  simp only [mid_step, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem shift_filtration_bound (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : weighted_atlas_transform.is_bounded_integral_filtration (com_108 a k y) (ρ + k) := by
  refine .scale_radius_of_rounded_steps (fun c => ?_) ((bounded_filtration_comap h.exists_computable_growth_exponent).mono (by simp))
  simp only [shift_filtration_step, NNReal.coe_natCast, cast_ceil_le_iff, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

private theorem shift_nat_abs_le (hm : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := weighted_integer_matrix_bound a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem ring_filtration_bounded_integral (hm : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = 1) (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : weighted_atlas_transform.is_bounded_integral_filtration (ring_complexity_filtration_1 a k y) (2 * k + 1) :=
  ((mid_bounded_filtration_1 a k h).represents_ultralimit_scalar_action _).hei_100 (by have := shift_nat_abs_le a k hm y; omega)

theorem lattice_filtration_bounded_integral (hm : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = 1) (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) :
    weighted_atlas_transform.is_bounded_integral_filtration (lattice_filtration a k y) (ρ + (2 * k + 1)) :=
  ((shift_filtration_bound a k h).represents_ultralimit_scalar_action _).hei_100 (by have := shift_nat_abs_le a k hm y; omega)
end AdmissibleSequenceBounds

section number_field_zeta_condition
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem ring_filtration_weight_parity (h : S.A.type_a_weight_parity_condition y) : S.A.type_a_weight_parity_condition (ring_complexity_filtration_1 a k y) := h.sub_le_sub_of_step (mid_measure_condition.represents_ultralimit_scalar_action _)

theorem lattice_filtration_weight_parity (h : S.A.type_a_weight_parity_condition y) : S.A.type_a_weight_parity_condition (lattice_filtration a k y) := h.sub_le_sub_of_step (comap_measure_bound.represents_ultralimit_scalar_action _)

theorem lattice_degree_add_ring_degree (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : S.d.D (lattice_filtration a k y) + S.d.D (ring_complexity_filtration_1 a k y) = S.d.D y := by
  have h_loc_313 := lattice_filtration_bounded_integral a k (RealScaleEstimates.pairing_singleton_eq_integral S.A) h
  have h_loc_1667 := ring_filtration_bounded_integral a k (RealScaleEstimates.pairing_singleton_eq_integral S.A) h
  obtain ⟨scaled_pair_sum, sum⟩ := ResidueDerivationData.leading_sum_add h_loc_313 h_loc_1667 (lattice_ring_filtration_pair _ _ y) S.d.deg
  rw [← scaled_pair_sum.integral_step_eq_sum_1 _ S.d.degree_bound_of_coordinates_mem S.d.degree_top_1, ← h_loc_313.integral_step_eq_sum_1 _ S.d.degree_bound_of_coordinates_mem S.d.degree_top_1,
    ← h_loc_1667.integral_step_eq_sum_1 _ S.d.degree_bound_of_coordinates_mem S.d.degree_top_1, filtration_components_add] at sum
  simp only [SubspaceDegree.D, sum, neg_add]

theorem exists_step_degree_le (fin : S.A.type_a_weight_parity_condition y) (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (ring_complexity_filtration_1 a k y) := by
  obtain ⟨j, hj, exists_integral_tuple_of_valuation_bounds⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • algebraic_independent_of_adjoin_eq_top (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.residual_rank_eq_neg, ← NNReal.coe_natCast, ← S.d.density_shift_smul _ 0, scalar_action_zero]
  rw [← flat, ring_complexity_filtration_1, RealScaleEstimates.height_scalar_action]
  refine neg_le_neg (integral_mono (S.d.integrable_step_of_parity (fin.sub_le_sub_of_step mid_measure_condition))
    (S.d.integrable_step_of_parity ((DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top (fin.2 _)).smul _)) fun c => ?_)
  simp only [mid_step, residual_filtration_step, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine exists_integral_tuple_of_valuation_bounds _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end number_field_zeta_condition

end Ari_102.number_field_zeta_condition.NumberFieldApproximationData
