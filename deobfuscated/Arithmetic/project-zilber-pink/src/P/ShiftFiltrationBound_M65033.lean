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
  rw [lattice_filtration, ring_complexity_filtration_1, scalar_action_add_left, binary_sum_comm (com_108 a k y), scalar_action_add_left, shift_shift_1,
    binary_sum_comm, comap_add_mid_eq_self]
  simp

theorem lattice_ring_filtration_pair : filtration_pair_condition_1 (lattice_filtration a k y) (ring_complexity_filtration_1 a k y) :=
  (comap_measure_bound.represents_ultralimit_scalar_action _).filtration_pair_of_submodule_family (mid_measure_condition.represents_ultralimit_scalar_action _)

variable (hm : Ari_102.paired_integrals_eq_diagonal L = 1)
include hm

theorem abs_filtration_coordinate_le_one : |(ring_complexity_filtration_1 a k y).mul_volume_ball_le_lintegral_of_circle_average| ≤ 1 := by
  have h₀ := Int.floor_le (mid a k y).mul_volume_ball_le_lintegral_of_circle_average
  have h₁ := Int.lt_floor_add_one (mid a k y).mul_volume_ball_le_lintegral_of_circle_average
  rw [ring_complexity_filtration_1, first_moment_translate, hm, abs_le, shift]
  push_cast
  constructor <;> linarith

theorem weighted_integer_matrix_bound : |(shift a k y : ℝ)| ≤ k + 1 := by
  have hw := abs_le.1 (RealScaleEstimates.abs_action_le_of_bounded_filtration hm
    (mid_bounded_filtration (a := a) (k := k) (y := y)) k.coe_nonneg)
  have h₀ := Int.floor_le (mid a k y).mul_volume_ball_le_lintegral_of_circle_average
  have h₁ := Int.lt_floor_add_one (mid a k y).mul_volume_ball_le_lintegral_of_circle_average
  rw [abs_le, shift]
  constructor <;> linarith [hw.1, hw.2]

theorem ring_filtration_bounded : (ring_complexity_filtration_1 a k y).BoundedFiltration (2 * k + 1) := by
  have := bounded_filtration_smul (mid_bounded_filtration (a := a) (k := k) (y := y)) (s := k + 1)
    (c := ((-shift a k y : ℤ) : ℝ)) (by simpa using weighted_integer_matrix_bound a k y hm)
  exact two_mul (k : ℝ) ▸ add_assoc (k : ℝ) k 1 ▸ this

theorem exists_bounded_lattice_approximation {v : Mri_100 L} {r : ℝ} (h : v.BoundedFiltration r) :
    ∃ w : Mri_100 L, w.BoundedFiltration (r + (2 * k + 1)) ∧ dist (lattice_filtration a k y) w ≤ dist y v := by
  refine ⟨(com_108 a k v).represents_ultralimit_scalar_action (shift a k y), ?_, ?_⟩
  · have := bounded_filtration_smul (bounded_filtration_comap (a := a) (k := k) h) (weighted_integer_matrix_bound a k y hm)
    convert this using 1
    ring
  · rw [lattice_filtration, dist_scalar_action_1]
    exact comap_dist_le y v

theorem step_distance_le {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (ring_complexity_filtration_1 a k y).exists_maximal_ideal_of_valuation (t • algebraic_independent_of_adjoin_eq_top (y.step j)).exists_maximal_ideal_of_valuation ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have unit : MetricCone.isi_100 (algebraic_independent_of_adjoin_eq_top (y.step j)).exists_maximal_ideal_of_valuation ≤ 1 := (size_le_of_bounded_filtration hm _).trans <| by
    nlinarith [sq_eq_val (y.step j), (Con_101.val_le_val_1 (le_top (a := y.step j))).trans_eq hm,
      (dist_nonneg : 0 ≤ MetricCone.isi_100 (algebraic_independent_of_adjoin_eq_top (y.step j)))]
  have mab_100 := Real.abs_le_sqrt (step_difference_square_bound (y := y) h₀ h₁)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg, abs_of_nonneg dist_nonneg] at mab_100
  rw [ring_complexity_filtration_1, scalar_action_preserves_valuation hm]
  refine (dist_triangle _ ((k : ℝ≥0) • algebraic_independent_of_adjoin_eq_top (y.step j)).exists_maximal_ideal_of_valuation _).trans
    (add_le_add ((dist_normalize_le_of_zero hm _ _).trans mab_100) ?_)
  rw [filtration_value_smul, filtration_value_smul, MetricCone.measure_lower_bound]
  exact mul_le_of_le_one_right (abs_nonneg _) unit

end Shift

section AdmissibleSequenceBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem mid_bounded_filtration_1 (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : weighted_atlas_transform.is_bounded_integral_filtration (mid a k y) k := by
  refine weighted_atlas_transform.is_bounded_integral_filtration.scale_radius_of_rounded_steps (fun c => ?_) (by simpa using mid_bounded_filtration (a := a) (k := k) (y := y))
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ k ↔ c ≤ k := by exact_mod_cast Int.ceil_le
  simp only [mid_step, NNReal.coe_natCast, e, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem shift_filtration_bound (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : weighted_atlas_transform.is_bounded_integral_filtration (com_108 a k y) (ρ + k) := by
  refine weighted_atlas_transform.is_bounded_integral_filtration.scale_radius_of_rounded_steps (fun c => ?_) (by simpa using bounded_filtration_comap (a := a) (k := k) h.exists_computable_growth_exponent)
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ a ↔ c ≤ a := by exact_mod_cast Int.ceil_le (z := a)
  simp only [shift_filtration_step, NNReal.coe_natCast, e]
  split_ifs
  · exact h.1 c
  · rw [h.1, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

theorem ring_filtration_bounded_integral (hm : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = 1) (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) :
    weighted_atlas_transform.is_bounded_integral_filtration (ring_complexity_filtration_1 a k y) (2 * k + 1) :=
  .scale_radius_of_rounded_steps ((mid_bounded_filtration_1 a k h).represents_ultralimit_scalar_action _).1 (by simpa using ring_filtration_bounded (a : ℝ) (k : ℝ≥0) y hm)

theorem lattice_filtration_bounded_integral (hm : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = 1) (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) :
    weighted_atlas_transform.is_bounded_integral_filtration (lattice_filtration a k y) (ρ + (2 * k + 1)) := by
  refine .scale_radius_of_rounded_steps ((shift_filtration_bound a k h).represents_ultralimit_scalar_action _).1 ?_
  rw [lattice_filtration]
  convert bounded_filtration_smul (bounded_filtration_comap (a := a) (k := k) h.exists_computable_growth_exponent)
    (weighted_integer_matrix_bound (a : ℝ) (k : ℝ≥0) y hm) using 1
  push_cast
  ring

end AdmissibleSequenceBounds

section number_field_zeta_condition
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem ring_filtration_weight_parity (h : S.A.type_a_weight_parity_condition y) : S.A.type_a_weight_parity_condition (ring_complexity_filtration_1 a k y) :=
  (h.sub_le_sub_of_step mid_measure_condition).represents_ultralimit_scalar_action _

theorem lattice_filtration_weight_parity (h : S.A.type_a_weight_parity_condition y) : S.A.type_a_weight_parity_condition (lattice_filtration a k y) :=
  (h.sub_le_sub_of_step comap_measure_bound).represents_ultralimit_scalar_action _

theorem lattice_degree_add_ring_degree (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) :
    S.d.D (lattice_filtration a k y) + S.d.D (ring_complexity_filtration_1 a k y) = S.d.D y := by
  have hr := shift_filtration_bound a k h
  have hw := mid_bounded_filtration_1 a k h
  obtain ⟨hb, hs⟩ := ResidueDerivationData.leading_sum_add hr hw (comap_measure_bound.filtration_pair_of_submodule_family mid_measure_condition) S.d.deg
  rw [lattice_filtration, ring_complexity_filtration_1, RealScaleEstimates.height_scalar_action, RealScaleEstimates.height_scalar_action]
  unfold SubspaceDegree.D
  conv_rhs => rw [← comap_add_mid_eq_self (a : ℝ) (k : ℝ≥0) y]
  rw [hr.integral_step_eq_sum_1 _ S.d.degree_bound_of_coordinates_mem S.d.degree_top_1, hw.integral_step_eq_sum_1 _ S.d.degree_bound_of_coordinates_mem S.d.degree_top_1,
    hb.integral_step_eq_sum_1 _ S.d.degree_bound_of_coordinates_mem S.d.degree_top_1, hs]
  ring

theorem exists_step_degree_le (fin : S.A.type_a_weight_parity_condition y) (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (ring_complexity_filtration_1 a k y) := by
  let g (i : ℤ) := -S.d.deg ((mid (a : ℝ) (k : ℝ≥0) y).step i)
  obtain ⟨i, hi, exists_integral_tuple_of_valuation_bounds⟩ := Finset.exists_min_image (Finset.Ioc 0 (k : ℤ)) g ⟨1, by simp; omega⟩
  simp only [Finset.mem_Ioc] at hi
  refine ⟨a + i, by omega, by omega, ?_⟩
  rw [ring_complexity_filtration_1, RealScaleEstimates.height_scalar_action, SubspaceDegree.D, (mid_bounded_filtration_1 a k h).integral_step_eq_sum_1 _ S.d.degree_bound_of_coordinates_mem
    S.d.degree_top_1, ← Finset.sum_neg_distrib]
  have top : (i : ℝ) ≤ k := by exact_mod_cast hi.2
  calc _ = ∑ _x ∈ Finset.Ioc 0 (k : ℤ), g i := by simp [g, mid_step, hi.1.not_ge, top]
    _ ≤ _ := Finset.sum_le_sum exists_integral_tuple_of_valuation_bounds
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (by omega))
      fun x hx hx' => by simp at hx hx'; simp [g, mid_step, show x ≤ 0 by omega, S.d.degree_top_1]

end number_field_zeta_condition

end Ari_102.number_field_zeta_condition.NumberFieldApproximationData
