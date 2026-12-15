module

public import P.AevalPreservesCongruence_M34102
public import P.ExpansionConstMul_M34001
import P.MemCoordinateProductIff_M17767

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceSequence
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale}

theorem abs_rat_zpow_eq_exp_log {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def rational_column_vector (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem rational_matrix_height_bound_exp {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    rational_matrix_height_bound (rational_column_vector x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [rational_column_vector, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, abs_rat_zpow_eq_exp_log (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

theorem matrix_local_factorization {z : A.M.F} {r : ℕ} (hz : weighted_atlas_transform.is_bounded_integral_filtration z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    PrescribedLocalFactors (rational_column_vector x r a N) S (N • 1) (odd_block_subobject z r) (rational_row_matrix x r) := fun w hw => by
  have col : ∀ i, arithmeticAction_1 A.M.W (rational_column_vector x r a N) w i = rational_column_vector x r a N i () • w () := fun i => by simp [binary_map_apply_eq_sum]
  constructor
  · refine HasComplexityBound.mem_coordinate_product_iff.2 fun i => ?_
    rw [col, rational_column_vector, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [matrix_action_smul, one_matrix_action, binary_map_apply_eq_sum, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, rational_column_vector,
        Matrix.of_apply, ite_eq_left hj, rational_row_matrix, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, rational_column_vector, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, _root_.smul_zero]
    · rw [HasComplexityBound.mem_bot_of_empty_variables.1 ((hz.exists_computable_growth_exponent.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem admissible_double_add_one (hl : σ.is_admissible_scale_sequence lam) (hr : ∀ J, r J ≤ c * lam J) : σ.is_admissible_scale_sequence fun J => 2 * r J + 1 :=
  (((hl.expansion_const_mul c).mono hr).expansion_const_mul 2).add σ.admissible_scale_one

theorem eventually_rational_row_height_bound (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (rational_row_matrix (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.eventually_scale_pos] with J blo_104 hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [rational_row_matrix, abs_rat_zpow_eq_exp_log (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at blo_104
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left blo_104 c.cast_nonneg

structure ScaledIntegralFiltration (σ : DivergentUltrafilterScale) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  cubic_coeff_nonneg : σ.is_admissible_scale_sequence lam
  fin : ∀ J, A.type_a_weight_parity_condition (z J)
  int : ∀ J, weighted_atlas_transform.is_bounded_integral_filtration (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace ScaledIntegralFiltration
variable (h : ScaledIntegralFiltration σ lam c z r x ξ)
def extend_assignment : SubspaceSequence A σ :=
  ⟨fun J => 2 * r J + 1, fun J => odd_block_subobject (z J) (r J), fun J => rational_row_matrix (x J) (r J),
    fun J => generated_odd_block (h.fin J) _, admissible_double_add_one h.cubic_coeff_nonneg h.range, eventually_rational_row_height_bound h.range h.one_le h.lim⟩

theorem directional_difference_le_extension (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.GeneratedSublattice (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : valuation_of_directional_difference (ξ * b) (fg_adjoin_and_is_transcendence_basis S hS) ≤ h.extend_assignment := by
  refine rational_approximation_le_iff_filtered_lift.2 ⟨fun J => rational_column_vector (x J) (r J) (b * lam J) (rational_approximation (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => matrix_local_factorization (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendsto_log_approx_div_scale (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.eventually_scale_pos] with J blo_104 hu k i
  refine (rational_matrix_height_bound_exp (h.one_le J) _ _ (rational_approximation_pos_1 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at blo_104

theorem directional_difference_le_assignment : valuation_of_directional_difference (ξ * -c) o ≤ h.extend_assignment :=
  h.directional_difference_le_extension (-c) _ fun J => ((h.int J).exists_computable_growth_exponent.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem extend_assignment_admissible : h.extend_assignment.is_admissible_subspace_sequence := ⟨ξ * c, by simpa only [mul_neg] using h.directional_difference_le_assignment⟩

theorem valuation_bound_linear_combination {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U h.extend_assignment) ≤ μ := by
  obtain ⟨C, hC, h_loc_12558⟩ := d.exists_logarithmic_error_bound
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.cubic_coeff_nonneg.expansion_const_mul c).mono h.range).tendsto_div_scale_zero (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * scaled_observable_preserves_invariant_tensors (r J)) by rw [scaled_observable_preserves_invariant_tensors]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (reciprocal_integral_bound_nonneg _)))
  refine le_of_tendsto_of_tendsto (h.extend_assignment_admissible.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.eventually_scale_pos] with J hu
  rw [← add_div]
  gcongr
  exact h_loc_12558 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end ScaledIntegralFiltration

end SubspaceSequence
end Ari_102
