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
  have hx' : 0 < |(x : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hx)
  rw [Rat.cast_zpow, abs_zpow, ← Real.log_zpow, Real.exp_log (zpow_pos hx' i)]

def rational_column_vector (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem rational_matrix_height_bound_exp {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    rational_matrix_height_bound (rational_column_vector x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun k _ => by
  have hx₀ : x ≠ 0 := abs_pos.1 (one_pos.trans_le hx)
  have hL : 0 ≤ Real.log |(x : ℝ)| := Real.log_nonneg (by exact_mod_cast hx)
  simp only [rational_column_vector, Matrix.of_apply]
  split_ifs with h
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Rat.cast_mul, abs_mul, abs_rat_zpow_eq_exp_log hx₀, abs_of_pos hN',
      show Real.log N - a * Real.log |(x : ℝ)| = Real.log N + -a * Real.log |(x : ℝ)| by ring,
      Real.exp_add, Real.exp_log hN']
    gcongr
    have ha : a ≤ ((((k : ℕ) : ℤ) - r : ℤ) : ℝ) := by
      rw [h]
      exact (Int.le_ceil a).trans (by exact_mod_cast le_max_left _ _)
    have := mul_le_mul_of_nonneg_right ha hL
    push_cast at this ha ⊢
    linarith
  · rw [Rat.cast_zero, abs_zero]
    positivity

theorem matrix_local_factorization {z : A.M.F} {r : ℕ} (hz : weighted_atlas_transform.is_bounded_integral_filtration z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    PrescribedLocalFactors (rational_column_vector x r a N) S (N • 1) (odd_block_subobject z r) (rational_row_matrix x r) := by
  rcases le_or_gt ⌈a⌉ (r : ℤ) with ha | ha
  swap
  ·
    have hbot : S ≤ ⊥ := by
      refine hS.trans (le_of_eq ?_)
      rw [hz.1 a]
      refine le_bot_iff.1 ((z.anti ?_).trans hz.2.2.le)
      exact_mod_cast Int.add_one_le_iff.2 ha
    exact galois_period_equivariance.2 ⟨int_102.Sub.map_le_iff_le_comap_2.2 (hbot.trans bot_le), hbot.trans bot_le⟩
  refine galois_period_equivariance.2 ⟨?_, ?_⟩
  · rw [odd_block_subobject, weighted_atlas_transform.deriv_eq_sum_of_weighted_sum]
    refine le_iInf fun j => ?_
    rw [int_102.Sub.map_le_iff_le_comap_2]
    erw [int_102.Sub.matrix_pullback_comp]
    have e : @HMul.hMul (Matrix Unit (Fin (2 * r + 1)) ℚ) (Matrix (Fin (2 * r + 1)) Unit ℚ) (Matrix Unit Unit ℚ) _
        (fun _ i => @ite ℚ (i = j) (Classical.propDecidable _) 1 0) (rational_column_vector x r a N) =
        (if ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) then N * x ^ (-(((j : ℕ) : ℤ) - r)) else 0) • 1 := by
      ext u v
      erw [Matrix.mul_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp [rational_column_vector]
    rw [e]
    split_ifs with hj
    ·
      have hle : z.step a ≤ z.step (((j : ℕ) : ℝ) - r) := by
        have key : ((j : ℕ) : ℝ) - r = ((max ⌈a⌉ (-(r : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hj
        rcases le_total (-(r : ℤ)) ⌈a⌉ with h1 | h1
        · rw [key, max_eq_left h1, ← hz.1 a]
        · rw [key, max_eq_right h1, Int.cast_neg, Int.cast_natCast, hz.2.1]
          exact le_top
      refine int_102.Sub.subobject_le_iff.2 fun y hy => ?_
      rw [int_102.Sub.mem_matrix_preimage_iff, matrix_action_smul, one_matrix_action]
      exact (z.step _).1.smul_mem _ (int_102.Sub.subobject_le_iff.1 (hS.trans hle) y hy)
    · rw [zero_smul, int_102.Sub.matrix_preimage_zero]
      exact le_top
  · have e : rational_row_matrix x r * rational_column_vector x r a N = N • 1 := by
      ext u v
      have hi : (((max ⌈a⌉ (-(r : ℤ)) + r).toNat : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) := by omega
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(max ⌈a⌉ (-(r : ℤ)) + r).toNat, by omega⟩]
      · simp only [rational_row_matrix, rational_column_vector, Matrix.of_apply, hi, ite_true, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hx), mul_one]
      · intro i _ eva_108
        simp only [rational_column_vector, Matrix.of_apply]
        rw [ite_eq_right fun h => eva_108 (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    rw [e, sub_self, int_102.Sub.matrix_preimage_zero]
    exact le_top

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem admissible_double_add_one (hl : σ.is_admissible_scale_sequence lam) (hr : ∀ J, r J ≤ c * lam J) : σ.is_admissible_scale_sequence fun J => 2 * r J + 1 :=
  (((hl.expansion_const_mul c).expansion_const_mul 2).add (DivergentUltrafilterScale.admissible_scale_one σ)).mono fun J => by
    have := hr J
    omega

theorem eventually_rational_row_height_bound (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (rational_row_matrix (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (|ξ| + 1), ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one ξ)), σ.eventually_scale_pos] with J blo_104 hu _ i
  have hL : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  rw [div_lt_iff₀ hu] at blo_104
  show |((x J ^ (((i : ℕ) : ℤ) - r J) : ℚ) : ℝ)| ≤ _
  rw [abs_rat_zpow_eq_exp_log (abs_pos.1 (one_pos.trans_le (h₁ J)))]
  refine Real.exp_le_exp.2 ?_
  have hi : (((i : ℕ) : ℤ) - r J : ℝ) ≤ r J := by
    have : ((i : ℕ) : ℝ) ≤ 2 * r J := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    push_cast
    linarith
  have hrc : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  have hξ : ξ + 1 ≤ |ξ| + 1 := by linarith [le_abs_self ξ]
  push_cast
  calc (((i : ℕ) : ℝ) - r J) * Real.log |(x J : ℝ)| ≤ r J * Real.log |(x J : ℝ)| :=
        mul_le_mul_of_nonneg_right hi hL
    _ ≤ c * (lam J * Real.log |(x J : ℝ)|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrc hL
    _ ≤ c * ((|ξ| + 1) * σ.u J) :=
        mul_le_mul_of_nonneg_left (blo_104.le.trans (mul_le_mul_of_nonneg_right hξ hu.le)) c.cast_nonneg
    _ = c * (|ξ| + 1) * σ.u J := by ring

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
  rw [rational_approximation_le_iff_filtered_lift]
  refine ⟨fun J => rational_column_vector (x J) (r J) (b * lam J) (rational_approximation (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => matrix_local_factorization (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim : Tendsto (fun J => Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J))
      σ.𝒰 (𝓝 0) := by
    have := ((tendsto_const_nhds (x := Real.log 2)).div_atTop σ.tendsto_div_zero_of_mul_lt_denominator).add
      (((tendsto_const_nhds (x := ξ)).sub h.lim).const_mul b)
    rwa [sub_self, mul_zero, add_zero] at this
  filter_upwards [lim.eventually (gt_mem_nhds hε), σ.eventually_scale_pos] with J blo_104 hu k i
  refine (rational_matrix_height_bound_exp (h.one_le J) _ _ (rational_approximation_pos_1 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  have hN := (abs_le.1 (log_rational_approximation_error hu.le (ξ * b))).2
  have e : (Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J)) * σ.u J =
      Real.log 2 + b * (ξ * σ.u J - lam J * Real.log |(x J : ℝ)|) := by
    field_simp
  have key := mul_lt_mul_of_pos_right blo_104 hu
  rw [e] at key
  linarith

theorem directional_difference_le_assignment : valuation_of_directional_difference (ξ * -c) o ≤ h.extend_assignment :=
  h.directional_difference_le_extension (-c) (fun _ => generated_sublattice_top_1) fun J => by
    rw [← (h.int J).2.1]
    refine (z J).anti ?_
    have : (r J : ℝ) ≤ c * lam J := by exact_mod_cast h.range J
    linarith

theorem extend_assignment_admissible : h.extend_assignment.is_admissible_subspace_sequence := ⟨ξ * c, by rw [← mul_neg]; exact h.directional_difference_le_assignment⟩

theorem valuation_bound_linear_combination {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U h.extend_assignment) ≤ μ := by
  obtain ⟨C, C0, hC⟩ := d.exists_logarithmic_error_bound
  have bound : ∀ J, |C * (r J : ℝ) ^ 2 * Real.log (2 * r J)| ≤
      C * (((2 * r J + 1 : ℕ) : ℝ) * scaled_observable_preserves_invariant_tensors (2 * r J + 1)) := fun J => by
    have l₀ : 0 ≤ Real.log (2 * (r J : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * r J)
    have hm : (r J : ℝ) ≤ ((2 * r J + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [(r J).cast_nonneg (α := ℝ)]
    have l₁ : Real.log (2 * (r J : ℝ)) ≤ Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by
      rcases Nat.eq_zero_or_pos (r J) with e | e
      · rw [e, Nat.cast_zero, mul_zero, Real.log_zero]
        exact Real.log_nonneg (by push_cast; linarith)
      · exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg C0 (sq_nonneg _)) l₀), mul_assoc, scaled_observable_preserves_invariant_tensors]
    refine mul_le_mul_of_nonneg_left ?_ C0
    calc (r J : ℝ) ^ 2 * Real.log (2 * r J)
        ≤ ((2 * r J + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have lim := hμ.add ((admissible_double_add_one h.cubic_coeff_nonneg h.range).tendsto_div_scale_zero (.of_forall bound))
  rw [add_zero] at lim
  refine le_of_tendsto_of_tendsto ((h.extend_assignment_admissible.U R).2.2) lim ?_
  filter_upwards [σ.eventually_scale_pos] with J hu
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hC _ _ _ (h.fin J) (h.int J) (h.one_le J)) hu.le
end ScaledIntegralFiltration

end SubspaceSequence
end Ari_102
