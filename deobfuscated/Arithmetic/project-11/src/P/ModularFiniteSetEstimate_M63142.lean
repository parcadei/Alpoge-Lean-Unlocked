import P.AbsPowerBound_M23956

open scoped NNReal
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

def residue_finset_condition_2 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : SubspaceScaleData d n),
  ∀ P ∈ prime_window_1 W.scale,
  IndependentSumAdditivity (W.exists_nonsingular_derivative_matrix P) (exists_integral_lift_of_integer W.scale W.prime_window_values) (frequency_weight_1 W.scale W.prime_window_values)
    (scale_index_1 W.index_2 W.scale) ∧
  Pri_101.BlockNormalForm (W.weight_eq P) (Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.scale) W.prime_window_values) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (a : σ × Fin n → ℝ≥0), siegel_uniformization_1 (fun ω α => E α ω) →
    dist (W.weight_eq P E a) (W.exists_nonsingular_derivative_matrix P E a) ≤ W.prime_scale * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), siegel_uniformization_1 (fun ω α => E α ω) →
    W.exists_nonsingular_derivative_matrix P (fun α ω => β α * E α ω) a = W.exists_nonsingular_derivative_matrix P E a

theorem modular_finite_set_estimate : residue_finset_condition_2 := by
  intro A d n W P hP
  have hP' := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  have h₀ : (0 : ℝ) ≤ 2 * W.scale ^ 10 := by positivity
  have hlo : W.scale ^ 10 ≤ (P : ℕ) := Nat.ceil_le.1 hP'.1
  have hhi : ((P : ℕ) : ℝ) ≤ 2 * W.scale ^ 10 := (Nat.le_floor_iff h₀).1 hP'.2
  obtain ⟨𝒥, h_arg_1708, -⟩ := W.residue_weight_bounds_2.exists_nonsingular_derivative_matrix
  have h_loc_18428 := (h_arg_1708 P hlo hhi).2
  have h_loc_22541 := W.extend_valuation_transfer P hlo hhi
  refine ⟨?_, h_loc_22541.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [h_loc_18428]
    exact normalized_moment_sum_bound _ _ (weight_pairing_bounds W.residue_weight_bounds_2.fil_101) fun x hx =>
      ⟨(W.residue_weight_bounds_2.mem x hx).1, (W.residue_weight_bounds_2.mem x hx).2.trans pow_le_majorant⟩
  · refine (h_loc_22541.mab_100 E a hE).trans_eq ?_
    rw [SubspaceScaleData.prime_scale]
    push_cast
    ring
  · rw [h_loc_18428]
    exact (𝒥 P hlo hhi).unit E _ β hE

end ExplicitBounds_1
