module
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.ExistsMonicDivisionDegreeBound_M39329
public import P.IsTranscendenceBasisSumElim_M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
open weighted_atlas_transform Fin_101 MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem exists_small_entry_of_triangle_sum_le {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra! h
  set F : (Σ _ : ℕ, ℕ) → ℝ := fun q => c q.2 (q.1 + 1 - q.2)
  set f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨s₀ + p.1 + p.2, s₀ + p.1⟩
  have hinj : Set.InjOn f ↑(Finset.range W ×ˢ Finset.range W) := by
    rintro ⟨a, u⟩ - ⟨a', u'⟩ - hq
    simp only [f, Sigma.mk.injEq, heq_eq_eq] at hq
    exact Prod.ext (by omega) (by omega)
  have key : ∑ p ∈ Finset.range W ×ˢ Finset.range W, c (s₀ + p.1) (p.2 + 1) ≤ S := by
    calc _ = ∑ p ∈ Finset.range W ×ˢ Finset.range W, F (f p) :=
          Finset.sum_congr rfl fun p _ => by
            simp only [F, f]
            congr 1
            omega
      _ = ∑ q ∈ (Finset.range W ×ˢ Finset.range W).image f, F q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ (Finset.range T).sigma fun t => Finset.range (t + 1), F q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hc _ _
          intro q hq
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, f] at hq
          obtain ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ := hq
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
      _ ≤ S := by rw [Finset.sum_sigma]; exact hS
  have eva_108 : (Finset.range W ×ˢ Finset.range W).Nonempty := ⟨(0, 0), by simp [hW]⟩
  have lt := Finset.sum_lt_sum_of_nonempty eva_108 (f := fun _ => S)
    (g := fun p => (W : ℝ) ^ 2 * c (s₀ + p.1) (p.2 + 1)) fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact h _ hp.1 _ hp.2
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at lt
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (W : ℝ) ^ 2)
  push_cast at lt
  nlinarith

structure ControlledDifferential (M : Fin_101.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  bounded_integral_filtration_1 : is_bounded_integral_filtration x₀ R
  is_integral_of_jet_coordinates : is_bounded_integral_filtration x' R
  bounded_integral_filtration : is_bounded_integral_filtration x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace ControlledDifferential
variable (T : ControlledDifferential M)

def filtration_data_of_injective_cast (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem marked_embedding_det_ne_zero (v : Fin 3) : (filtration_data_of_injective_cast K v).det ≠ 0 := by
  fin_cases v <;> simp [filtration_data_of_injective_cast, Matrix.det_fin_two]

theorem marked_fiber_cross_products_ne : Pairwise fun v w => filtration_data_of_injective_cast K v 0 0 * filtration_data_of_injective_cast K w 0 1 ≠ filtration_data_of_injective_cast K v 0 1 * filtration_data_of_injective_cast K w 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [filtration_data_of_injective_cast] at hvw ⊢

theorem bounded_integral_filtration_triple (v : Fin 3) : is_bounded_integral_filtration (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.bounded_integral_filtration_1, T.is_integral_of_jet_coordinates, T.bounded_integral_filtration]

def valuation_estimate_of_local_coordinates : Data_1 M 3 := ⟨filtration_data_of_injective_cast K, marked_embedding_det_ne_zero, marked_fiber_cross_products_ne, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.bounded_integral_filtration_triple⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem valuation_bound_mono_3 : Monotone T.A := fun _ _ h => T.x₀.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem monotone_auxiliary_family : Monotone T.A' := fun _ _ h => T.x'.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem valuation_bound_eq_three_mul_radius : T.valuation_estimate_of_local_coordinates.arithmetic_compatibility_of_three_comparisons = 3 * T.R := by
  simp [Data_1.arithmetic_compatibility_of_three_comparisons, valuation_estimate_of_local_coordinates]

theorem opposite_steps_inf_eq_bot {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := T.compl ((T.R : ℤ) - i)
  push_cast at h
  have hx : (((e - 1 - i : ℕ) : ℝ)) + i + 1 ≤ 2 * T.R := by
    exact_mod_cast (by omega : e - 1 - i + i + 1 ≤ 2 * T.R)
  refine eq_bot_iff.2 (le_trans (inf_le_inf_left _ (T.x'.anti ?_)) h.inf_eq_bot.le)
  linarith

theorem action_values_add_eq_zero : T.x₀.mul_volume_ball_le_lintegral_of_circle_average + T.x'.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have h : T.x₀.compatible_ring_filtrations T.x' := Mri_100.compatible_of_dense_complements dense_irrational fun a ha => by
    have hf : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha.ne_int ⌊a⌋).symm
    have hc : ⌈a⌉ = ⌊a⌋ + 1 :=
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one a]⟩
    have := T.compl ⌈a⌉
    rw [T.bounded_integral_filtration_1.1 a, T.is_integral_of_jet_coordinates.1 (-a), Int.ceil_neg]
    rw [hc] at this ⊢
    convert this using 3
    push_cast; ring
  rw [h.mul_volume_ball_le_lintegral_of_circle_average]
  ring

theorem symmetric_power_action_reverse (e : ℕ) (y : Fin e → M.W) (i : Fin e) : arithmeticAction_1 M.W (symmetric_power_matrix (filtration_data_of_injective_cast K 1) e) y i = y i.rev := by
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single i.rev]
  · have : e - 1 - (e - (i + 1)) = (i : ℕ) := by omega
    simp [symmetric_power_matrix, filtration_data_of_injective_cast, matrix_row_polynomial, coeff_X_pow, Fin.val_rev, this]
  · intro j _ hj
    have : (i : ℕ) ≠ e - 1 - j := fun h' => hj (Fin.ext (by rw [Fin.val_rev]; omega))
    simp [symmetric_power_matrix, filtration_data_of_injective_cast, matrix_row_polynomial, coeff_X_pow, this]
  · simp

theorem power_series_mul_symmetric_power_eq_one (e : ℕ) : exists_unique_power_series_lift K e * symmetric_power_matrix (filtration_data_of_injective_cast K 2) e = 1 := by
  ext j k
  have hp : ((X - C (1 : K)) ^ (k : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact k.2
  have key : ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) * ((X - C (1 : K)) ^ (k : ℕ)).coeff i =
      (taylor 1 ((X - C (1 : K)) ^ (k : ℕ))).coeff j := by
    rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (fun n => by simp) e hp, eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert key using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [exists_unique_power_series_lift, symmetric_power_matrix, filtration_data_of_injective_cast, matrix_row_polynomial, sub_eq_add_neg]
  · simp [taylor_apply, sub_comp, coeff_X_pow, Fin.val_inj]

theorem step_map_symmetric_power (e : ℕ) : T.valuation_estimate_of_local_coordinates.map_111 e ≤ FilteredRationalSection T.A T.A' T.P e T.R := by
  have wed_100 : ∀ v, T.valuation_estimate_of_local_coordinates.map_111 e ≤ (deriv_eq_sum_of_weighted_sum fun j : Fin e => (![T.x₀, T.x', T.x₁] v).step (T.R - (j : ℕ))).map
      (symmetric_power_matrix (filtration_data_of_injective_cast K v) e) := fun v => iInf_le _ v
  have h0 : symmetric_power_matrix (filtration_data_of_injective_cast K 0) e = 1 := by
    ext i j
    simp [symmetric_power_matrix, filtration_data_of_injective_cast, matrix_row_polynomial, Matrix.one_apply, coeff_X_pow, Fin.val_inj]
  rw [int_102.Sub.le_iff_pointwise]
  intro f hf
  obtain ⟨y₀, h₀, e₀⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 (int_102.Sub.le_iff_pointwise.1 (wed_100 0) hf)
  obtain ⟨y₁, h₁, e₁⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 (int_102.Sub.le_iff_pointwise.1 (wed_100 1) hf)
  obtain ⟨y₂, h₂, e₂⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 (int_102.Sub.le_iff_pointwise.1 (wed_100 2) hf)
  rw [h0, one_matrix_action] at e₀
  subst e₀
  refine int_102.Sub.mem_inf_iff_1.2 ⟨(mem_coordinate_product_iff _ _).2 fun i => int_102.Sub.mem_inf_iff_1.2 ⟨(mem_coordinate_product_iff _ _).1 h₀ i, ?_⟩,
    int_102.Sub.mem_matrix_preimage_iff.2 ?_⟩
  · have h := (mem_coordinate_product_iff _ _).1 h₁ i.rev
    have hr : ((i.rev : ℕ)) = e - 1 - i := by rw [Fin.val_rev]; omega
    rw [hr] at h
    rw [← e₁, symmetric_power_action_reverse]
    exact h
  · rw [← e₂, ← matrix_mul_action_eq_comp_apply, power_series_mul_symmetric_power_eq_one, one_matrix_action]
    refine (mem_coordinate_product_iff _ _).2 fun j => ?_
    have h := (mem_coordinate_product_iff _ _).1 h₂ j
    show _ ∈ (T.x₁.step (((T.R : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ)).1
    push_cast
    exact h

def homogeneous_gradient_estimate (s d : ℕ) : ℝ := eta_100 (T.P (T.R - s)) - eta_100 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem scale_expression_nonneg (s d : ℕ) : 0 ≤ T.homogeneous_gradient_estimate s d := sub_nonneg.2 (ratio_multiplier_mono (val_le_section _ _))

def HasBoundedRelationComplexity (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, eta_100 (T.x₁.step ((3 * T.R : ℕ) - j)) - eta_100 (T.valuation_estimate_of_local_coordinates.map_111 e)

theorem relation_complexity_nonneg_1 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.HasBoundedRelationComplexity e := by
  have h0 : T.valuation_estimate_of_local_coordinates.map_111 e = ⊥ :=
    eq_bot_iff.2 ((T.step_map_symmetric_power e).trans (filtered_section_eq_bot (fun i hi => T.opposite_steps_inf_eq_bot he hi) _).le)
  rw [HasBoundedRelationComplexity, h0, bottom_weight_eq_zero, sub_zero]
  exact Finset.sum_nonneg fun _ _ => subspace_measure_nonneg_1 _

theorem sum_gradient_mul_log_prime_le (t : ℕ) : ∑ s ∈ Finset.range t, T.homogeneous_gradient_estimate s (t - s) ≤ T.HasBoundedRelationComplexity (2 * T.R + t) := by
  have hS := rank_val_le_sum T.valuation_bound_mono_3 T.monotone_auxiliary_family (P := T.P) (e := 2 * T.R)
    (fun i hi => T.opposite_steps_inf_eq_bot le_rfl hi) t (T.R : ℤ)
  have hG := ratio_multiplier_mono (T.step_map_symmetric_power (2 * T.R + t))
  have hP : ∑ s ∈ Finset.range t, eta_100 (T.P (T.R - s)) ≤
      ∑ j ∈ Finset.range (2 * T.R + t), eta_100 (T.x₁.step ((3 * T.R : ℕ) - j)) := by
    rw [Finset.sum_range_add]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => subspace_measure_nonneg_1 _)
      (Finset.sum_le_sum fun s _ => le_of_eq ?_)
    simp only [P]
    congr 2
    push_cast
    ring
  simp only [homogeneous_gradient_estimate, HasBoundedRelationComplexity, Finset.sum_sub_distrib]
  linarith

variable [Infinite K]

theorem sum_filtration_steps {z : M.F} {ρ : ℕ} (hz : is_bounded_integral_filtration z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), eta_100 (z.step (ρ - j)) =
      (isi_100 z ^ 2 + (2 * ρ + 1) * z.mul_volume_ball_le_lintegral_of_circle_average + ρ * (ρ + 1) * M.paired_integrals_eq_diagonal) / 2 := by
  let D : Data_1 M 1 := ⟨fun _ => 1, fun _ => by simp, fun v w h => (h (Subsingleton.elim v w)).elim,
    fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hq : ((1 : K), (0 : K)) ≠ 0 := by simp
  have hR : D.arithmetic_compatibility_of_three_comparisons = ρ := by simp [Data_1.arithmetic_compatibility_of_three_comparisons, D]
  have h2 : ∀ e, eta_100 (D.map_111 e) = ∑ j ∈ Finset.range e, eta_100 (z.step (ρ - j)) := fun e => by
    rw [D.finite_fiber_of_ne_zero hq, fiber_eq_at_nonzero D _ hq, hR]
  calc _ = ∑ e ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), eta_100 (D.map_111 (e + 1)) := by
        rw [hR]
        exact Finset.sum_congr rfl fun e _ => (h2 (e + 1)).symm
    _ = _ := by
      rw [D.sum_bound_of_nonzero_pair hq, fiber_eq_at_nonzero D _ hq, hR]
      simp [D]

theorem sum_relation_complexity {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.HasBoundedRelationComplexity (e + 1) = (isi_100 T.x₁ ^ 2 - isi_100 (T.valuation_estimate_of_local_coordinates.exi_107.exi_113 q) ^ 2) / 2 := by
  have h1 := sum_filtration_steps (T.bounded_integral_filtration.mono (by omega : T.R ≤ 3 * T.R))
  have h2 := T.valuation_estimate_of_local_coordinates.sum_bound_of_nonzero_pair hq
  rw [T.valuation_bound_eq_three_mul_radius] at h2
  have hm : ∑ v, (T.valuation_estimate_of_local_coordinates.z v).mul_volume_ball_le_lintegral_of_circle_average = T.x₁.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [Fin.sum_univ_three]
    show T.x₀.mul_volume_ball_le_lintegral_of_circle_average + T.x'.mul_volume_ball_le_lintegral_of_circle_average + T.x₁.mul_volume_ball_le_lintegral_of_circle_average = _
    linarith [T.action_values_add_eq_zero]
  simp only [HasBoundedRelationComplexity, Finset.sum_sub_distrib]
  rw [h1, h2, hm]
  push_cast
  ring

theorem exists_small_gradient_in_window {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.homogeneous_gradient_estimate (s₀ + a) (u + 1) ≤ (isi_100 T.x₁ ^ 2 - isi_100 (T.valuation_estimate_of_local_coordinates.exi_107.exi_113 q) ^ 2) / 2 := by
  refine exists_small_entry_of_triangle_sum_le T.scale_expression_nonneg hW hT ?_
  rw [← T.sum_relation_complexity hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun e he => T.relation_complexity_nonneg_1 (by
      simp only [Finset.mem_range] at he
      omega))
    (Finset.sum_le_sum fun t _ => ?_)
  exact (T.sum_gradient_mul_log_prime_le (t + 1)).trans_eq (by rw [add_assoc])

end ControlledDifferential
end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
