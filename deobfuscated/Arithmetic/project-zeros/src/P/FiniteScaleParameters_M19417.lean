module

public import P.MatrixBoundsOfEntrywiseApprox_M59184

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

structure FiniteScaleParameters (s : Sc) (n C₀ p : ℕ) : Prop where
  scale_power_mul_succ_le : 10 ≤ s.J
  two_le_order : 2 ≤ s.t
  scale_error_le_fourth_pow : (n : ℝ) + 1 ≤ s.t
  scale_product_le_lambda : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  lift_le_mul_sq : 16 * s.lam ^ 2 * exists_integral_lift_of_integer s ≤ 1
  log_vanishing_bound_le_1 : ∀ k ≤ 2 * n + 51, Real.log (s.hom_100 n C₀ k) ≤ s.J
  log_prime_pow_le_sq : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.hom_100 n C₀ k : ℝ) * s.J ^ 5 ≤ s.hom_100 n C₀ (k + 1)
  sum_filtration_increments_mono : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.hom_100 n C₀ (k + 1)
  one_le_p : 1 ≤ p

theorem eventually_scale_pow_mul_le (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.lam ^ c * exists_integral_lift_of_integer s ≤ s.inu_100 c :=
  (eventually_bin_entropy_bound c).and (eventually_le_scale 0) |>.mono fun _ h =>
    h.1 _ _ (pow_nonneg (inv_nonneg.2 h.2) 3) le_rfl le_rfl

theorem exists_finite_scale_parameters_1 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, FiniteScaleParameters s n C₀ p.1 := by
  set M : ℝ := (n + 4) * C₀ + 21
  filter_upwards [eventually_le_scale 10, exists_smaller_range_sequence 4, eval_threshold_atom 4, eval_threshold_atom (n + 1), eval_threshold_atom (n * (C₀ + 1)),
    aeval_bind_of_aeval_eq (1 + (2 * n + 51) * M) 1, eventually_scale_pow_mul_le 2, eventually_pairing_and_power_bounds n (by omega : 1 ≤ C₀)]
    with s blo_104 hA h4 ht ht' hl hk ⟨hD1, analytic_norm_bound_eq, matrix_geometry_eq⟩ p
  obtain ⟨-, core_of_structural_hypotheses, h_le_2706⟩ := hA
  set B : ℝ := (s.exists_valuation_adapted_coordinates n C₀ : ℝ)
  have hJ1 : 1 ≤ s.J := by linarith
  have hJC : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJ1
  have hB : 6 * s.J ^ 5 ≤ B := le_trans (calc
    6 * s.J ^ 5 ≤ s.J ^ 15 * s.J ^ 5 := by
        gcongr; linarith [le_self_pow₀ hJ1 (by norm_num : 15 ≠ 0)]
    _ = 1 * s.J ^ 20 := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ (by linarith)) matrix_geometry_eq
  have hB1 : 1 ≤ B := by nlinarith [one_le_pow₀ (n := 5) hJ1]
  have log_height_le_of_size_bound : ∀ k, (s.hom_100 n C₀ k : ℝ) = B ^ k + 2 := fun k => by simp [Sc.hom_100, B]
  have mem_base_of_mem_dvr_localizations : 1 ≤ s.t := by linarith
  have htl' : s.t ≤ s.lam := le_trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)) core_of_structural_hypotheses
  refine ⟨by linarith, by linarith, by linarith, htl', ?_, ?_, fun k hk' => ?_, ?_, fun k => ?_,
    fun k => ?_, p.1.2.one_lt.le⟩
  · nlinarith [le_self_pow₀ (by linarith : 1 ≤ s.lam) (by norm_num : 4 ≠ 0),
      le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num : 4 ≠ 0)]
  · have := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) (by linarith) :
      s.lam⁻¹ ≤ 4⁻¹) 2
    unfold Sc.inu_100 at hk; nlinarith
  · have hD0 : 0 ≤ s.FinitePlacePairing n C₀ := by linarith
    have : s.lam ≤ s.J := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_le_2706
    rw [pow_one] at hl
    calc Real.log (s.hom_100 n C₀ k) ≤ Real.log (3 * B ^ k) :=
          Real.log_le_log (by rw [log_height_le_of_size_bound]; positivity)
            (by rw [log_height_le_of_size_bound]; linarith [one_le_pow₀ (n := k) hB1])
      _ = Real.log 3 + k * s.FinitePlacePairing n C₀ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; rfl
      _ ≤ s.t + (2 * n + 51) * (M * s.t) := by
          gcongr
          · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          · exact_mod_cast hk'
      _ ≤ s.J := by linarith
  · have mul_map_div_of_fixed : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
      calc Real.log (p.1 : ℕ) ≤ Real.log (2 * s.J ^ C₀) :=
          Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
        _ = Real.log 2 + C₀ * s.t := by
            rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; rfl
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    rw [Nat.cast_pow, Real.log_pow]; have : (n : ℝ) * (C₀ + 1) ≤ s.t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left mul_map_div_of_fixed (Nat.cast_nonneg n)]
  · rw [log_height_le_of_size_bound, log_height_le_of_size_bound, pow_succ B]
    have hx : 1 ≤ B ^ k := one_le_pow₀ hB1
    nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ B ^ k),
      mul_le_mul_of_nonneg_left hx (pow_pos (by linarith : 0 < s.J) 5).le]
  · calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5
          ≤ (2 * s.J ^ C₀) ^ 2 * (2 * s.J ^ C₀) ^ (n + 1) * s.J ^ 20 := by
          gcongr
          · nlinarith
          · exact p.2.2
          · norm_num
      _ = (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ B ^ (k + 1) + 2 := by linarith [le_self_pow₀ hB1 (by omega : k + 1 ≠ 0)]
      _ = _ := (log_height_le_of_size_bound _).symm

namespace FiniteScaleParameters
variable {s : Sc} {n C₀ p : ℕ} (h : FiniteScaleParameters s n C₀ p)
include h
theorem two_le_index : 2 ≤ s.J := by linarith [h.scale_power_mul_succ_le]
theorem eventually_lambda_pos : 0 < s.lam := by linarith [h.two_le_order, h.scale_product_le_lambda]
theorem finite_place_weight_eq_scale : (s.height_one_prime_weight : ℝ) = s.lam := Real.coe_toNNReal _ h.eventually_lambda_pos.le
theorem weight_pairing_bounds : 0 ≤ s.weight_pairing_of_twisted_conjugacy ∧ s.weight_pairing_of_twisted_conjugacy ≤ 1 := by
  have ht : 1 ≤ Real.log s.J := le_trans one_le_two h.two_le_order
  have : 0 ≤ (Real.log s.J)⁻¹ := inv_nonneg.2 (by linarith)
  exact ⟨pow_nonneg this 2, pow_le_one₀ this (inv_le_one_of_one_le₀ ht)⟩
theorem weight_pairing_le_twice_lambda : s.lam ≤ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam ∧ (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨e0, e1⟩ := h.weight_pairing_bounds
  have hl := h.eventually_lambda_pos
  rw [nonnegative_scale_3, specialize_at_vanishing_parameter, Real.coe_toNNReal _ (mul_nonneg hl.le (by linarith))]; constructor <;> nlinarith
theorem abs_entry_list_prod_le : det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ 1 := by
  obtain ⟨e0, e1⟩ := h.weight_pairing_bounds
  have hq : 0 < 1 - s.weight_pairing_of_twisted_conjugacy / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hq)).trans ?_
  rw [div_sub_one hq.ne', div_le_one hq]; linarith
theorem one_le_power_representation (r : ℕ) : 1 ≤ s.lie_representation_of_adjoint_generation r ∧ (s.lie_representation_of_adjoint_generation r : ℝ) = s.t ^ r := by
  have h1 : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.two_le_order])
  have h2 : (s.lie_representation_of_adjoint_generation r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (by linarith)
  exact ⟨by rw [← NNReal.coe_le_coe, h2, NNReal.coe_one]; exact h1, h2⟩
theorem four_mul_radius_mul_lift_le_one {ϱ : ℝ} (h_loc_1054 : ϱ ≤ 2 * s.lam) : 4 * ϱ * exists_integral_lift_of_integer s ≤ 1 := by
  have hk := integral_lift_nonneg s
  nlinarith [h.lift_le_mul_sq, mul_nonneg (sub_nonneg.2 h_loc_1054) hk,
    mul_nonneg (mul_nonneg h.eventually_lambda_pos.le hk) (by linarith [h.two_le_order, h.scale_product_le_lambda] : 0 ≤ 2 * s.lam - 1)]
theorem log_card_prime_power_le [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]; exact h.log_prime_pow_le_sq.trans h.sq_le
theorem log_card_residue_ring_le {k : ℕ} (hk : k ≤ 2 * n + 51) :
    Real.log (Fintype.card (ZMod (s.hom_100 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]; exact h.log_vanishing_bound_le_1 k hk
theorem height_lower_bound_matrix_log {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J ^ 5 := by have := h.two_le_index; positivity
  rwa [div_le_iff₀ hq, inv_pow, inv_mul_eq_div, le_div_iff₀ this]
theorem equivariant_prime_family_bound (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith [h.scale_power_mul_succ_le])
  have ist_101 : s.J⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) h.scale_power_mul_succ_le
  refine ⟨pow_nonneg i0 _, ?_⟩; rw [pow_succ]
  nlinarith [mul_nonneg (pow_nonneg i0 a) (by linarith : 0 ≤ 1 - 10 * s.J⁻¹)]
theorem prime_pow_le_succ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast h.one_le_p) n.le_succ
theorem prime_power_le_successor_bound (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.hom_100 n C₀ (k + 1) := by
  have : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith [h.scale_power_mul_succ_le])
  nlinarith [h.sum_filtration_increments_mono k, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)]
theorem prime_pow_div_vanishing_bound_le (k : ℕ) : (p : ℝ) ^ n / s.hom_100 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  have : 0 ≤ s.J ^ 5 := by have := h.two_le_index; positivity
  refine h.height_lower_bound_matrix_log (Nat.cast_pos.2 (NeZero.pos _)) ?_
  nlinarith [h.sum_filtration_increments_mono k, mul_le_mul_of_nonneg_right h.prime_pow_le_succ this,
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)) this]

end FiniteScaleParameters

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
