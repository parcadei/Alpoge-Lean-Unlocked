module
public import P.ExistsRationalIntertwinerOfWeightVanis_M45816
public import P.EvalAppendRenameRight_M50171
public import P.EventuallyExistsRatCombination_M90324
public import P.AbsEntryListProdLe_M07549

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
variable [w_arith.Pri_100.Ari_100]
open MetricCone
theorem _root_.w_arith.Pri_100.eventually_coefficient_and_scale_bounds : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ 1 / 100 ∧ (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [w_arith.Pri_100.eval_threshold_atom 10 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_le_scale_parameter 0 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s ht hl
  have h₀ : 0 ≤ (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) := sq_nonneg _
  have h₁ : (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ 1 / 100 :=
    calc (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(abs_entry_list_prod_le h₀ (by linarith)).trans h₁, ?_⟩
  rw [nonnegative_scale_3, Real.coe_toNNReal _ (by unfold specialize_at_vanishing_parameter; positivity), specialize_at_vanishing_parameter]
  nlinarith
theorem _root_.w_arith.Pri_100.sample_point_zero_set_bounds {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J,
    IntegralZeroSetBounds (field_sample_point (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.scale_cutoff_1 C₀)) s.J⁻¹ := by
  filter_upwards [w_arith.Pri_100.eventually_le_scale 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s blo_104 p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (sq_le_tuple_index h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.scale_cutoff_1 C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.scale_cutoff_1 C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.scale_cutoff_1 C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.scale_cutoff_1 C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.scale_cutoff_1 C₀ + 1 : ℕ) / (2 * s.J) + (s.scale_cutoff_1 C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast card_sample_fiber_le _ _ _ c) card
theorem _root_.w_arith.Pri_100.log_vanishing_bound_le (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k' ≤ k,
    100 * Real.log (s.hom_100 n C₀ k') ≤ (w_arith.Pri_100.hom_200 s) ^ 3 := by
  filter_upwards [w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega),
    w_arith.Pri_100.eval_threshold_atom (100 * (k * ((n + 4) * C₀ + 21) + 2)) (w_arith.Pri_100.linear_estimate_le_threshold n C₀ hm),
    w_arith.Pri_100.eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_le_scale 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 blo_104 k' hk
  have base : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := (one_le_pow₀ blo_104).trans (Nat.le_ceil _)
  have ten_101 : (1 : ℝ) ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k := one_le_pow₀ base
  have log_three_mul_bounds : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.hom_100 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * (w_arith.Pri_100.hom_200 s) :=
    calc Real.log (s.hom_100 n C₀ k') ≤ Real.log (3 * (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.hom_100]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.FinitePlacePairing n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.FinitePlacePairing]
      _ ≤ 2 * (w_arith.Pri_100.hom_200 s) + k * (((n + 4) * C₀ + 21) * (w_arith.Pri_100.hom_200 s)) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * (w_arith.Pri_100.hom_200 s) := by linarith
    _ ≤ (w_arith.Pri_100.hom_200 s) * (w_arith.Pri_100.hom_200 s) := by gcongr
    _ ≤ (w_arith.Pri_100.hom_200 s) ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem _root_.w_arith.Pri_100.log_tuple_power_le (n C₀ : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [w_arith.Pri_100.log_index_upper_bound,
    w_arith.Pri_100.aeval_bind_of_aeval_eq (n * (C₀ + 1)) 1 (w_arith.Pri_100.linear_bound_le_threshold n C₀) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds] with s h_le_8402 hl ⟨ht, _, blo_104⟩ p
  have h_le_2898 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (w_arith.Pri_100.hom_200 s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ ≤ (C₀ + 1) * (w_arith.Pri_100.hom_200 s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left h_le_8402 (by positivity)
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * (w_arith.Pri_100.hom_200 s)) := by gcongr
    _ ≤ s.J := by linarith
theorem _root_.w_arith.Pri_100.successive_vanishing_ratio_le (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k,
    ((s.scale_cutoff_1 C₀ + 1 : ℕ) * (s.hom_100 n C₀ k : ℝ)) / s.hom_100 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega),
    w_arith.Pri_100.eventually_le_scale 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s ⟨_, _, hb⟩ blo_104 k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ blo_104
  have base : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := (one_le_pow₀ blo_104).trans (Nat.le_ceil _)
  have ten_101 : (1 : ℝ) ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.scale_cutoff_1 C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.scale_cutoff_1 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have exi_138 : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.exists_valuation_adapted_coordinates n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.hom_100, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ k * s.exists_valuation_adapted_coordinates n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
theorem _root_.w_arith.Pri_100.uniform_small_parameter_bounds : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) = s.inu_100 16 ∧ s.inu_100 16 * s.lam ^ 4 ≤ 1 ∧ s.inu_100 16 ≤ 1 ∧ s.inu_100 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.inu_100 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.inu_100 16 ≤ 1 / 2 := by
  filter_upwards [w_arith.Pri_100.eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 80 60 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scaled_shift_le 324 4 11 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_scaled_shift_le 2 0 16 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s hl blo_104 h₁ h₂
  have pos : 0 < s.lam := by linarith
  have h_lt_25 : 0 < s.J := lt_of_lt_of_le (by positivity) blo_104
  have h_lt_852 : ∀ c, 0 < s.inu_100 c := fun c => by unfold Sc.inu_100; positivity
  have ti₁ : ∀ c, s.inu_100 c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.inu_100 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (h_lt_852 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.inu_100, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (h_lt_852 16).le]
theorem _root_.w_arith.Pri_100.prime_measure_scale_bound_1 (a : ℕ)
    (h_ne_zero_218 : 2 * a + 3 ≤ w_arith.Pri_100.Ari_100.al) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, 3 + 20 * √(2 * (w_arith.Pri_100.hom_200 s) ^ 2 * s.lam + 1) ≤ (w_arith.Pri_100.eval_append_rename_right s) a * s.lam := by
  filter_upwards [w_arith.Pri_100.aeval_bind_of_aeval_eq (43 ^ 2) (2 * (a + 1)) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds] with s h ⟨ht, hl, _⟩
  clear h_ne_zero_218
  have root : 43 * (w_arith.Pri_100.hom_200 s) ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ (w_arith.Pri_100.hom_200 s) * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : ((w_arith.Pri_100.hom_200 s) * √s.lam) ^ 2 = (w_arith.Pri_100.hom_200 s) ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * (w_arith.Pri_100.hom_200 s) ^ 2 * s.lam + 1) ≤ 2 * ((w_arith.Pri_100.hom_200 s) * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [w_arith.Pri_100.eval_append_rename_right, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (w_arith.Pri_100.hom_200 s) ^ a * (43 * ((w_arith.Pri_100.hom_200 s) * √s.lam)) := by gcongr; linarith
    _ = 43 * (w_arith.Pri_100.hom_200 s) ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
