module
public import P.ScaleFactor_M09715
public import P.PrimeFamilyEstimate_M49943

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem auxiliary_profile_one (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) :
    exists_uniform_auxiliary_parameters γ e 1 = profile_sequence fun μ => (max (max (γ μ) 0 / 2 - e) 0 / 2).toNNReal := by
  have hz : max (-e) 0 = 0 := max_eq_right (neg_nonpos.mpr he)
  funext i μ
  rcases i with _ | i
  · simp [exists_uniform_auxiliary_parameters, profile_sequence, RealMeasure_1.exists_uniform_auxiliary_parameters, RealMeasure_1.exists_aeval_compatible_specialization, RealMeasure_1.function_adjusted_bound, RealMeasure_1.adjusted_scale_bound, RealMeasure_1.weighted_sequence_term, hz]
  · simp [exists_uniform_auxiliary_parameters, profile_sequence, RealMeasure_1.exists_uniform_auxiliary_parameters, RealMeasure_1.exists_aeval_compatible_specialization, RealMeasure_1.function_adjusted_bound, RealMeasure_1.adjusted_scale_bound, RealMeasure_1.weighted_sequence_term, hz]

theorem scale_factor_le_one_1 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (homogeneous_pred : 0 < lam) (μ : ℝ) :
    scale_factor k lam μ ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : μ * k / lam = μ / lam * k := by ring
  have e2 : 2 * μ / lam = 2 * (μ / lam) := by ring
  unfold scale_factor
  rw [e1, e2]
  rcases le_or_gt 0 μ with hμ | hμ
  · have := min_le_left 1 (μ / lam * k)
    have : 0 ≤ μ / lam := div_nonneg hμ homogeneous_pred.le
    linarith
  · have := min_le_right 1 (μ / lam * k)
    have ht : μ / lam < 0 := div_neg_of_neg_of_pos hμ homogeneous_pred
    nlinarith

theorem half_le_scale_factor {k : ℕ} (hk : (16 : ℝ) ≤ k) {l μ : ℝ} (hl : 0 < l)
    (hμ : μ ∈ Set.Icc (l / 2) (2 * l)) : 1 / 2 ≤ scale_factor k (8 * l) μ := by
  obtain ⟨h1, h2⟩ := hμ
  have stable_subspace_of_commuting_span : min 1 (μ * k / (8 * l)) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ μ)]
  unfold scale_factor
  rw [stable_subspace_of_commuting_span]
  have : 2 * μ / (8 * l) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem profile_bound_of_measurable_bounded {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {g : ℝ → ℝ≥0} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (h_le_8841 : ∀ μ, (g μ : ℝ) ≤ M) (submodule_integrality : M ≤ S) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    prime_family_estimate ω S n (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence g) := by
  unfold prime_family_estimate nonnegative_function_family_bound
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨⟨M, hM⟩, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun _ m μ => ?_⟩, by simpa using hS, hP⟩
  · simp only [profile_sequence]
    split_ifs
    · exact hg
    · exact measurable_const
  · simp only [profile_sequence]
    split_ifs
    · exact NNReal.coe_le_coe.mp (h_le_8841 μ)
    · exact zero_le
  · simp [profile_sequence]
  · have : m ≠ 0 := by omega
    simp [profile_sequence, this]
  · simp only [profile_sequence]
    split_ifs
    · exact (h_le_8841 μ).trans submodule_integrality
    · simp only [Pi.zero_apply, NNReal.coe_zero]
      linarith

theorem truncated_scale_le_quarter {k : ℕ} (hk : (16 : ℝ) ≤ k) {l : ℝ} (hl : 0 < l) :
    Measurable (fun μ => (max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) ∧
    (∀ μ, ((max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) ≤ 1 / 4) ∧
    ∀ μ ∈ Set.Icc (l / 2) (2 * l),
      (1 : ℝ) / 16 ≤ ((max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) := by
  have val_151 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have h_le_3720 : Measurable (scale_factor k (8 * l)) := by
    unfold scale_factor
    fun_prop
  have hgr : ∀ μ, ((max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) =
      max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2 := fun μ =>
    Real.coe_toNNReal _ (div_nonneg (le_max_right _ _) (by norm_num))
  refine ⟨by fun_prop, fun μ => ?_, fun μ hμ => ?_⟩
  · rw [hgr]
    have h1 := scale_factor_le_one_1 val_151 (by linarith : (0 : ℝ) < 8 * l) μ
    have h2 : max (scale_factor k (8 * l) μ) 0 ≤ 1 := max_le h1 zero_le_one
    have h3 : max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 ≤ 3 / 8 :=
      max_le (by linarith) (by norm_num)
    linarith
  · rw [hgr]
    have h1 := half_le_scale_factor hk hl hμ
    have h2 : 1 / 2 ≤ max (scale_factor k (8 * l) μ) 0 := le_max_of_le_left h1
    have h3 : 1 / 8 ≤ max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 :=
      le_max_of_le_left (by linarith)
    linarith

theorem exists_scale_index {S l : ℝ} (c : ℕ) (hS : 100 ≤ S) (hl : S ^ (c * c + 4 * c + 40) ≤ l) :
    ∃ k : ℕ, (16 : ℝ) ≤ k ∧ S ^ c ≤ k ∧ ((k : ℝ) * S) ^ c ≤ 8 * l / k := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have ten_101 : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have h_loc_7240 : S ≤ l := by simpa using ten_101 1 (by omega)
  refine ⟨⌈S ^ (c + 1)⌉₊, ?_⟩
  have h_loc_12623 : S ≤ S ^ (c + 1) := le_self_pow₀ hS1 (by omega)
  have h_mem_802 : S ^ (c + 1) ≤ (⌈S ^ (c + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have valuation_condition_of_analytic_hypotheses : (⌈S ^ (c + 1)⌉₊ : ℝ) ≤ S ^ (c + 2) := by
    have := Nat.ceil_lt_add_one (pow_nonneg hS0 (c + 1))
    have e : S ^ (c + 2) = S ^ (c + 1) * S := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hS (pow_nonneg hS0 (c + 1)), one_le_pow₀ (n := c + 1) hS1]
  have matrix_comparison_of_local_data : (0 : ℝ) < ⌈S ^ (c + 1)⌉₊ := by linarith
  refine ⟨by linarith, (pow_le_pow_right₀ hS1 (by omega : c ≤ c + 1)).trans h_mem_802, ?_⟩
  rw [le_div_iff₀ matrix_comparison_of_local_data]
  have h1 : (⌈S ^ (c + 1)⌉₊ : ℝ) * S ≤ S ^ (c + 3) := by
    have e : S ^ (c + 3) = S ^ (c + 2) * S := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses hS0
  have h2 : ((⌈S ^ (c + 1)⌉₊ : ℝ) * S) ^ c ≤ S ^ ((c + 3) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg matrix_comparison_of_local_data.le hS0) h1 c
  have h3 := mul_le_mul h2 valuation_condition_of_analytic_hypotheses matrix_comparison_of_local_data.le (pow_nonneg hS0 _)
  have h4 : S ^ ((c + 3) * c) * S ^ (c + 2) ≤ l := by
    rw [← pow_add]
    exact ten_101 _ (by nlinarith)
  linarith

theorem polynomial_error_le_both_bounds {S G L l : ℝ} (c : ℕ) (hS : 40000 ≤ S) (hL2 : 2 ≤ L) (h_loc_3728 : 100 * L ≤ S)
    (hl : S ^ (c * c + 4 * c + 40) ≤ l) (h_lt_43 : l ^ 4 ≤ G) :
    12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ G ∧
      12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ l * L ^ (c * c + 4 * c + 40) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have h_lt_325 : 0 ≤ L := by linarith
  have ten_101 : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have h_loc_7240 : S ≤ l := by simpa using ten_101 1 (by omega)
  have hlo_200 : 0 < l := by linarith
  have coefficient_norm_4 : 1 ≤ L ^ (c + 1) := one_le_pow₀ (by linarith)
  have h_le_477 : l ≤ l * L ^ (c + 1) := le_mul_of_one_le_right hlo_200.le coefficient_norm_4
  have h_loc_21390 : L ^ (c + 1) ≤ S ^ (c + 1) := pow_le_pow_left₀ h_lt_325 (by linarith) _
  have hS2 : (12800 : ℝ) ≤ S ^ 2 := by nlinarith
  have h_loc_3500 : 12800 * L ^ (c + 1) ≤ l := by
    calc 12800 * L ^ (c + 1) ≤ S ^ 2 * S ^ (c + 1) := mul_le_mul hS2 h_loc_21390 (pow_nonneg h_lt_325 _) (by positivity)
      _ = S ^ (c + 3) := by ring
      _ ≤ l := ten_101 _ (by nlinarith)
  have h_le_6153 : 4 * S ^ 30 ≤ l := by
    calc 4 * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0 30)
      _ = S ^ 31 := by ring
      _ ≤ l := ten_101 _ (by nlinarith)
  constructor
  · have h1 : 12800 * (l * L ^ (c + 1)) ≤ l * l := by
      have := mul_le_mul_of_nonneg_left h_loc_3500 hlo_200.le
      linarith
    have h2 : l * l + l ≤ l ^ 4 := by
      have e : l ^ 4 = (l * l) * (l * l) := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ l * l by nlinarith) (by positivity : (0 : ℝ) ≤ l * l)]
    linarith
  · have h_loc_16413 : L ^ (c + 1) * 16384 ≤ L ^ (c * c + 4 * c + 40) := by
      have e : L ^ (c * c + 4 * c + 40) = L ^ (c + 1) * L ^ (c * c + 3 * c + 39) := by
        rw [← pow_add]
        congr 1
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h_lt_325 _)
      calc (16384 : ℝ) = 2 ^ 14 := by norm_num
        _ ≤ L ^ 14 := pow_le_pow_left₀ (by norm_num) hL2 14
        _ ≤ L ^ (c * c + 3 * c + 39) := pow_le_pow_right₀ (by linarith) (by nlinarith)
    have h1 : (l * L ^ (c + 1)) * 16384 ≤ l * L ^ (c * c + 4 * c + 40) := by
      calc (l * L ^ (c + 1)) * 16384 = l * (L ^ (c + 1) * 16384) := by ring
        _ ≤ l * L ^ (c * c + 4 * c + 40) := mul_le_mul_of_nonneg_left h_loc_16413 hlo_200.le
    linarith

theorem prime_parameter_log_bound {ω : indexed_polynomial_family_parameter_condition} {S L : ℝ} {Y q : ℕ} [NeZero q] (hS : 40000 ≤ S) (hL2 : 2 ≤ L)
    (special_linear : Real.log S ≤ L) (h_loc_3728 : 100 * L ≤ S) (h_le_6454 : (1 : ℝ) ≤ Y) (h_loc_3706 : Real.log Y ≤ L)
    (h_mem_2143 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y) (h_loc_433 : Real.log q ≤ L) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (∀ m ≤ 13, EncodingSizeBounds ω S m (fun _ : Unit => Q)) ∧
      (∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q) ∧ (q : ℝ) * S ^ 20 ≤ Q ∧ Real.log Q ≤ 100 * L := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have h_loc_13118 : Y ≠ 0 := by rintro rfl; norm_num at h_le_6454
  have hs0 : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hsS : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have det_eq_weight_two_minor : (⌈S⌉₊ : ℝ) ≤ 2 * S := by linarith [Nat.ceil_lt_add_one hS0]
  have hs1 : (1 : ℝ) ≤ ⌈S⌉₊ := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = q * (8 * (2 * Y) ^ 13 * ⌈S⌉₊ ^ 40) := ⟨_, rfl⟩
  have h_loc_16921 : (Q : ℝ) = q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40) := by rw [hQ]; push_cast; ring
  refine ⟨Q, by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne q) (Nat.mul_ne_zero
    (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by omega))) (pow_ne_zero _ (by omega))), ?_⟩
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_lt_248 : (1 : ℝ) ≤ 2 * Y := by linarith
  have hA : (0 : ℝ) < (2 * Y) ^ 13 := pow_pos (by linarith) 13
  have hB : (0 : ℝ) < (⌈S⌉₊ : ℝ) ^ 40 := pow_pos (by linarith) 40
  have h_loc_24118 := one_le_pow₀ (n := 13) h_lt_248
  have h_loc_10626 := one_le_pow₀ (n := 40) hs1
  have hM1 : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by nlinarith
  have h_loc_19743 := mul_le_mul_of_nonneg_right tangent_size_one_of_height_axioms (by linarith : (0 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)
  have hAB := mul_pos hA hB
  have h_loc_6700 : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 40 :=
    (pow_le_pow_left₀ hS0 hsS 20).trans (pow_le_pow_right₀ hs1 (by norm_num))
  have h_le_2247 : S ^ 40 ≤ (⌈S⌉₊ : ℝ) ^ 40 := pow_le_pow_left₀ hS0 hsS 40
  have h_loc_2990 : Real.log (q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)) ≤ 100 * L := by
    have h_loc_9582 : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_le_928 : Real.log (2 * Y) ≤ 1 + L := by
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < Y).ne']
      linarith
    have exists_bounded_automorphy_factor_1 : Real.log (⌈S⌉₊ : ℝ) ≤ 1 + L := by
      have := Real.log_le_log (by linarith) det_eq_weight_two_minor
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < S).ne'] at this
      linarith
    rw [Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by linarith : (0 : ℝ) < 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40).ne',
      Real.log_mul (mul_pos (by norm_num) hA).ne' hB.ne', Real.log_mul (by norm_num) hA.ne', Real.log_pow,
      Real.log_pow]
    push_cast
    linarith
  refine ⟨fun m hm => ?_, fun P hP => ?_, ?_, by rw [h_loc_16921]; exact h_loc_2990⟩
  · unfold EncodingSizeBounds
    intro α
    dsimp only
    rw [h_loc_16921]
    refine ⟨by linarith, fun P hP => ?_⟩
    have h1 : ((P : ℕ) : ℝ) ^ m ≤ (2 * Y) ^ 13 :=
      (pow_le_pow_left₀ (by positivity) (h_mem_2143 P hP) m).trans (pow_le_pow_right₀ h_lt_248 hm)
    have h2 := mul_le_mul h1 h_loc_6700 (pow_nonneg hS0 20) hA.le
    linarith
  · have h1 : ((P : ℕ) : ℝ) ≤ (2 * Y) ^ 13 := (h_mem_2143 P hP).trans (le_self_pow₀ h_lt_248 (by norm_num))
    have h2 := mul_le_mul h1 h_le_2247 (pow_nonneg hS0 40) hA.le
    rw [h_loc_16921, pow_one]
    linarith
  · rw [h_loc_16921]
    have h_loc_9582 : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 := by linarith
    have hX : S ^ 20 ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by
      nlinarith [mul_le_mul_of_nonneg_right h_loc_9582 hB.le]
    exact mul_le_mul_of_nonneg_left hX (by linarith)

end com_125

