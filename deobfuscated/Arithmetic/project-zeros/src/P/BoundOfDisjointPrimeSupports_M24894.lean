module

public import P.DiscretizedProfile_M23841
public import P.SliceMono_M12059

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.FieldMeasureComparison_1

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticLogBounds_1

section bounded_block_product_decomposition

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem matrix_vector_perturbation_expansion {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    indexed_sign_order (n := k) f h η r h β i j μ = local_weight_1 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal * coordinate_weight_family f h η β j μ := rfl

theorem local_weight_step_family (t : Fin N) (j : ℕ) (μ : ℝ) :
    local_weight_1 (n := k) f h η t j μ = ∑ k' : Fin k, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun K => f t K - k') h η j μ := by
  simp [local_weight_1, Finset.sum_apply]

theorem root_intervals_mono (g : ℤ → ℕ) {j' j : ℕ} (h_loc_15441 : j' ≤ j) (μ : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ ≤ RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j' μ := by
  unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num

theorem refined_interval_weight_le_one_1 (g : ℤ → ℕ) (j : ℕ) (μ : ℝ) : RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ ≤ 1 := by
  unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

theorem sign_order_mono {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j' j : ℕ} (h_loc_15441 : j' ≤ j) (μ : ℝ) :
    indexed_sign_order (n := k) f h η r h β i j μ ≤ indexed_sign_order (n := k) f h η r h β i j' μ := by
  rw [matrix_vector_perturbation_expansion, matrix_vector_perturbation_expansion, local_weight_step_family, local_weight_step_family]
  exact add_le_add (Finset.sum_le_sum fun k' _ => root_intervals_mono _ h_loc_15441 μ)
    (mul_le_mul_of_nonneg_left (root_intervals_mono _ h_loc_15441 μ) (by positivity))

theorem measure_coordinate_estimate (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {j : ℕ} {μ : ℝ} (eva_108 : indexed_sign_order (n := k) f h η r h β i j μ ≠ 0) :
    0 < μ ∧ j < k ∧ 0 ≤ galois_index_step h η μ ∧ (galois_index_step h η μ + 1) * η ≤ β₀ := by
  by_cases hμ : 0 < μ
  · by_cases hj : j < f β.1 (galois_index_step h η μ)
    · have hw := h_mem_156 β.1
      have hf : f β.1 (galois_index_step h η μ) ≠ 0 := by omega
      exact ⟨hμ, lt_of_lt_of_le hj (hw.1 _), (hw.2 _ hf).1, (hw.2 _ hf).2⟩
    · exfalso
      apply eva_108
      have hz : ∀ c : ℕ, ¬ j < f β.1 (galois_index_step h η μ) - c := fun c hc => hj (lt_of_lt_of_le hc (Nat.sub_le _ _))
      rw [matrix_vector_perturbation_expansion, local_weight_step_family]
      simp only [coordinate_weight_family, concatenate_intervals_apply hμ, RootEnumerationCertificate.exists_refined_invariant_approximation, hz, if_false, Finset.sum_const_zero, mul_zero, add_zero]
  · exfalso
    apply eva_108
    rw [matrix_vector_perturbation_expansion, local_weight_step_family]
    simp [RootEnumerationCertificate.concatenate_intervals, hμ, coordinate_weight_family]

theorem interval_weight_variation_bound (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {D : ℕ} (h_loc_7175 : η ≤ 1 / D) (j : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') (hK : galois_index_step h η μ' = galois_index_step h η μ) (hK0 : 0 ≤ galois_index_step h η μ)
    (h_loc_2817 : (galois_index_step h η μ + 1) * η ≤ β₀) :
    |(D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k)| ≤ 3 / 5 := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have corrected_block_eq_scaled_eval : local_weight_1 (n := k) f h η β.1 j μ' = local_weight_1 (n := k) f h η β.1 j μ := by
    rw [local_weight_step_family, local_weight_step_family]
    simp only [concatenate_intervals_apply hμ, concatenate_intervals_apply hμ', hK]
  have hb_eq : coordinate_weight_family f h η β j μ' = coordinate_weight_family f h η β j μ := by
    simp only [coordinate_weight_family, concatenate_intervals_apply hμ, concatenate_intervals_apply hμ', hK]
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (coordinate_weight_family f h η β j μ : ℝ) := NNReal.coe_nonneg _
  have hb1 : (coordinate_weight_family f h η β j μ : ℝ) ≤ 1 := by exact_mod_cast refined_interval_weight_le_one_1 _ j μ
  have hdiff : (indexed_sign_order (n := k) f h η r h β i j μ' : ℝ) - indexed_sign_order (n := k) f h η r h β i j μ =
      ((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal : ℝ)) * (coordinate_weight_family f h η β j μ : ℝ) := by
    rw [matrix_vector_perturbation_expansion, matrix_vector_perturbation_expansion, corrected_block_eq_scaled_eval, hb_eq]
    push_cast
    ring
  have hmem := galois_index_step_bounds hh hη hμ
  have h_loc_11548 := galois_index_step_bounds hh hη hμ'
  rw [hK] at h_loc_11548
  have h_loc_7218 : (0 : ℝ) ≤ (galois_index_step h η μ : ℝ) := by exact_mod_cast hK0
  have h_loc_511 : |μ' - μ| ≤ h * Real.exp ((galois_index_step h η μ + 1) * η) - h * Real.exp (galois_index_step h η μ * η) := by
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2, h_loc_11548.1, h_loc_11548.2]
  have h_le_2958 : η ≤ β₀ := by nlinarith
  have h_loc_12435 : (galois_index_step h η μ : ℝ) * η ≤ β₀ := by nlinarith
  have he1 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_pos hη] at this
    exact (le_abs_self _).trans this
  have h_le_5619 : Real.exp β₀ ≤ 1 + 2 * β₀ := by
    have := Real.abs_exp_sub_one_le (x := β₀) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ β₀ by linarith)] at this
    linarith [(le_abs_self (Real.exp β₀ - 1)).trans this]
  have h_le_1624 : Real.exp (galois_index_step h η μ * η) ≤ Real.exp β₀ := Real.exp_le_exp.2 h_loc_12435
  have h_loc_18428 : h * Real.exp ((galois_index_step h η μ + 1) * η) - h * Real.exp (galois_index_step h η μ * η) ≤
      h * (1 + 2 * β₀) * (2 * η) := by
    have hsplit : Real.exp ((galois_index_step h η μ + 1) * η) = Real.exp (galois_index_step h η μ * η) * Real.exp η := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have hlt_103 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    calc h * (Real.exp (galois_index_step h η μ * η) * Real.exp η) - h * Real.exp (galois_index_step h η μ * η)
        = h * Real.exp (galois_index_step h η μ * η) * (Real.exp η - 1) := by ring
      _ ≤ h * (1 + 2 * β₀) * (2 * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h_le_1624.trans h_le_5619) hh.le) he1 hlt_103 (by nlinarith)
  have hρ : |PrimeMeasureTheory.lie_representation_of_adjoint_generation r i| ≤ (r : ℝ) / 2 := by
    unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have mul_vec_mem_kernel : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have ha : |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)|
      ≤ 2 / (3 * h) * |μ' - μ| * ((r : ℝ) / 2) := by
    have heq : ((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)
        = -(2 / (3 * h)) * (μ' - μ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i := by
      field_simp
      ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (3 * h))]
    exact mul_le_mul_of_nonneg_left hρ (by positivity)
  have hs : |(indexed_sign_order (n := k) f h η r h β i j μ' : ℝ) - indexed_sign_order (n := k) f h η r h β i j μ| ≤ 34 * k * η := by
    rw [hdiff, abs_mul, abs_of_nonneg analytic_polynomial_condition_of_special_linear]
    have hmax : |((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal : ℝ))| ≤
        |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)| := by
      rw [Real.coe_toNNReal', Real.coe_toNNReal']
      exact abs_max_sub_max_le_abs _ _ _
    have com_102 : 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((50 * (k : ℝ)) / 2) =
        100 / 3 * (1 + 2 * β₀) * (k * η) := by
      field_simp
      ring
    have h_loc_9441 : 0 ≤ (k : ℝ) * η := by positivity
    calc _ ≤ |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)| * 1 :=
          mul_le_mul hmax hb1 analytic_polynomial_condition_of_special_linear (abs_nonneg _)
      _ ≤ 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((r : ℝ) / 2) := by
          rw [mul_one]
          refine ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_loc_511.trans h_loc_18428) (by positivity)) (by positivity))
      _ = 100 / 3 * (1 + 2 * β₀) * (k * η) := by rw [hr]; push_cast; exact com_102
      _ ≤ 34 * k * η := by nlinarith
  have h_le_6605 : (D : ℝ) * η ≤ 1 := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · simp [h0]
    · have hD0 : (0 : ℝ) < D := by exact_mod_cast h0
      have := (le_div_iff₀ hD0).1 h_loc_7175
      linarith
  have twisted_real_part_cosine_bound : (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) =
      (D / (64 * k)) * ((indexed_sign_order (n := k) f h η r h β i j μ' : ℝ) - indexed_sign_order (n := k) f h η r h β i j μ) := by ring
  rw [twisted_real_part_cosine_bound, abs_mul, abs_of_nonneg (by positivity)]
  calc (D : ℝ) / (64 * k) * |(indexed_sign_order (n := k) f h η r h β i j μ' : ℝ) - indexed_sign_order (n := k) f h η r h β i j μ| ≤ (D : ℝ) / (64 * k) * (34 * k * η) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 34 / 64 * (D * η) := by field_simp
    _ ≤ 3 / 5 := by nlinarith

theorem indexed_sign_order_bound (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (eva_108 : indexed_sign_order (n := k) f h η r h β i j μ ≠ 0) :
    j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) := by
  obtain ⟨hμ, hjk, hK0, h_loc_2817⟩ := measure_coordinate_estimate f h_mem_156 β i eva_108
  have hmem := galois_index_step_bounds hh hη hμ
  have h_loc_7218 : (0 : ℝ) ≤ (galois_index_step h η μ : ℝ) := by exact_mod_cast hK0
  refine ⟨hjk, ?_, ?_⟩
  · have : h ≤ h * Real.exp (galois_index_step h η μ * η) :=
      le_mul_of_one_le_right hh.le (Real.one_le_exp (by positivity))
    linarith [hmem.1]
  · exact hmem.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h_loc_2817) hh.le)

theorem sign_order_grid_bound (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (h_loc_7175 : η ≤ 1 / D) (n : ℕ) {j : ℕ} (hj : j < n) (μ : ℝ) (α : ℕ) :
    (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ = 1 ∧ (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ = 1) ∨
      (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ = 0 ∧ ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ = 0 ∨ ((α : ℝ) < (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2))) := by
  classical
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_comparison_of_local_data : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' h_loc_15441 => slice_mono matrix_comparison_of_local_data α (sign_order_mono f β i h_loc_15441 μ')
  have hle : ∀ j' μ', slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  by_cases hμ : 0 < μ
  · rw [concatenate_intervals_apply hμ]
    simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    by_cases hlt : j < discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n (galois_index_step h η μ)
    · left
      refine ⟨if_pos hlt, ?_⟩
      exact (window_condition_iff _ hanti hle hj _).1 hlt μ (galois_index_step_bounds hh hη hμ).1 (galois_index_step_bounds hh hη hμ).2
    · right
      refine ⟨if_neg hlt, ?_⟩
      by_cases hz : (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ = 0
      · exact Or.inl hz
      · right
        have hpos : (α : ℝ) < (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) := by
          by_contra hc
          apply hz
          unfold slice
          rw [Real.toNNReal_eq_zero.2 (by linarith)]
          simp
        have hsne : indexed_sign_order (n := k) f h η r h β i j μ ≠ 0 := by
          intro h0
          rw [h0] at hpos
          simp at hpos
          linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
        obtain ⟨-, -, hK0, h_loc_2817⟩ := measure_coordinate_estimate f h_mem_156 β i hsne
        have hnot : ¬ ∀ μ', h * Real.exp (galois_index_step h η μ * η) < μ' → μ' ≤ h * Real.exp ((galois_index_step h η μ + 1) * η) →
            (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ' = 1 := fun szp_100 => hlt ((window_condition_iff _ hanti hle hj _).2 szp_100)
        push_neg at hnot
        obtain ⟨μ', h1, h2, hne1⟩ := hnot
        have hμ' : 0 < μ' := lt_of_le_of_lt (by positivity) h1
        have hK' : galois_index_step h η μ' = galois_index_step h η μ := galois_index_step_invariant hh hη h1 h2
        have hx' : (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ' : ℝ) / (64 * k) < α + 1 := by
          by_contra hc
          apply hne1
          unfold slice
          have h_loc_21736 : (1 : ℝ≥0) ≤ Real.toNNReal ((D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - α) := by
            rw [← Real.toNNReal_one]
            exact Real.toNNReal_le_toNNReal (by linarith)
          exact min_eq_left h_loc_21736
        have wed_100 := interval_weight_variation_bound f hβ₀ hh hη hr hk β i h_loc_7175 j hμ hμ' hK' hK0 h_loc_2817
        rw [abs_le] at wed_100
        exact ⟨hpos, by linarith [wed_100.1, wed_100.2]⟩
  · right
    refine ⟨by simp [RootEnumerationCertificate.concatenate_intervals, hμ], Or.inl ?_⟩
    have hs0 : indexed_sign_order (n := k) f h η r h β i j μ = 0 := by
      by_contra h0
      exact hμ (measure_coordinate_estimate f h_mem_156 β i h0).1
    simp [slice, hs0]

theorem sign_order_grid_estimate (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_loc_7175 : η ≤ 1 / D) (n : ℕ) (analytic_bound_of_normalizer_reduction : k ≤ n) (α : ℕ) :
    integer_count_condition β₀ η k (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n) := by
  classical
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_comparison_of_local_data : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' h_loc_15441 => slice_mono matrix_comparison_of_local_data α (sign_order_mono f β i h_loc_15441 μ')
  have hle : ∀ j' μ', slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  have bounded_field_representation_one : ∀ (K : ℤ) (j : ℕ), (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) →
      (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ = 1) → j < k ∧ 0 ≤ K ∧ (K + 1) * η ≤ β₀ := by
    intro K j hP
    have hlt : h * Real.exp (K * η) < h * Real.exp ((K + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hh
    have h1 := hP _ hlt le_rfl
    have eva_108 : indexed_sign_order (n := k) f h η r h β i j (h * Real.exp ((K + 1) * η)) ≠ 0 := by
      intro h0
      rw [slice, h0] at h1
      simp at h1
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    obtain ⟨-, hjk, hK0, h_loc_2817⟩ := measure_coordinate_estimate f h_mem_156 β i eva_108
    rw [galois_index_step_invariant hh hη hlt le_rfl] at hK0 h_loc_2817
    exact ⟨hjk, hK0, h_loc_2817⟩
  constructor
  · intro K
    unfold discretized_profile
    refine (Finset.card_le_card (t := Finset.range k) fun j hj => ?_).trans (Finset.card_range k).le
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact (bounded_field_representation_one K j hj.2).1
  · intro K hK
    have h_loc_18405 : 0 < n := by omega
    have hpos : 0 < discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n K := Nat.pos_of_ne_zero hK
    have hP := (window_condition_iff _ hanti hle h_loc_18405 K).1 hpos
    exact ⟨(bounded_field_representation_one K 0 hP).2.1, (bounded_field_representation_one K 0 hP).2.2⟩

theorem sum_grid_indicator (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (j : ℕ) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  by_cases hc : j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀)
  · rw [if_pos hc, Finset.sum_boole, mul_one]
    exact_mod_cast card_intervals_containing_le_two _ D
  · rw [if_neg hc, mul_zero]
    refine (Finset.sum_eq_zero fun α _ => if_neg fun hα => hc ?_).le
    have eva_108 : indexed_sign_order (n := k) f h η r h β i j μ ≠ 0 := by
      intro h0
      have := hα.1
      rw [h0] at this
      simp at this
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    exact indexed_sign_order_bound f h_mem_156 hh hη β i eva_108

theorem integer_count_scale_estimate_1 (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_loc_7175 : η ≤ 1 / D) (n : ℕ) (analytic_bound_of_normalizer_reduction : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) -
        (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ)) ^ 2 ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  refine le_trans (Finset.sum_le_sum fun α _ => ?_) (sum_grid_indicator f h_mem_156 hh hη β i D j μ)
  have hS0 : (0 : ℝ) ≤ ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
  have hS1 : ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ ≤ 1)
  rcases sign_order_grid_bound f h_mem_156 hβ₀ hh hη hr hk β i h_loc_7175 n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, if_pos h2]
    push_cast
    nlinarith

theorem bound_of_disjoint_prime_supports (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_loc_7175 : η ≤ 1 / D) (n : ℕ) (analytic_bound_of_normalizer_reduction : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) ≤
      ∑ α ∈ Finset.range D, (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) +
        2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  have h_loc_5629 : ∀ α, ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) ≤ (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by
    intro α
    have hS1 : ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ ≤ 1)
    have hI0 : (0 : ℝ) ≤ (if (α : ℝ) < (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    rcases sign_order_grid_bound f h_mem_156 hβ₀ hh hη hr hk β i h_loc_7175 n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, if_pos h2]; push_cast; linarith
  calc ∑ α ∈ Finset.range D, ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ)
      ≤ ∑ α ∈ Finset.range D, ((RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0)) := Finset.sum_le_sum fun α _ => h_loc_5629 α
    _ = ∑ α ∈ Finset.range D, (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (indexed_sign_order (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (sum_grid_indicator f h_mem_156 hh hη β i D j μ)

end bounded_block_product_decomposition

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.FieldMeasureComparison_1
