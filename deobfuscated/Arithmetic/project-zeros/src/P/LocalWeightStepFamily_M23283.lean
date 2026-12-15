module

public import P.SquareCornerBounds_M67794
public import P.DiscretizedProfile_M23841

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures.AdelicVolume_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

theorem measurable_concatenate (P : RootEnumerationCertificate) (h η : ℝ) (j : ℕ) : Measurable (RootEnumerationCertificate.concatenate_intervals P h η j) := by
  unfold RootEnumerationCertificate.concatenate_intervals
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

theorem concatenate_refinement_le_one (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ ≤ 1 := by
  unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

theorem concatenate_refinement_antitone (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η (j + 1) μ ≤ RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ := by
  unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> first | omega | simp

theorem concatenate_refinement_eq_zero (g : ℤ → ℕ) (h η : ℝ) {j : ℕ} (hj : ∀ t, g t ≤ j) (μ : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ = 0 := by
  unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs with h1 h2
  · exact absurd h2 (not_lt.2 (hj _))
  · rfl
  · rfl

theorem local_weight_step_family {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    local_weight_1 (n := n) f h η t j μ = ∑ k' : Fin n, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f t k - k') h η j μ := by
  simp [local_weight_1, Finset.sum_apply]

theorem local_weight_apply {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    local_weight_1 (n := n) f h η t j μ ≤ n := by
  rw [local_weight_step_family]
  calc ∑ k' : Fin n, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f t k - k') h η j μ
      ≤ ∑ h_arg_11156 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun _ _ => concatenate_refinement_le_one _ _ _ _ _
    _ = n := by simp

theorem coordinate_weight_support_1 {N n M k : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (β : Fin N × Fin n × Fin M) (h_mem_156 : integer_count_condition β₀ η k (f β.1)) (hβ₀ : β₀ ≤ 1 / 100) (j : ℕ) (μ : ℝ)
    (eva_108 : coordinate_weight_family f h η β j μ ≠ 0) : 0 < μ ∧ μ ≤ 3 * h := by
  unfold coordinate_weight_family RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation at eva_108
  split_ifs at eva_108 with hμ hj
  · refine ⟨hμ, ?_⟩
    have hft : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
      dsimp only at hj
      omega
    have h1 := (h_mem_156.2 _ hft).2
    have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
      have := Int.le_ceil (Real.log (μ / h) / η)
      push_cast
      linarith
    have h3 : Real.log (μ / h) ≤ 1 / 100 := by
      rw [div_le_iff₀ hη] at h2
      linarith
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hμ hh)
    rw [inv_div] at h4
    have abv_100 : 99 / 100 ≤ h / μ := by linarith
    rw [le_div_iff₀ hμ] at abv_100
    linarith
  · simp at eva_108
  · simp at eva_108

theorem adjoint_weight_le_radius (r : ℕ) (i : Fin (r + 1)) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (h_loc_12434 : μ ≤ 3 * h) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have mul_vec_mem_kernel : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hc1 : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ 2 * μ / (3 * h) := by positivity
  unfold ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hc0) (sub_nonneg.2 mul_vec_mem_kernel),
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hi)]

theorem prime_coordinate_estimate {ω : indexed_polynomial_family_parameter_condition} {n k N M r : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hW : com_125.pri_102)
    (hw : NumberFieldApproximationData ω n k f β₀ h η) (hk : 1 ≤ k) (hr : r = 50 * k) {P : Nat.Primes} (hP : P ∈ ω.S)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) :
    nonnegative_function_family_bound n (indexed_sign_order (n := k) f h η r h β i) ∧ ∀ m μ, (indexed_sign_order (n := k) f h η r h β i m μ : ℝ) ≤ 51 * k := by
  obtain ⟨hh, hη, -, analytic_bound_of_normalizer_reduction, h_mem_156, hβ₀, -, -⟩ := hw
  have hb1 : ∀ j μ, coordinate_weight_family f h η β j μ ≤ 1 := fun j μ => concatenate_refinement_le_one _ _ _ _ _
  have hbound : ∀ m μ, indexed_sign_order (n := k) f h η r h β i m μ ≤ ((51 * k : ℕ) : ℝ≥0) := by
    intro m μ
    unfold indexed_sign_order sign_order_of_profiles
    have hc := local_weight_apply (n := k) f h η β.1 m μ
    have hcb : ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal * coordinate_weight_family f h η β m μ ≤
        (r : ℝ≥0) := by
      by_cases hz : coordinate_weight_family f h η β m μ = 0
      · simp [hz]
      · obtain ⟨hμ, h_loc_12434⟩ := coordinate_weight_support_1 hh hη β (h_mem_156 β.1) hβ₀ m μ hz
        calc _ ≤ (r : ℝ≥0) * 1 := mul_le_mul' (adjoint_weight_le_radius r i hh hμ h_loc_12434) (hb1 m μ)
          _ = r := mul_one _
    calc _ ≤ (k : ℝ≥0) + (r : ℝ≥0) := add_le_add hc hcb
      _ = ((51 * k : ℕ) : ℝ≥0) := by rw [hr]; push_cast; ring
  refine ⟨⟨fun m => ?_, ⟨_, hbound⟩, fun m μ => ?_, fun m hm => ?_⟩, fun m μ => ?_⟩
  · unfold indexed_sign_order sign_order_of_profiles
    have commute_adjoin_of_commute_pow : Measurable (local_weight_1 (n := k) f h η β.1 m) := by
      have : local_weight_1 (n := k) f h η β.1 m =
          fun μ => ∑ k' : Fin k, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun t => f β.1 t - k') h η m μ := by
        funext μ
        exact local_weight_step_family _ _ _ _ _ _
      rw [this]
      exact Finset.measurable_sum _ fun _ _ => measurable_concatenate _ _ _ _
    have dedekind_bound_of_eliminant : Measurable (coordinate_weight_family f h η β m) := measurable_concatenate _ _ _ _
    have co_mul_vec_eq_map_of_real_mul_vec : Measurable fun μ : ℝ =>
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal :=
      (measurable_const.add ((measurable_const.sub
        ((measurable_const.mul measurable_id).div_const _)).mul_const _)).real_toNNReal
    exact commute_adjoin_of_commute_pow.add (co_mul_vec_eq_map_of_real_mul_vec.mul dedekind_bound_of_eliminant)
  · unfold indexed_sign_order sign_order_of_profiles
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (concatenate_refinement_antitone _ _ _ _ _) (zero_le))
    rw [local_weight_step_family, local_weight_step_family]
    exact Finset.sum_le_sum fun _ _ => concatenate_refinement_antitone _ _ _ _ _
  · funext μ
    unfold indexed_sign_order sign_order_of_profiles
    have hz : ∀ c : ℕ, ∀ t, f β.1 t - c ≤ m := fun c t =>
      le_trans (Nat.sub_le _ _) (le_trans ((h_mem_156 β.1).1 t) (le_trans analytic_bound_of_normalizer_reduction hm))
    have analytic_polynomial_condition_of_special_linear : coordinate_weight_family f h η β m μ = 0 := concatenate_refinement_eq_zero _ _ _ (hz _) _
    have hc0 : local_weight_1 (n := k) f h η β.1 m μ = 0 := by
      rw [local_weight_step_family]
      exact Finset.sum_eq_zero fun c _ => concatenate_refinement_eq_zero _ _ _ (hz c) _
    simp [analytic_polynomial_condition_of_special_linear, hc0]
  · have := hbound m μ
    have h' : (indexed_sign_order (n := k) f h η r h β i m μ : ℝ) ≤ ((51 * k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'

theorem slice_nonneg_and_le_one {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (D : ℕ) {Θ : ℝ} (hΘ : 0 < Θ) (α : ℕ) :
    nonnegative_function_family_bound n (slice D Θ a α) ∧ ∀ m μ, slice D Θ a α m μ ≤ 1 := by
  obtain ⟨hm, -, hanti, house_zero_2⟩ := ha
  have hle : ∀ m μ, slice D Θ a α m μ ≤ 1 := fun m μ => min_le_left _ _
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm' => ?_⟩, hle⟩
  · unfold slice
    exact measurable_const.min
      (((measurable_const.mul (hm m).coe_nnreal_real).div_const Θ).sub_const _).real_toNNReal
  · unfold slice
    refine min_le_min_left _ (Real.toNNReal_le_toNNReal ?_)
    have h1 : (a (m + 1) μ : ℝ) ≤ a m μ := by exact_mod_cast hanti m μ
    have h2 : (D : ℝ) * a (m + 1) μ ≤ D * a m μ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 := div_le_div_of_nonneg_right h2 hΘ.le
    linarith
  · funext μ
    simp [slice, house_zero_2 m hm']

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures.AdelicVolume_2
