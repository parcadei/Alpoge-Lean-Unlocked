module
public import P.FiniteMeasureScaleBounds_M03453
public import P.InvMemAndExistsLift_M98280
public import P.NonnegativeBoundProfile_M19487
public import P.FamilyBoundSmulOfLe_M32778
public import P.ConcatenateIntervalsBound_M72443
public import P.AdmissibleWeightDecay_M66593
public import P.RootCertificateAffineRelations_M94009

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

section rational_matrix_bound_3

variable {r : ℕ}

private theorem prime_weight_term_nonneg (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ prime_weight_term a b j μ := le_max_left _ _

private theorem prime_weight_term_le {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : prime_weight_term a b j μ ≤ 3 * a * b j μ := by
  unfold prime_weight_term
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

private theorem tent_profile_lipschitz {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have coefficient_linear_map_3 : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, h_loc_21736⟩ | ⟨h1, h_loc_21736⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := coefficient_linear_map_3

private theorem prime_weight_term_comparison {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + prime_weight_term a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + prime_weight_term a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := tent_profile_lipschitz ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (prime_weight_term a b j' μ - prime_weight_term a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(prime_weight_term a b j' μ - prime_weight_term a b j μ) * ρ| := le_abs_self _
      _ = |prime_weight_term a b j' μ - prime_weight_term a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

private theorem abs_adjoint_weight_le_half (i : Fin (r + 1)) : |PrimeMeasureTheory.lie_representation_of_adjoint_generation r i| ≤ r / 2 := by
  unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

end rational_matrix_bound_3

private theorem nonnegative_family_bound_mono {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound m b) (hmn : m ≤ n) :
    com_125.nonnegative_function_family_bound n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun j hj => hb.2.2.2 j (hmn.trans hj)⟩

private theorem sign_order_data_condition {n r : ℕ} {a : ℝ} (ha : 0 ≤ a) {b c : ℕ → ℝ → ℝ≥0} (h_le_3715 : com_125.nonnegative_function_family_bound n b)
    (h_mem_621 : com_125.nonnegative_function_family_bound n c) (hb1 : ∀ m μ, b m μ ≤ 1) (hcf : ∀ m μ, b m μ + c (m + 1) μ ≤ c m μ) :
    sign_order_condition_1 n (sign_order_data_of_two_families r a b c) := by
  obtain ⟨dedekind_bound_of_eliminant, ⟨block_fractional_action, h_loc_7283⟩, hba, hbz⟩ := h_le_3715
  obtain ⟨commute_adjoin_of_commute_pow, ⟨Int_101, hBc⟩, hca, hcz⟩ := h_mem_621
  intro i
  refine ⟨fun m => ?_, ⟨(3 * a * (Int_101 + r / 2) + 6 * a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := dedekind_bound_of_eliminant m
    have hc := commute_adjoin_of_commute_pow m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * a)))
    unfold prime_weight_term
    fun_prop
  · simp only [sign_order_data_of_two_families, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (c m μ : ℝ) ≤ Int_101 := by exact_mod_cast hBc m μ
      have h_loc_12395 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have hg0 := prime_weight_term_nonneg a b m μ
      have hg := prime_weight_term_le ha b m μ
      have hρ := (abs_le.mp (abs_adjoint_weight_le_half (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : prime_weight_term a b m μ * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ≤ prime_weight_term a b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : prime_weight_term a b m μ * (r / 2) ≤ 3 * a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : a * c m μ ≤ a * Int_101 := mul_le_mul_of_nonneg_left hc ha
      have h4 : a * r * b m μ ≤ a * r * 1 := mul_le_mul_of_nonneg_left h_loc_12395 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ a * r := mul_nonneg ha hr
      linarith
    · exact zero_le
  · simp only [sign_order_data_of_two_families, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h_loc_22643 : (b m μ : ℝ) + c (m + 1) μ ≤ c m μ := by exact_mod_cast hcf m μ
      have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have h := prime_weight_term_comparison (r := r) ha b (hba m μ) (abs_adjoint_weight_le_half i)
      nlinarith
    · exact le_refl _
  · funext μ
    have analytic_polynomial_condition_of_special_linear : b m μ = 0 := by simp [hbz m hm]
    have hc0 : c m μ = 0 := by simp [hcz m hm]
    have hg : prime_weight_term a b m μ = 0 := by
      unfold prime_weight_term
      rw [analytic_polynomial_condition_of_special_linear]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [sign_order_data_of_two_families, Set.indicator, Pi.zero_apply]
    rw [hg, analytic_polynomial_condition_of_special_linear, hc0]
    simp

theorem finite_family_scale_estimate_1 : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    (∀ α j k, (h_loc_23096 α j k : ℝ) ≤ r * ((h_loc_23096 α j k : ℝ) - h_loc_23096 α (j + 1) k)) →
    (∀ α j k, h_loc_23096 α j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ α.2 j k) → (∀ α j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → h_loc_23096 α j k = 0) →
    (∀ x : AdmissibleScale Φ β r, com_125.nonnegative_function_family_bound sc.n (ResidueMeasure_9.inv_mem_and_exists_lift h η β r h_loc_23096 x)) ∧
    (∀ α, sign_order_condition_1 sc.n (sign_order_data_of_two_families (coordinates_of_weight_operator β r) (scale_by_seven_fifths h) ((h_loc_23096 α).concatenate_intervals h η) (RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 α j k) h η))) ∧
    (∀ α, sign_order_condition_1 sc.n (fun l : Fin (coordinates_of_weight_operator β r + 1) => (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 (α, l)).concatenate_intervals h η)) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc h_loc_23096 hN hR hst hle hoff
  have hrn : r ≤ sc.n := hR.r_le
  have h_loc_2816 : ∀ α, (h_loc_23096 α).AffineRelationSystem r k₀ (integer_threshold η) := fun α =>
    admissible_weight_decay hN (hst α) (hle α) (hoff α)
  refine ⟨fun x => ?_, fun α => ?_, fun α l => ?_⟩
  · exact PrimeIntegrability_1.family_bound_smul_of_le (RootEnumerationCertificate.concatenate_intervals_bound_1 (h_loc_2816 x.1) h η) hrn _
  · have hc : RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 α j k) h η = (r : ℝ≥0) • (h_loc_23096 α).concatenate_intervals h η := by
      funext j μ
      simp only [RootEnumerationCertificate.concatenate_intervals, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hc]
    refine sign_order_data_condition (by unfold scale_by_seven_fifths; linarith [hN.h_pos])
      (nonnegative_family_bound_mono (RootEnumerationCertificate.concatenate_intervals_bound_1 (h_loc_2816 α) h η) hrn)
      (PrimeIntegrability_1.family_bound_smul_of_le (RootEnumerationCertificate.concatenate_intervals_bound_1 (h_loc_2816 α) h η) hrn _) (fun m μ => ?_) (fun m μ => ?_)
    · simp only [RootEnumerationCertificate.concatenate_intervals]
      split_ifs
      · exact (h_loc_2816 α).2.1 _ _
      · exact zero_le_one
    · simp only [RootEnumerationCertificate.concatenate_intervals, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · have hs := hst α m (⌈Real.log (μ / h) / η⌉ - 1)
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith
      · simp
  · exact nonnegative_family_bound_mono (RootEnumerationCertificate.concatenate_intervals_bound_1 (threshold_affine_relation hN (h_loc_2816 α) (Nat.lt_succ_iff.mp l.isLt)) h η) hrn

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4
