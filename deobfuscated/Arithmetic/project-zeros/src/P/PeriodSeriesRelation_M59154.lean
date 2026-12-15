module

public import P.SmoothMollifierCommutatorDerivBound_M36208
public import P.WeightedFiberComparison_M05796
public import P.FieldExtensionBoundEq_M74969
public import P.WtNonneg_M50535
public import P.ExistsLargeParameterThreshold_M41560
public import P.EventuallyUniformGaloisEstimate_M48618
public import P.ComplexScaleEstimate_M69840

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteGrowthBounds

open ExtendedRiemannHypothesis_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

theorem error_le_inv_two_pow {A x η : ℝ} (hA : 0 ≤ A) (hx : (2 : ℝ) ^ 11 ≤ x) (hη : η ≤ x ^ (-(2 * A + 8))) :
    η ≤ 1 / (2 : ℝ) ^ quartic_coordinate A x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hg := local_sum_add_base_le_bound.two_pow_quartic_coordinate_le hA hx1
  have h1 : (2 : ℝ) ^ quartic_coordinate A x ≤ x ^ (2 * A + 8) := by
    have e : x ^ (2 * A + 8) = x * x ^ (2 * A + 7) := by
      rw [show (2 * A + 8 : ℝ) = 1 + (2 * A + 7) by ring, Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    exact le_trans hg (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _))
  rw [Real.rpow_neg hx0.le] at hη
  rw [one_div]
  exact le_trans hη (inv_anti₀ (by positivity) h1)

theorem period_series_relation {x A aQ c₀ P m G : ℝ} (hx : 2 ≤ x) (hc₀ : 0 ≤ c₀)
    (hP : P ≤ x ^ aQ) (hm0 : 0 ≤ m) (hm : m ≤ 51 * x) (hne_106 : 0 ≤ G) (hG : G ≤ 2 ^ 11 * x ^ (2 * A + 7)) :
    P * m * G ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)
  have h2 : (2 : ℝ) ^ 17 ≤ x ^ (17 : ℝ) := by
    rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hx 17
  have h3 : 1 ≤ x ^ (3 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ (3 * c₀) * x ^ (17 : ℝ) * (x ^ |aQ| * x ^ (1 : ℝ) * x ^ (2 * A + 7)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  rw [e, Real.rpow_one]
  have hu : 0 ≤ x ^ |aQ| * x * x ^ (2 * A + 7) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hx0.le) (Real.rpow_nonneg hx0.le _)
  have polynomial_criterion_of_level_bounds : (51 * 2 ^ 11 : ℝ) ≤ x ^ (3 * c₀) * x ^ (17 : ℝ) := by
    have := mul_le_mul h3 h2 (by norm_num) (Real.rpow_nonneg hx0.le _)
    linarith
  calc P * m * G ≤ x ^ |aQ| * (51 * x) * (2 ^ 11 * x ^ (2 * A + 7)) :=
        mul_le_mul (mul_le_mul (le_trans hP h1) hm hm0 (Real.rpow_nonneg hx0.le _)) hG hne_106
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith))
    _ = (51 * 2 ^ 11) * (x ^ |aQ| * x * x ^ (2 * A + 7)) := by ring
    _ ≤ (x ^ (3 * c₀) * x ^ (17 : ℝ)) * (x ^ |aQ| * x * x ^ (2 * A + 7)) :=
        mul_le_mul_of_nonneg_right polynomial_criterion_of_level_bounds hu

theorem branched_fiber_bound_le_rpow {x c₀ aQ A : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) {N n M : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hP : ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ) :
    (x ^ c₀) ^ 3 / (eventual_branched_fiber_bound N n M : ℝ) ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have hP0 : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by linarith
  have ha : (eventual_branched_fiber_bound N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold eventual_branched_fiber_bound; exact Real.coe_toNNReal _ (Real.rpow_nonneg hP0.le _)
  have ha' : ((N * n * M : ℕ) : ℝ)⁻¹ ≤ (eventual_branched_fiber_bound N n M : ℝ) := by
    rw [ha, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have h_lt_942 : 0 < (eventual_branched_fiber_bound N n M : ℝ) := lt_of_lt_of_le (inv_pos.2 hP0) ha'
  have hPa : 1 ≤ ((N * n * M : ℕ) : ℝ) * (eventual_branched_fiber_bound N n M : ℝ) := by
    calc (1 : ℝ) = ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ := (mul_inv_cancel₀ hP0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ha' hP0.le
  have hS : 0 ≤ (x ^ c₀) ^ 3 := pow_nonneg (Real.rpow_nonneg hx0.le _) 3
  have hE : 0 ≤ x ^ |aQ| := Real.rpow_nonneg hx0.le _
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx (le_abs_self _)
  have h2 : 1 ≤ x ^ (2 * A + 25) := Real.one_le_rpow hx (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ c₀ * x ^ c₀ * x ^ c₀ * x ^ |aQ| * x ^ (2 * A + 25) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have hQ : ((N * n * M : ℕ) : ℝ) * (eventual_branched_fiber_bound N n M : ℝ) ≤ x ^ |aQ| * x ^ (2 * A + 25) * (eventual_branched_fiber_bound N n M : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ h_lt_942.le
    calc ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| := le_trans hP h1
      _ = x ^ |aQ| * 1 := (mul_one _).symm
      _ ≤ x ^ |aQ| * x ^ (2 * A + 25) := mul_le_mul_of_nonneg_left h2 hE
  rw [e, div_le_iff₀ h_lt_942]
  calc (x ^ c₀) ^ 3 = (x ^ c₀) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (x ^ c₀) ^ 3 * (((N * n * M : ℕ) : ℝ) * (eventual_branched_fiber_bound N n M : ℝ)) := mul_le_mul_of_nonneg_left hPa hS
    _ ≤ (x ^ c₀) ^ 3 * (x ^ |aQ| * x ^ (2 * A + 25) * (eventual_branched_fiber_bound N n M : ℝ)) := mul_le_mul_of_nonneg_left hQ hS
    _ = _ := by ring

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteGrowthBounds

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_measure_bound.mono {w : FlatUltrafilterModel L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : RationalUltrascale} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.scaled_measure_family sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (h : scaled_measure_bound w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    scaled_measure_bound w J R' D' ε' := fun X hX =>
  com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono w (h X hX) hR hD (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))

def theta_relation_value {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C h_loc_12572 x : ℝ) : ℝ :=
  h * (∑ α : Fin N × Fin n × Fin M, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) η n 0 (integer_scale_cutoff β₀ η)) *
      Real.log q₃ + (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + h_loc_12572 * Real.log x)

def galois_weight_statistic {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x β₀ : ℝ) (τ : L ≃ₐ[ℚ] L) : ℝ :=
  ∑ ν : Fin (field_extension_bound_1 N n M g) ⊕ Fin (extension_degree_bound_in_four_parameters N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
    RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (ExtendedRiemannHypothesis_1.extend_galois_weights L (extension_degree_profile f g) (extended_index_family f g η x) τ ν τ')) η n 0 (integer_scale_cutoff β₀ η)

def flat_model_error_term (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C h_loc_12572 x S ν h_loc_17020 : ℝ) : ℝ :=
  auxiliary_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (eventual_branched_fiber_bound N n M) (theta_relation_value (n := n) (M := M) f h η β₀ q₃ C h_loc_12572 x) S h ν (ultrafilter_element_weight w₀ ϖ)
    (degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_loc_17020 S)

theorem exists_positive_scale_threshold (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (h_loc_4690 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) :
    ∃ c₁' C' : ℝ, 0 < c₁' ∧ ∀ ϑ : ℝ, 0 < ϑ → ∀ δ : ℝ, 0 < δ → ∃ h_loc_12572 : ℝ, 0 < h_loc_12572 ∧ ∀ A a aQ : ℝ, 0 ≤ A → ∃ h_arg_6506 : ℝ, ∀ c₀ : ℝ,
    h_arg_6506 ≤ c₀ → ∃ a' x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, integer_count_condition β₀ η n (f t)) → c₁ * n ≤ weighted_multiplicity_sum_1 β₀ η f →
    (1 ≤ field_extension_bound_1 N n M (quartic_coordinate A x) ∧ (extension_degree_bound_in_four_parameters N n M (quartic_coordinate A x) : ℝ) ≤ C' * field_extension_bound_1 N n M (quartic_coordinate A x) ∧
      ((field_extension_bound_1 N n M (quartic_coordinate A x) + extension_degree_bound_in_four_parameters N n M (quartic_coordinate A x) : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, integer_count_condition β₀ η n (extension_degree_profile (n := n) (M := M) f (quartic_coordinate A x) t)) ∧ (∀ t b, integer_count_condition β₀ η n (extended_index_family (n := n) (M := M) f (quartic_coordinate A x) η x t b)) ∧
      c₁' * n ≤ weighted_multiplicity_sum_1 β₀ η (extension_degree_profile (n := n) (M := M) f (quartic_coordinate A x))) ∧
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ q q₃ : ℕ, x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 → x ^ 2 ≤ Real.log q₃ →
    Real.log q₃ ≤ Real.log q + smooth_mollifier_commutator_deriv_bound w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ τ : L ≃ₐ[ℚ] L,
      (x ^ (-(3 * A + 12)) ≤ 1 ∧ 0 ≤ theta_relation_value (n := n) (M := M) f h η β₀ q₃ C h_loc_12572 x ∧
        theta_relation_value (n := n) (M := M) f h η β₀ q₃ C h_loc_12572 x ≤ h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ quartic_coordinate A x * (degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) +
          3 * quartic_coordinate A x / x ^ c₀) ≤ 1 ∧
        flat_model_error_term w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_loc_12572 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) + quartic_coordinate A x * (x ^ c₀) ^ 46 ≤
          h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ quartic_coordinate A x / (64 * n) * (flat_model_error_term w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_loc_12572 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) +
          quartic_coordinate A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀)) ∧
      (x ^ c₀) ^ 3 / eventual_branched_fiber_bound N n M ≤ x ^ a' ∧
      height_bound (quartic_coordinate A x) (64 * n) (eventual_branched_fiber_bound N n M) (flat_model_error_term w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_loc_12572 x (x ^ c₀) ν (x ^ (-(3 * A + 12))))
          (x ^ c₀) ≤
        h * galois_weight_statistic (n := n) (M := M) f (quartic_coordinate A x) η x β₀ τ * Real.log q + field_extension_bound_1 N n M (quartic_coordinate A x) * h * n ^ 2 *
          (C' * Real.log n + δ * Real.log x) ∧
      field_scale_bound (quartic_coordinate A x) (64 * n) (eventual_branched_fiber_bound N n M) (degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀))
          (x ^ c₀) (Real.sqrt (N * n * M * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (field_extension_bound_1 N n M (quartic_coordinate A x) + extension_degree_bound_in_four_parameters N n M (quartic_coordinate A x)) ≤ x ^ (-A) := by
  have hd : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
  have commute_adjoin_of_commute_pow : 0 ≤ smooth_mollifier_commutator_deriv_bound w₀ ϖ := by
    unfold smooth_mollifier_commutator_deriv_bound
    have := Real.log_nonneg (show (1 : ℝ) ≤ max (algebraic_integer_scale w₀ ϖ) 4 from le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hs : 1 ≤ |C| + smooth_mollifier_commutator_deriv_bound w₀ ϖ + |ultrafilter_element_weight w₀ ϖ| + 1 := by
    have := abs_nonneg C; have := abs_nonneg (ultrafilter_element_weight w₀ ϖ); linarith
  have hC' : (60 : ℝ) ≤ 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + smooth_mollifier_commutator_deriv_bound w₀ ϖ + |ultrafilter_element_weight w₀ ϖ| + 1) := by
    have := mul_le_mul hdR hs zero_le_one (by linarith)
    nlinarith
  refine ⟨c₁ ^ 2 / (4 * β₀), 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + smooth_mollifier_commutator_deriv_bound w₀ ϖ + |ultrafilter_element_weight w₀ ϖ| + 1),
    div_pos (pow_pos hc₁ 2) (by linarith), ?_⟩
  intro ϑ theta_pos_1 δ hδ
  refine ⟨δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)), div_pos hδ (by linarith), ?_⟩
  intro A a aQ hA
  refine ⟨2 * A + |aQ| + 20, ?_⟩
  intro c₀ hc₀
  have h_le_5846 : 0 ≤ c₀ := by have := abs_nonneg aQ; linarith
  obtain ⟨x₁, hx₁⟩ := local_sum_add_base_le_bound.exists_large_parameter_threshold w₀ ϖ hβ₀ h_loc_4690 C theta_pos_1 hδ hA hc₀
  obtain ⟨x₃, hx₃⟩ := local_sum_add_base_le_bound.eventually_uniform_galois_estimate w₀ ϖ hβ₀ h_loc_4690 hc₁ C hδ hA hc₀
  obtain ⟨x₄, h_loc_5082⟩ := local_sum_add_base_le_bound.complex_scale_estimate hA hc₀ (Fintype.card (L ≃ₐ[ℚ] L)) hd
  refine ⟨3 * c₀ + |aQ| + 2 * A + 25, max (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11)), ?_⟩
  intro x hx η h_le_3190 h_loc_9023 n hn h_arg_9787 hnx N M f hN hM h_loc_14930 h_mem_156 h_loc_18941
  have hm1 := le_max_left x₁ x₃
  have par_101 := le_max_right x₁ x₃
  have thr_100 := le_max_left x₄ ((2 : ℝ) ^ 11)
  have h_le_1907 := le_max_right x₄ ((2 : ℝ) ^ 11)
  have h_loc_9908 := le_max_left (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have h_loc_20933 := le_max_right (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have h_loc_17242 : x₁ ≤ x := by linarith
  have h_le_4367 : x₃ ≤ x := by linarith
  have h_le_147 : x₄ ≤ x := by linarith
  have hx2 : (2 : ℝ) ^ 11 ≤ x := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx2
  have hxt : (2 : ℝ) ≤ x := le_trans (by norm_num) hx2
  have hg : 10 ≤ quartic_coordinate A x := local_sum_add_base_le_bound.ten_le_quartic_coordinate A x
  have hlt_103 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_le_3190
  have h_loc_7175 : η ≤ 1 / (2 : ℝ) ^ quartic_coordinate A x := DiscreteGrowthBounds.error_le_inv_two_pow hA hx2 h_loc_9023
  have h_le_4393 : η ≤ 1 / 100 := by
    have hlo_156 : (2 : ℝ) ^ 10 ≤ 2 ^ quartic_coordinate A x := pow_le_pow_right₀ (by norm_num) hg
    have h_loc_5274 := one_div_le_one_div_of_le (by norm_num) hlo_156
    have h12 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 100 := by norm_num
    linarith
  have h_loc_18170 : (n : ℝ) ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (0.9 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_le_6544 := local_sum_add_base_le_bound.field_extension_bound_eq N n M (quartic_coordinate A x)
  have hB := local_sum_add_base_le_bound.extension_degree_le_field_bound_mul N n M hn hg
  have hK := local_sum_add_base_le_bound.one_le_field_extension_bound hN hn hM hg
  have h_loc_22355 : (extension_degree_bound_in_four_parameters N n M (quartic_coordinate A x) : ℝ) ≤ 60 * field_extension_bound_1 N n M (quartic_coordinate A x) := by exact_mod_cast hB
  have h_le_1835 : ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      ∑ α : Fin N × Fin n × Fin M, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) η n 0 (integer_scale_cutoff β₀ η) := by
    refine le_trans (local_sum_add_base_le_bound.scaled_cardinality_bound f h_mem_156 hβ₀ hlt_103 hN hn hM hc₁.le h_loc_18941) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ =>
      local_sum_add_base_le_bound.refined_weight_scale_estimate hlt_103 fun k => le_trans (Nat.sub_le _ _) ((h_mem_156 α.1).1 k)
  have h_loc_20756 : (∑ α : Fin N × Fin n × Fin M, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) η n 0
      (integer_scale_cutoff β₀ η)) ≤ ((N * n * M : ℕ) : ℝ) * n := by
    calc _ ≤ ∑ _α : Fin N × Fin n × Fin M, (n : ℝ) :=
          Finset.sum_le_sum fun α _ => local_sum_add_base_le_bound.refined_weight_le_mass _ hβ₀ h_loc_4690 hlt_103 h_le_4393 n
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have h_ne_zero_699 : 0 ≤ ∑ α : Fin N × Fin n × Fin M,
      RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) η n 0 (integer_scale_cutoff β₀ η) :=
    le_trans (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith))) h_le_1835
  have h_loc_18314 : ((field_extension_bound_1 N n M (quartic_coordinate A x) + extension_degree_bound_in_four_parameters N n M (quartic_coordinate A x) : ℕ) : ℝ) ≤
      x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
    rw [h_le_6544]
    have h_loc_5812 : ((commute_or_bounded_common_multiple n : ℕ) : ℝ) = 50 * n := by unfold commute_or_bounded_common_multiple; push_cast; ring
    have e : ((N * n * M * ((commute_or_bounded_common_multiple n + 1) * 2 ^ quartic_coordinate A x) : ℕ) : ℝ) =
        ((N * n * M : ℕ) : ℝ) * ((commute_or_bounded_common_multiple n : ℝ) + 1) * (2 : ℝ) ^ quartic_coordinate A x := by push_cast; ring
    rw [e]
    exact DiscreteGrowthBounds.period_series_relation hxt h_le_5846 h_loc_14930 (by positivity) (by rw [h_loc_5812]; linarith)
      (by positivity) (local_sum_add_base_le_bound.two_pow_quartic_coordinate_le hA hx1)
  refine ⟨⟨hK, le_trans h_loc_22355 (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)), h_loc_18314,
    fun t => local_sum_add_base_le_bound.integer_count_of_extension_bound f _ h_mem_156 t,
    fun t b => local_sum_add_base_le_bound.extension_index_estimate f _ h_mem_156 h_loc_4690 hlt_103 h_loc_7175 hn h_loc_18170 t b, ?_⟩, ?_⟩
  · have := local_sum_add_base_le_bound.weight_count_lower_bound (M := M) f h_mem_156 hβ₀ hlt_103 hN hn hM hg hc₁.le h_loc_18941
    calc c₁ ^ 2 / (4 * β₀) * n = c₁ ^ 2 * n / (4 * β₀) := by ring
      _ ≤ _ := this
  intro h h_le_3732 h_arg_1198 q q₃ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one h_arg_11487 h_arg_8533 ν h_loc_5653 hν τ
  have h_le_8570 : Real.log q₃ ≤ 2 * x ^ 2 + smooth_mollifier_commutator_deriv_bound w₀ ϖ * n + Real.log x ^ 3 := by linarith
  obtain ⟨h_le_261, h_arg_4808, h_arg_3917⟩ := h_loc_5082 x h_le_147 n hn hnx N M hN hM h_loc_14930
  have hS : 0 < x ^ c₀ := Real.rpow_pos_of_pos hx0 _
  have h_le_4183 : degree_scale_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) ≤ 1 := by
    have h2g : (1 : ℝ) ≤ 2 ^ quartic_coordinate A x := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ 3 * (quartic_coordinate A x : ℝ) / x ^ c₀ := div_nonneg (by positivity) hS.le
    exact le_trans (le_add_of_nonneg_right h3)
      (le_trans (le_mul_of_one_le_left (add_nonneg h_le_261 h3) h2g) h_arg_4808)
  obtain ⟨h_arg_255, h_loc_1230, h_loc_425, h_loc_4684⟩ := hx₃ x h_le_4367 n hn hnx N M hN hM h_loc_14930 _ h_le_1835 h_loc_20756 h h_le_3732 h_arg_1198
    (Real.log q₃) h_arg_11487 h_le_8570 ν h_loc_5653 hν _ h_le_261 h_le_4183
  have h_loc_20364 : ((N * n * M * ((commute_or_bounded_common_multiple n + 1) * 2 ^ quartic_coordinate A x) : ℕ) : ℝ) ≤ 61 * (field_extension_bound_1 N n M (quartic_coordinate A x) : ℝ) := by
    rw [← h_le_6544]; push_cast; linarith
  have h_cont_42 := local_sum_add_base_le_bound.galois_dyadic_index_bound (M := M) f (quartic_coordinate A x) h_mem_156 hβ₀ h_loc_4690 hlt_103 h_loc_7175 hn h_loc_18170 τ
  have hex := hx₁ x h_loc_17242 n hn h_arg_9787 hnx N M hN hM h_loc_14930 _ _ _ h_ne_zero_699 h_loc_20756 h_loc_20364 h_cont_42 h h_le_3732 h_arg_1198
    (Real.log q) (Real.log q₃) tangent_size_one_of_height_axioms rat_norm_inv_two_le_one h_arg_11487 h_arg_8533 ν h_loc_5653 hν _ h_le_261 h_le_4183
  have projection_factor_idempotent : x ^ (-(3 * A + 12)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  refine ⟨⟨projection_factor_idempotent, h_arg_255, h_loc_1230, h_arg_4808, h_loc_425, h_loc_4684⟩, DiscreteGrowthBounds.branched_fiber_bound_le_rpow hx1 hA hN hn hM h_loc_14930, hex, ?_⟩
  rw [← Nat.cast_add, h_le_6544]
  exact h_arg_3917

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds

