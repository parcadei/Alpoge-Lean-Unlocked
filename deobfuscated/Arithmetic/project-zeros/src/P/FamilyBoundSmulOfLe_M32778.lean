module
public import P.NonnegativeBoundProfile_M19487

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.PrimeIntegrability_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem family_bound_smul_of_le {Gen_100 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound Gen_100 b) (h_loc_6066 : Gen_100 ≤ n) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) zero_le'
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) zero_le'
  · simp only [Pi.smul_apply]
    rw [hz m (h_loc_6066.trans hm'), _root_.smul_zero]

theorem prime_weight_term_nonneg (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ prime_weight_term a b j μ := le_max_left _ _

theorem prime_weight_term_le {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : prime_weight_term a b j μ ≤ 3 * a * b j μ := by
  unfold prime_weight_term
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem tent_profile_lipschitz {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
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

theorem prime_weight_term_comparison {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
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

theorem abs_adjoint_weight_le_half (i : Fin (r + 1)) : |PrimeMeasureTheory.lie_representation_of_adjoint_generation r i| ≤ r / 2 := by
  unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem pderiv_representation (i : Fin r) : PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ = PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.castSucc - 1 := by
  unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
  simp only [Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

theorem profile_sign_order (L : Non_100 p n) : sign_order_condition_1 n (sign_order_data_of_two_families r L.a L.b L.c) := by
  obtain ⟨dedekind_bound_of_eliminant, ⟨block_fractional_action, h_loc_7283⟩, hba, hbz⟩ := L.nonnegative_family_bound_at_b
  obtain ⟨commute_adjoin_of_commute_pow, ⟨Int_101, hBc⟩, hca, hcz⟩ := L.nonnegative_family_bound_at_c
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (Int_101 + r / 2) + 6 * L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := dedekind_bound_of_eliminant m
    have hc := commute_adjoin_of_commute_pow m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * (L.a : ℝ))))
    unfold prime_weight_term
    fun_prop
  · simp only [sign_order_data_of_two_families, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ Int_101 := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.weight_le_one m μ
      have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have hg0 := prime_weight_term_nonneg (L.a : ℝ) L.b m μ
      have hg := prime_weight_term_le ha L.b m μ
      have hρ := (abs_le.mp (abs_adjoint_weight_le_half (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : prime_weight_term L.a L.b m μ * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ≤ prime_weight_term L.a L.b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : prime_weight_term L.a L.b m μ * (r / 2) ≤ 3 * L.a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * Int_101 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
  · simp only [sign_order_data_of_two_families, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hcf : (L.b m μ : ℝ) + L.c (m + 1) μ ≤ L.c m μ := by exact_mod_cast L.cost_add_tail_le m μ
      have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have h := prime_weight_term_comparison (r := r) ha L.b (hba m μ) (abs_adjoint_weight_le_half i)
      nlinarith
    · exact le_refl _
  · funext μ
    have analytic_polynomial_condition_of_special_linear : L.b m μ = 0 := by simp [hbz m (L.generation_degree_le.trans hm)]
    have hc0 : L.c m μ = 0 := by simp [hcz m (L.generation_degree_le.trans hm)]
    have hg : prime_weight_term L.a L.b m μ = 0 := by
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

theorem prime_sign_of_nonnegative_profile (L : Non_100 p n) : prime_sign_condition p (sign_order_data_of_two_families r L.a L.b L.c) := by
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [sign_order_data_of_two_families, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [pderiv_representation]
      have := prime_weight_term_nonneg (L.a : ℝ) L.b j μ
      nlinarith
    · exact le_refl _
  · simp only [sign_order_data_of_two_families, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [pderiv_representation]
      have hcf : (L.b j μ : ℝ) + L.c (j + 1) μ ≤ L.c j μ := by exact_mod_cast L.cost_add_tail_le j μ
      have hb := L.nonnegative_family_bound_at_b.2.2.1 j μ
      have h := prime_weight_term_comparison (r := r) ha L.b hb (abs_adjoint_weight_le_half i.castSucc)
      have hg := prime_weight_term_le ha L.b j μ
      have h3 : 3 * (L.a : ℝ) * ((L.b j μ : ℝ) + L.c (j + 1) μ) ≤ 3 * L.a * L.c j μ :=
        mul_le_mul_of_nonneg_left hcf (by positivity)
      nlinarith
    · exact le_refl _

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.PrimeIntegrability_1
