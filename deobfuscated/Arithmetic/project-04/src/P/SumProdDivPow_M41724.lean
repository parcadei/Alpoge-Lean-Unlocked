module
public import P.ExplicitInequalities_M28577
public import P.LogarithmicJacobianDet_M65147
public import P.DegreeCoeffBoundVariable_M48685
public import P.ValuationCenterOfChart_M30234
public import P.SumSmulDerivationApply_M55886

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion.MatrixNormConvexity
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.NumberFieldProjectiveHeights w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6

theorem sum_prod_div_pow {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K) (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]

theorem aeval_ratios_mem_chart (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    aeval (fun i => P.x i / P.x b) p ∈ P.exists_chart_for_parameter_fiber b := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem _ a
  | add p p' hp hp' => rw [map_add]; exact add_mem hp hp'
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

theorem chart_valuation_of_prime_center (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b))
    (hq : ∀ s : P.exists_chart_for_parameter_fiber b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {j : Fin P.r}
    (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) {u : P.K} (hu : P.chart_height_condition b q u) :
    O.valuation u = 1 ∧ ∃ s ∈ P.exists_chart_for_parameter_fiber b, O.valuation s = 1 ∧ s * u ∈ P.exists_chart_for_parameter_fiber b := by
  obtain ⟨hu0, hreg⟩ := hu
  obtain ⟨N, h1, h2⟩ := hreg j
  have hle := (O.valuation_le_one_iff _).2 (valuation_center_of_chart P O b hQ hx q hq h1)
  have hle' := (O.valuation_le_one_iff _).2 (valuation_center_of_chart P O b hQ hx q hq h2)
  rw [map_mul, map_pow, hj, one_pow, one_mul] at hle hle'
  have hmul : O.valuation u * O.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · calc (1 : _) = O.valuation u * O.valuation u⁻¹ := hmul.symm
      _ ≤ O.valuation u * 1 := by gcongr
      _ = O.valuation u := mul_one _
  · obtain ⟨s, hs, finite_family_of_valuation_bound⟩ := h1
    refine ⟨s * aeval (fun i => P.x i / P.x b) (P.g j) ^ N,
      mul_mem s.2 (pow_mem (aeval_ratios_mem_chart P b (P.g j)) N), ?_, ?_⟩
    · rw [map_mul, map_pow, hj, one_pow, mul_one, hq s hs]
    · rw [mul_assoc]
      exact finite_family_of_valuation_bound

theorem coordinate_derivation_reindex (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (pair_coordinate_1 P (matrix_index_equiv P.M (e, b, i))) = 1 ∧
      ∀ j, P.aev_100 j (pair_coordinate_1 P (matrix_index_equiv P.M (e, b, i))) = P.aev_100 j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [pair_coordinate_ratio]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [matrix_index_eq_one_add_ratio]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem regular_differential_family_valuation (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = pair_coordinate_1 P l) {m k N : ℕ} (f : Fin N → P.K) (hf : ∀ i, P.is_regular_differential m k (f i))
    (O : ValuationSubring P.K) (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    {j : Fin P.r} (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) :
    ∃ I : Fin P.n → Fin t, P.der_117 (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.der_117 (u ∘ I) ^ m) ∈ O) ∧
      ∀ l, O.valuation (u (I l)) = 1 := by
  obtain ⟨q, hq⟩ := exists_center_of_proper_1 P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := exists_ratio_jacobian_det_ne_zero P b
  obtain ⟨σ₀, h_ne_zero_819⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.aev_100 j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.aev_100 j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := h_ne_zero_819 σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => coordinate_derivation_reindex P O b (σ₀ i) (hx _)
  let I₀ : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => matrix_index_equiv P.M (e i, b, σ₀ i)
  have hI : u ∘ (ι ∘ I₀) = pair_coordinate_1 P ∘ I₀ := funext fun i => hι (I₀ i)
  have hu : ∀ i, O.valuation ((pair_coordinate_1 P ∘ I₀) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.aev_100 j ((pair_coordinate_1 P ∘ I₀) i) = P.aev_100 j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨ι ∘ I₀, ?_, fun i => ?_, fun l => ?_⟩
  · rw [hI]
    exact determinant_valuation_of_units P O b σ₀ h₀ _ hu hdu
  · obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
    rw [hI, ← div_div, heq, sum_prod_div_pow]
    refine sum_mem fun a _ =>
      mul_mem (valuation_center_of_chart P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
    have hw' := fun i => chart_valuation_of_prime_center P O b hQ hx q hq hj (hw a l i)
    exact determinant_valuation_of_maximal_minor P O b hQ hx σ₀ h_ne_zero_819 h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
      fun i => (hw' i).2
  · show O.valuation (u (ι (I₀ l))) = 1
    rw [hι]
    exact hu l

end w_arith.log_derivative_unit_det_criterion.MatrixNormConvexity
