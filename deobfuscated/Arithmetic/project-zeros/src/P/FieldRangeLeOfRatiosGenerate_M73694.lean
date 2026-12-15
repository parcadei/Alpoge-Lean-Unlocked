module

public import P.SmallRangeSequence_M22798
public import P.BoundedIntegralComparison_M40405

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.LocalIntegration_4
open com_125

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrix_bound_of_compatible_representation (ε x : ℝ≥0) : ℝ≥0 := ε * (⌊x / ε⌋₊ : ℝ≥0)

theorem matrix_bound_le {ε : ℝ≥0} (x : ℝ≥0) : matrix_bound_of_compatible_representation ε x ≤ x := by
  unfold matrix_bound_of_compatible_representation
  rcases eq_or_ne ε 0 with h | h
  · simp [h]
  · calc ε * (⌊x / ε⌋₊ : ℝ≥0) ≤ ε * (x / ε) := by gcongr; exact Nat.floor_le bot_le
      _ = x := by field_simp

theorem sub_round_le {ε : ℝ≥0} (hε : 0 < ε) (x : ℝ≥0) : (x : ℝ) - matrix_bound_of_compatible_representation ε x ≤ ε := by
  have h1 : x / ε < ⌊x / ε⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : x < matrix_bound_of_compatible_representation ε x + ε := by
    calc x = ε * (x / ε) := by field_simp
      _ < ε * (⌊x / ε⌋₊ + 1) := mul_lt_mul_of_pos_left h1 hε
      _ = matrix_bound_of_compatible_representation ε x + ε := by unfold matrix_bound_of_compatible_representation; ring
  have : (x : ℝ) < (matrix_bound_of_compatible_representation ε x : ℝ) + ε := by exact_mod_cast h2
  linarith

theorem monotone_round (ε : ℝ≥0) : Monotone (matrix_bound_of_compatible_representation ε) := fun x y h => by
  unfold matrix_bound_of_compatible_representation
  gcongr

theorem matrix_bound_zero (ε : ℝ≥0) : matrix_bound_of_compatible_representation ε 0 = 0 := by simp [matrix_bound_of_compatible_representation]

theorem measurable_matrix_bound {f : ℝ → ℝ≥0} (hf : Measurable f) (ε : ℝ≥0) : Measurable fun μ => matrix_bound_of_compatible_representation ε (f μ) := by
  unfold matrix_bound_of_compatible_representation
  exact measurable_const.mul (measurable_from_nat.comp (hf.div_const ε).nat_floor)

def adjust_galois_weight (ε : ℝ≥0) (a : galois_weight_type L) : galois_weight_type L := fun τ k μ => matrix_bound_of_compatible_representation ε (a τ k μ)

theorem adjust_galois_weight_preserves_condition {g : FiniteSetWithZeroAndFinset} {m : ℕ} {a : galois_weight_type L} (ε : ℝ≥0) (ha : galois_weight_type.power_series_evaluation_condition g m a) : galois_weight_type.power_series_evaluation_condition g m (adjust_galois_weight ε a) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, hanti, hz⟩, ⟨hc, h0⟩, h1⟩ := ha τ
  refine ⟨⟨fun k => measurable_matrix_bound (hm k) ε, ⟨B, fun k μ => (matrix_bound_le _).trans (hB k μ)⟩,
    fun k μ => monotone_round ε (hanti k μ), fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    fun k μ => (matrix_bound_le _).trans (h1 k μ)⟩
  · funext μ
    simp [adjust_galois_weight, hz k hk, matrix_bound_zero]
  · simp only [adjust_galois_weight]
    rw [hc k i hi μ hμ μ' hμ']
  · simp only [adjust_galois_weight]
    rw [h0 k μ hμ, matrix_bound_zero]

theorem cell_subset_scale_interval {g : FiniteSetWithZeroAndFinset} {i : ℕ} (hi : i < g.K) {μ : ℝ} (h : μ ∈ g.tendsto_centered_value_log i) :
    μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  obtain ⟨h1, h2⟩ := h
  have hη := g.inv_sq_pos
  refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) g.beta_condition.le)⟩
  · have : g.β ≤ g.β * Real.exp (i * g.η) :=
      le_mul_of_one_le_right g.beta_condition.le (Real.one_le_exp (by positivity))
    linarith
  · have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    nlinarith

def field_range_le_of_ratios_generate (g : FiniteSetWithZeroAndFinset) (i : ℕ) : ℝ := g.β * Real.exp ((i + 1) * g.η)

theorem combined_coordinates_mem_range (g : FiniteSetWithZeroAndFinset) (i : ℕ) : field_range_le_of_ratios_generate g i ∈ g.tendsto_centered_value_log i := by
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.beta_condition, le_rfl⟩
  nlinarith [g.inv_sq_pos]

def exists_bounded_projection_code (g : FiniteSetWithZeroAndFinset) (n N : ℕ) (ε : ℝ≥0) (a : galois_weight_type L) : (L ≃ₐ[ℚ] L) → Fin n → Fin g.K → Fin (N + 1) :=
  fun τ k i => ⟨min N ⌊a τ k (field_range_le_of_ratios_generate g i) / ε⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem floor_div_le_of_le_one {ε : ℝ≥0} {N : ℕ} (hN : ⌊ε⁻¹⌋₊ ≤ N) {x : ℝ≥0} (hx : x ≤ 1) : ⌊x / ε⌋₊ ≤ N := by
  refine (Nat.floor_mono ?_).trans hN
  simpa [one_div] using div_le_div_of_nonneg_right hx (bot_le : (0 : ℝ≥0) ≤ ε)

theorem projection_code_congruence {g : FiniteSetWithZeroAndFinset} {n N : ℕ} {ε : ℝ≥0} (hN : ⌊ε⁻¹⌋₊ ≤ N) {m m' : ℕ} {a b : galois_weight_type L}
    (ha : galois_weight_type.power_series_evaluation_condition g m a) (hb : galois_weight_type.power_series_evaluation_condition g m' b) (hm : m ≤ n) (hm' : m' ≤ n)
    (h : exists_bounded_projection_code g n N ε a = exists_bounded_projection_code g n N ε b) : adjust_galois_weight ε a = adjust_galois_weight ε b := by
  funext τ k μ
  simp only [adjust_galois_weight]
  by_cases hk : k < n
  · by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := hμ
      have hp := combined_coordinates_mem_range g i
      rw [(ha τ).2.1.1 k i hi μ h_loc_12518 _ hp, (hb τ).2.1.1 k i hi μ h_loc_12518 _ hp]
      have hc := congrArg Fin.val (congrFun (congrFun (congrFun h τ) ⟨k, hk⟩) ⟨i, hi⟩)
      simp only [exists_bounded_projection_code] at hc
      rw [min_eq_right (floor_div_le_of_le_one hN ((ha τ).2.2 k _)),
        min_eq_right (floor_div_le_of_le_one hN ((hb τ).2.2 k _))] at hc
      simp only [matrix_bound_of_compatible_representation, hc]
    · push_neg at hμ
      rw [(ha τ).2.1.2 k μ hμ, (hb τ).2.1.2 k μ hμ]
  · push_neg at hk
    rw [(ha τ).1.2.2.2 k (hm.trans hk), (hb τ).1.2.2.2 k (hm'.trans hk)]

theorem adjusted_galois_pairing_le {g : FiniteSetWithZeroAndFinset} {m : ℕ} {a : galois_weight_type L} (ha : galois_weight_type.power_series_evaluation_condition g m a) {ε : ℝ≥0} (hε : 0 < ε) :
    galois_weight_pairing_1 m a (adjust_galois_weight ε a) ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
  have key : ∀ τ k, (∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * a τ k μ / μ) +
      (∫ μ in Set.Ioi (0 : ℝ), (adjust_galois_weight ε a τ k μ : ℝ) * adjust_galois_weight ε a τ k μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * adjust_galois_weight ε a τ k μ / μ ≤ (ε : ℝ) ^ 2 * (g.K * g.η) := by
    intro τ k
    have hsupp : ∀ μ, a τ k μ ≠ 0 → μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
      intro μ hμ
      by_contra hn
      refine hμ ((ha τ).2.1.2 k μ fun i hi hmem => hn (cell_subset_scale_interval hi hmem))
    have exh_100 : Real.log (g.β * Real.exp (g.K * g.η) / g.β) = g.K * g.η := by
      rw [mul_div_cancel_left₀ _ g.beta_condition.ne', Real.log_exp]
    rw [← exh_100]
    refine ContinuousLogBounds.interval_support_pairing ((ha τ).1.1 k) (measurable_matrix_bound ((ha τ).1.1 k) ε) ((ha τ).2.2 k)
      (fun μ => (matrix_bound_le _).trans ((ha τ).2.2 k μ)) g.beta_condition ?_ hsupp ?_ ?_
    · exact le_mul_of_one_le_right g.beta_condition.le (Real.one_le_exp (by have := g.inv_sq_pos; positivity))
    · intro μ hμ
      refine hsupp μ fun h0 => hμ ?_
      simp [adjust_galois_weight, h0, matrix_bound_zero]
    · intro μ
      have h1 : ((matrix_bound_of_compatible_representation ε (a τ k μ) : ℝ≥0) : ℝ) ≤ a τ k μ := by exact_mod_cast matrix_bound_le _
      have h2 : 0 ≤ (a τ k μ : ℝ) - (matrix_bound_of_compatible_representation ε (a τ k μ) : ℝ) := by linarith
      rw [abs_of_nonneg h2]
      exact sub_round_le hε _
  unfold galois_weight_pairing_1 galois_weight_pairing_2 profile_comparison
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, ∑ _k ∈ Finset.range m, (ε : ℝ) ^ 2 * (g.K * g.η) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun k _ => key τ k
    _ = Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.LocalIntegration_4
