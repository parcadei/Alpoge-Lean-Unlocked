module

public import P.NumberFieldApproximationData_M04769
public import P.ResidueConditionMono_M52460
public import P.ExistsIntegralAdjointSeparator_M34069
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.FiniteLogarithmicBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem estimate_mono_parameters {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {f : Λ → ℤ → ℕ} {e : ℕ → ℕ} {E ρ o ε lo U δ o' ε' U' δ' : ℝ} (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U)
    (hδ : δ ≤ δ') (hL : measure_parameter_bounds w sc h η m f e E ρ o ε lo U δ) : measure_parameter_bounds w sc h η m f e E ρ o' ε' lo U' δ' := by
  obtain ⟨S, hS⟩ := hL
  obtain ⟨S', hy⟩ := RationalBoxApproximation.mono le_rfl le_rfl ho hε S
  refine ⟨S', ?_⟩
  rw [hy]
  exact residue_condition_mono hU hδ hS

theorem scale_error_le {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ (-A) + x ^ (-(A / 3)) ≤ x ^ (-(A / 4)) := by
  have t1 := tendsto_rpow_neg_atTop (show 0 < A / 12 by positivity)
  have t2 := tendsto_rpow_neg_atTop (show 0 < 3 * A / 4 by positivity)
  filter_upwards [Filter.eventually_gt_atTop 0, t1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    t2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity))] with x hx h1 h2
  have e1 : x ^ (-(A / 3)) = x ^ (-(A / 4)) * x ^ (-(A / 12)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have e2 : x ^ (-A) = x ^ (-(A / 4)) * x ^ (-(3 * A / 4)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hp : 0 < x ^ (-(A / 4)) := Real.rpow_pos_of_pos hx _
  have hq : 0 ≤ x ^ (-(3 * A / 4)) := Real.rpow_nonneg hx.le _
  have hk : (C + 1) * (1 / (2 * (C + 1))) = 1 / 2 := by field_simp
  have h2' : C * x ^ (-(3 * A / 4)) ≤ 1 / 2 := by
    have : C * x ^ (-(3 * A / 4)) ≤ (C + 1) * (1 / (2 * (C + 1))) :=
      mul_le_mul (by linarith) h2 hq (by linarith)
    linarith
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h2' hp.le, mul_le_mul_of_nonneg_left h1 hp.le]

theorem mul_rpow_neg_le {n C C₃ C₃' : ℝ} (hn : 1 ≤ n) (hC : C ≤ n) (h : C₃' + 1 ≤ C₃) (analytic_geometry : 0 ≤ C) :
    C * n ^ (-C₃) ≤ n ^ (-C₃') := by
  have form_nonneg_of_mem : 0 < n := by linarith
  have h1 : n ^ (-C₃) ≤ n ^ (-(C₃' + 1)) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h2 : n ^ (-(C₃' + 1)) = n ^ (-C₃') * n⁻¹ := by
    rw [show -(C₃' + 1) = -C₃' + (-1) by ring, Real.rpow_add form_nonneg_of_mem, Real.rpow_neg_one]
  have h3 : C / n ≤ 1 := by rw [div_le_one form_nonneg_of_mem]; exact hC
  have hp : 0 ≤ n ^ (-C₃') := Real.rpow_nonneg form_nonneg_of_mem.le _
  calc C * n ^ (-C₃) ≤ C * (n ^ (-C₃') * n⁻¹) := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 analytic_geometry
    _ = n ^ (-C₃') * (C / n) := by ring
    _ ≤ n ^ (-C₃') * 1 := mul_le_mul_of_nonneg_left h3 hp
    _ = n ^ (-C₃') := mul_one _

theorem dyadic_ceiling_bounds {n l : ℝ} (hn : 1 ≤ n) (hl : 2 ≤ l) :
    n * l ^ 3 / Real.log 2 ≤ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ∧
      (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ≤ 2 * n * l ^ 3 / Real.log 2 ∧
      n * l ^ 3 ≤ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ∧ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ≤ 2 * n * l ^ 3 := by
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  have hL : 0 < Real.log 2 := by linarith
  have h_loc_12444 : (2 : ℝ) ^ 3 ≤ l ^ 3 := pow_le_pow_left₀ (by norm_num) hl 3
  have hle_109 : 8 ≤ n * l ^ 3 := by nlinarith
  have hyL : n * l ^ 3 / Real.log 2 * Real.log 2 = n * l ^ 3 := div_mul_cancel₀ _ hL.ne'
  have h_loc_15097 : n * l ^ 3 ≤ n * l ^ 3 / Real.log 2 := by rw [le_div_iff₀ hL]; nlinarith
  have hc1 : n * l ^ 3 / Real.log 2 ≤ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
  have nor_101 : (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) < n * l ^ 3 / Real.log 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_loc_21959 : 2 * n * l ^ 3 / Real.log 2 = 2 * (n * l ^ 3 / Real.log 2) := by ring
  refine ⟨hc1, ?_, h_loc_15097.trans hc1, ?_⟩
  · rw [h_loc_21959]; linarith
  · have hm := mul_le_mul_of_nonneg_left (le_of_lt exc_100) (show 0 ≤ n * l ^ 3 / Real.log 2 by linarith)
    nlinarith

theorem floor_scaled_half_bounds {cp : ℝ} {n m : ℕ} (hcp : 0 < cp) (hn : 1 ≤ n) (h_le_1397 : cp * n ≤ m) (hmn : m ≤ n)
    (h4 : 4 / cp ^ 2 ≤ n) : cp ^ 2 / 4 * n ≤ (⌊cp * m / 2⌋₊ : ℝ) ∧ (⌊cp * m / 2⌋₊ : ℝ) ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h_le_4555 : cp ≤ 1 := by nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h0 : 0 ≤ cp * m / 2 := by positivity
  have h_loc_2751 : 4 ≤ (n : ℝ) * cp ^ 2 := (div_le_iff₀ (by positivity)).1 h4
  constructor
  · have hf := Nat.sub_one_lt_floor (cp * m / 2)
    nlinarith [mul_le_mul_of_nonneg_left h_le_1397 hcp.le]
  · have := Nat.floor_le h0
    nlinarith [mul_le_mul_of_nonneg_right h_le_4555 hm0]

theorem finite_family_card_bound {m r N₁ n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {x a a' : ℝ} (hx : 2 ≤ x)
    (hΛ : (Fintype.card Λ : ℝ) ≤ x ^ a) (hN : (N₁ : ℝ) ≤ x ^ a') (hmn : m ≤ n) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.95 : ℝ)) :
    (Fintype.card (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.indexed_configuration m r Λ × Fin N₁) : ℝ) ≤ x ^ (a + 2 + |a'|) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hK : Fintype.card (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.indexed_configuration m r Λ) ≤ Fintype.card Λ * (m + 1) := by
    calc Fintype.card (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.indexed_configuration m r Λ) ≤ Fintype.card (Λ × Fin (m + 1)) := Fintype.card_subtype_le _
      _ = Fintype.card Λ * (m + 1) := by simp
  have hK' : (Fintype.card (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.indexed_configuration m r Λ) : ℝ) ≤ Fintype.card Λ * ((m : ℝ) + 1) := by
    exact_mod_cast hK
  have hm : (m : ℝ) + 1 ≤ x ^ (2 : ℝ) := by
    have h1 : x ^ (0.95 : ℝ) ≤ x := by
      calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Real.rpow_two]; nlinarith
  have hN' : x ^ a' ≤ x ^ |a'| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self a')
  rw [Fintype.card_prod, Fintype.card_fin, Real.rpow_add hx0, Real.rpow_add hx0]
  push_cast
  apply mul_le_mul _ (hN.trans hN') (Nat.cast_nonneg _) (by positivity)
  exact hK'.trans (mul_le_mul hΛ hm (by positivity) (by positivity))

theorem eventually_scale_lower_bounds {xA h_mem_1595 C ϑ cp β₀ cr h₀ A₁ : ℝ} (theta_pos_1 : 0 < ϑ) (hh₀ : 0 < h₀) (hA₁ : 0 < A₁) (hC : 0 ≤ C)
    (hβ₀ : 0 < β₀) :
    ∀ᶠ x : ℝ in Filter.atTop, xA ≤ x ∧ h_mem_1595 ≤ x ∧ 2 ≤ x ∧ 2 * C + 2 ≤ Real.log x ∧ 4 / cp ^ 2 ≤ x ^ ϑ ∧
      10 ^ 6 / β₀ / cr ≤ x ^ ϑ ∧ C ≤ x ^ ϑ ∧ x ^ (-h₀) ≤ β₀ ^ 2 / 10 ^ 6 ∧
      C * x ^ (-A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
  have hr : Filter.Tendsto (fun x : ℝ => x ^ ϑ) Filter.atTop Filter.atTop := tendsto_rpow_atTop theta_pos_1
  filter_upwards [Filter.eventually_ge_atTop xA, Filter.eventually_ge_atTop h_mem_1595, Filter.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * C + 2), hr.eventually_ge_atTop (4 / cp ^ 2),
    hr.eventually_ge_atTop (10 ^ 6 / β₀ / cr), hr.eventually_ge_atTop C,
    (tendsto_rpow_neg_atTop hh₀).eventually (ge_mem_nhds (show (0 : ℝ) < β₀ ^ 2 / 10 ^ 6 by positivity)),
    scale_error_le hA₁ hC] with x h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102
  exact ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.FiniteLogarithmicBounds
