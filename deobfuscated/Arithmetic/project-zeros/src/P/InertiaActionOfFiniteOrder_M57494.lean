module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ScaledCoordinateMeasure_M95856

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction_2

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measurable_of_constant_on_floor_fibers {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') : Measurable f := by
  have h : f = (fun j : ℤ => f (j * η)) ∘ (fun u => ⌊u / η⌋) := by
    funext u
    show f u = f (⌊u / η⌋ * η)
    exact hf _ _ (by simp [hη.ne'])
  rw [h]
  exact measurable_from_top.comp ((measurable_id.div_const η).floor)

theorem measurable_log_step_function {a₀ η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') (d : ℕ) : Measurable (nonnegative_profile_1 a₀ f d) := by
  have hg : Measurable fun μ : ℝ => f (Real.log (a₀ / μ)) :=
    (measurable_of_constant_on_floor_fibers hη hf).comp (Real.measurable_log.comp (measurable_const.div measurable_id))
  unfold nonnegative_profile_1
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_const hg)) measurable_const measurable_const

theorem floor_log_eq_reverse_index (g : FiniteSetWithZeroAndFinset) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {i : ℕ}
    {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) : ⌊Real.log (a₀ / μ) / g.η⌋ = (g.K : ℤ) - i - 1 := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have hμ0 : 0 < μ := lt_trans (by positivity) h1
  have hl : Real.log (a₀ / μ) = Real.log g.β + g.K * g.η - Real.log μ := by
    rw [ha, Real.log_div (by positivity) hμ0.ne', Real.log_mul hβ.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have l1 : Real.log g.β + i * g.η < Real.log μ := by
    have := Real.log_lt_log (by positivity) h1
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have exists_square_decomposition_of_quartic : Real.log μ ≤ Real.log g.β + (i + 1) * g.η := by
    have := Real.log_le_log hμ0 h2
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [Int.floor_eq_iff, hl]
  push_cast
  constructor
  · rw [le_div_iff₀ hη]; nlinarith
  · rw [div_lt_iff₀ hη]; nlinarith

theorem log_ratio_outside_grid (g : FiniteSetWithZeroAndFinset) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {μ : ℝ} (hμ0 : 0 < μ)
    (hoff : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) : Real.log (a₀ / μ) < 0 ∨ g.K * g.η ≤ Real.log (a₀ / μ) := by
  by_contra hc
  push_neg at hc
  obtain ⟨hu0, hu1⟩ := hc
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have ha0 : 0 < a₀ := by rw [ha]; positivity
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (Real.log (a₀ / μ)) = a₀ / μ := Real.exp_log (div_pos ha0 hμ0)
  generalize hu : Real.log (a₀ / μ) = u at hu0 hu1 parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hj1 : (⌊u / g.η⌋₊ : ℝ) ≤ u / g.η := Nat.floor_le (div_nonneg hu0 hη.le)
  have hj2 : u / g.η < ⌊u / g.η⌋₊ + 1 := Nat.lt_floor_add_one _
  have h_loc_17870 : ⌊u / g.η⌋₊ < g.K := by
    rw [Nat.floor_lt (div_nonneg hu0 hη.le), div_lt_iff₀ hη]; exact hu1
  apply hoff (g.K - 1 - ⌊u / g.η⌋₊) (by omega)
  have hμ : μ = g.β * Real.exp (g.K * g.η - u) := by
    rw [Real.exp_sub, ← mul_div_assoc, ← ha, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    field_simp
  have hcast : ((g.K - 1 - ⌊u / g.η⌋₊ : ℕ) : ℝ) = g.K - 1 - ⌊u / g.η⌋₊ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [le_div_iff₀ hη] at hj1
  rw [div_lt_iff₀ hη] at hj2
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log
  rw [hμ, hcast]
  constructor
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hβ
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem nonnegative_bound_of_support (g : FiniteSetWithZeroAndFinset) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {m : ℕ} {f : ℝ → ℝ}
    (hcell : ∀ u u', ⌊u / g.η⌋ = ⌊u' / g.η⌋ → f u = f u') (hle : ∀ u, f u ≤ m)
    (house_zero_2 : ∀ u, u < 0 ∨ g.K * g.η ≤ u → f u ≤ 0) :
    nonnegative_function_family_bound m (nonnegative_profile_1 a₀ f) ∧ g.is_ball_bound (nonnegative_profile_1 a₀ f) ∧ ∀ d μ, nonnegative_profile_1 a₀ f d μ ≤ 1 := by
  have h1 : ∀ d μ, nonnegative_profile_1 a₀ f d μ ≤ 1 := by
    intro d μ; unfold nonnegative_profile_1; split_ifs <;> simp
  refine ⟨⟨fun d => measurable_log_step_function g.inv_sq_pos hcell d, ⟨1, h1⟩, ?_, ?_⟩, ⟨?_, ?_⟩, h1⟩
  · intro d μ
    unfold nonnegative_profile_1
    by_cases h2 : 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ))
    · rw [if_pos h2]; split_ifs <;> simp
    · rw [if_neg h2, if_neg]
      rintro ⟨h3, h4⟩
      exact h2 ⟨h3, by push_cast at h4; linarith⟩
  · intro d hd
    funext μ
    unfold nonnegative_profile_1
    rw [if_neg]
    · rfl
    rintro ⟨_, h⟩
    have e1 := hle (Real.log (a₀ / μ))
    have e2 : (m : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · intro d i _ μ hμ μ' hμ'
    have hβ := g.beta_condition
    have hp : 0 < μ := lt_trans (by positivity) hμ.1
    have hp' : 0 < μ' := lt_trans (by positivity) hμ'.1
    unfold nonnegative_profile_1
    rw [hcell _ _ ((floor_log_eq_reverse_index g ha hμ).trans (floor_log_eq_reverse_index g ha hμ').symm)]
    simp [hp, hp']
  · intro d μ hoff
    unfold nonnegative_profile_1
    rw [if_neg]
    rintro ⟨hp, h⟩
    have e1 := house_zero_2 _ (log_ratio_outside_grid g ha hp hoff)
    have e2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

theorem extrapolation_bound_congr {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 0 < M) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / (η / M)⌋ = ⌊u' / (η / M)⌋) : distance_sq_extrapolation_bound η ψ s u = distance_sq_extrapolation_bound η ψ s u' := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : ∀ v : ℝ, v / (η / M) = v / η * M := fun v => by field_simp
  have key : ∀ v : ℝ, ((s * M : ℕ) : ℤ) ≤ ⌊v / (η / M)⌋ ↔ (s : ℝ) * η ≤ v := by
    intro v
    rw [Int.le_floor, e1]
    push_cast
    constructor
    · intro hh
      have : (s : ℝ) ≤ v / η := le_of_mul_le_mul_right hh hM'
      rwa [le_div_iff₀ hη] at this
    · intro hh
      have : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
      exact mul_le_mul_of_nonneg_right this hM'.le
  have f1 : ∀ v : ℝ, (s : ℝ) * η ≤ v → ⌊(v - s * η) / η⌋₊ = ⌊v / (η / M)⌋.toNat / M - s := by
    intro v wed_100
    have intermediate_field_valuation_condition_holds_3 : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
    have e2 : (v - s * η) / η = v / η - s := by rw [sub_div, mul_div_cancel_right₀ _ hη.ne']
    have spe_100 : ⌊v / (η / M)⌋.toNat / M = ⌊v / η⌋₊ := by
      rw [Int.floor_toNat, e1, ← Nat.floor_div_natCast, mul_div_cancel_right₀ _ hM'.ne']
    have finite_prime_condition_of_max_valuation_diff := Nat.floor_add_natCast (sub_nonneg.2 intermediate_field_valuation_condition_holds_3) s
    rw [sub_add_cancel] at finite_prime_condition_of_max_valuation_diff
    rw [e2, spe_100]
    omega
  unfold distance_sq_extrapolation_bound
  by_cases hs : (s : ℝ) * η ≤ u
  · have hs' : (s : ℝ) * η ≤ u' := (key u').1 (by rw [← h]; exact (key u).2 hs)
    rw [if_pos hs, if_pos hs', f1 u hs, f1 u' hs', h]
  · have hs' : ¬ (s : ℝ) * η ≤ u' := fun hh => hs ((key u).1 (by rw [h]; exact (key u').2 hh))
    rw [if_neg hs, if_neg hs']

theorem distance_extrapolation_nonneg (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) : 0 ≤ distance_sq_extrapolation_bound η (fun j => (ψ j : ℝ)) s u := by
  unfold distance_sq_extrapolation_bound; split_ifs <;> positivity

theorem localized_piece_congr {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) {u u' : ℝ} (h : ⌊u / η'⌋ = ⌊u' / η'⌋) : localized_function_piece η' l n F i τ u = localized_function_piece η' l n F i τ u' := by
  simp only [localized_function_piece, generic_point_degree_comparison, h]

theorem localized_piece_eq_zero_outside {G : Type*} [Group G] [Fintype G] {η' l : ℝ} (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) (hη : 0 < η') (hl : 0 ≤ l) {u : ℝ} (hu : u < 0 ∨ 2 * l ≤ u) : localized_function_piece η' l n F i τ u = 0 := by
  unfold localized_function_piece
  rcases hu with hu | hu
  · rw [if_neg]
    rintro ⟨h1, -⟩
    have a1 : ⌊u / η'⌋ < 0 := Int.floor_lt.2 (by push_cast; exact div_neg_of_neg_of_pos hu hη)
    have a2 : 0 ≤ ⌈l / η'⌉ := Int.ceil_nonneg (div_nonneg hl hη.le)
    omega
  · split_ifs
    · unfold generic_point_degree_comparison
      rw [if_neg]
      rintro ⟨-, h2⟩
      have e1 := Int.lt_floor_add_one (u / η')
      rw [div_lt_iff₀ hη] at e1
      linarith
    · rfl

theorem localized_piece_le {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) {F : G → ℝ → ℝ} (i : ℕ) (τ : G)
    (hF : ∀ τ u, 0 ≤ F τ u) (u : ℝ) : localized_function_piece η' l n F i τ u ≤ n := by
  unfold localized_function_piece generic_point_degree_comparison
  split_ifs
  all_goals first
    | positivity
    | linarith [hF τ (⌊u / η'⌋ * η' - l), le_max_left (F τ (⌊u / η'⌋ * η' - l)) (F τ ((⌊u / η'⌋ + 1) * η' - l))]

theorem inertia_action_of_finite_order :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      (∀ k, SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k))) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ⟨3, fun GeneratedFunctionAlgebra R hx k => ?_⟩⟩
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have h_loc_23286 : 1 ≤ Real.log GeneratedFunctionAlgebra.x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have h_lt_154 : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have hM : (0 : ℝ) < R.M₀ := by exact_mod_cast R.initial_bound_pos_1
  have complex_coordinates : 0 < GeneratedFunctionAlgebra.η / R.M₀ := div_pos h_lt_154 hM
  have int_109 : 0 < R.Z := by linarith [R.number_field_measure_eq]
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (pow_pos int_109 _) R.scale_pow_le_height
  have h_loc_11420 : R.finite_ball_data.η = GeneratedFunctionAlgebra.η / R.M₀ := R.eta_eq_div
  have hK : (R.finite_ball_data.K : ℝ) * R.finite_ball_data.η = R.initial_index * (GeneratedFunctionAlgebra.η / R.M₀) + Real.log GeneratedFunctionAlgebra.x := by
    rw [R.scale_eq_add, h_loc_11420, ← GeneratedFunctionAlgebra.canonical_order_change_frame]; push_cast; field_simp
  have ha : GeneratedFunctionAlgebra.a₀ = R.finite_ball_data.β * Real.exp (R.finite_ball_data.K * R.finite_ball_data.η) := by
    show GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x = _
    rw [hK, R.beta_eq_exp, mul_assoc, ← Real.exp_add,
      show -(↑R.initial_index * (GeneratedFunctionAlgebra.η / ↑R.M₀)) + (↑R.initial_index * (GeneratedFunctionAlgebra.η / ↑R.M₀) + Real.log GeneratedFunctionAlgebra.x) = Real.log GeneratedFunctionAlgebra.x by ring,
      Real.exp_log hx0]
  have tan_101 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have hlo_146 : 2 * Real.log R.q₀ ≤ R.finite_ball_data.K * R.finite_ball_data.η := by
    have hβ := R.finite_ball_data.beta_condition
    have e1 : R.finite_ball_data.β * (R.q₀ : ℝ) ^ 2 ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := by
      have := R.beta_le; rwa [le_div_iff₀ (by positivity)] at this
    have e2 : (R.q₀ : ℝ) ^ 2 ≤ Real.exp (R.finite_ball_data.K * R.finite_ball_data.η) := by
      have spe_100 : GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x = R.finite_ball_data.β * Real.exp (R.finite_ball_data.K * R.finite_ball_data.η) := ha
      rw [spe_100] at e1
      exact le_of_mul_le_mul_left e1 hβ
    have := Real.log_le_log (by positivity) e2
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    linarith
  have hKs : 0 ≤ (R.initial_index : ℝ) * (GeneratedFunctionAlgebra.η / R.M₀) := by positivity
  have h_le_8727 : GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 := by
    have exc_100 : 1 ≤ Real.log GeneratedFunctionAlgebra.x ^ 2 := one_le_pow₀ h_loc_23286
    have := mul_le_mul_of_nonneg_left exc_100 hx0.le
    linarith
  have h_le_841 : GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) := Nat.le_ceil _
  have h_le_2206 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := Nat.ceil_pos.2 (lt_of_lt_of_le hx0 h_le_8727)
  have h_loc_14487 : GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ (3 : ℝ) := by
    have hl : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h0 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := by linarith
    nlinarith [mul_le_mul hl hl h0 hx0.le]
  have h_loc_21712 : GeneratedFunctionAlgebra.x ^ (3 : ℝ) ≤ R.Z := by
    have e1 : GeneratedFunctionAlgebra.x ^ (3 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [R.parameter_nonneg])
    have e2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ tan_101
    have spe_100 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by positivity
    nlinarith [R.power_product_le_z]
  have h_le_2770 : GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ≤ R.sc'.n := by
    rw [R.n'_eq]; exact Nat.ceil_mono (by linarith)
  have hn : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by
    rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]
    exact_mod_cast Nat.ceil_mono h_le_8727
  have hψ : ∀ ν τ j, ((GeneratedFunctionAlgebra.ψ ν τ j : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := fun ν τ j => by
    have e1 : ((GeneratedFunctionAlgebra.ψ ν τ j : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.num ν := by exact_mod_cast GeneratedFunctionAlgebra.psi_le_num ν τ j
    linarith [GeneratedFunctionAlgebra.num_le ν]
  have h_ne_zero_193 : ∀ b τ u, 0 ≤ GeneratedFunctionAlgebra.ControlledFiberMap b τ u := fun b τ u => by
    unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
    exact Finset.sum_nonneg fun _ _ => distance_extrapolation_nonneg _ _ _ _
  refine ⟨h_le_2206, h_le_2770, R.finite_ball_data, R.weight_condition_1, R.beta_mul_time_le, fun τ => ?_⟩
  refine nonnegative_bound_of_support (f := R.S k τ) R.finite_ball_data ha ?_ ?_ ?_
  · intro u u' h
    rw [h_loc_11420] at h
    cases k with
    | inl ν =>
      show distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u =
        distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u'
      exact extrapolation_bound_congr h_lt_154 R.initial_bound_pos_1 _ _ h
    | inr bi =>
      show localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ u = localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ u'
      unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound
      exact localized_piece_congr _ _ _ _ _ _ h
  · intro u
    cases k with
    | inl ν =>
      show distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible
      unfold distance_sq_extrapolation_bound
      split_ifs
      · exact hψ _ _ _
      · positivity
    | inr bi =>
      show localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ u ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible
      exact (localized_piece_le _ _ _ _ _ (fun τ u => h_ne_zero_193 _ τ u) u).trans hn
  · intro u hu
    rw [hK] at hu
    cases k with
    | inl ν =>
      show distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ≤ 0
      unfold distance_sq_extrapolation_bound
      split_ifs with hs
      · rcases hu with hu | hu
        · have : 0 ≤ (GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η := by positivity
          linarith
        · have e1 := Nat.lt_floor_add_one ((u - GeneratedFunctionAlgebra.start ν * GeneratedFunctionAlgebra.η) / GeneratedFunctionAlgebra.η)
          rw [div_lt_iff₀ h_lt_154] at e1
          have e2 := GeneratedFunctionAlgebra.action_bound_le ν
          have hz := GeneratedFunctionAlgebra.ψ_zero ν τ ⌊(u - GeneratedFunctionAlgebra.start ν * GeneratedFunctionAlgebra.η) / GeneratedFunctionAlgebra.η⌋₊ (by linarith)
          simp [hz]
      · exact le_rfl
    | inr bi =>
      show localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2 τ u ≤ 0
      unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound AuxiliaryParameterBounds.section_induced_morphism
      rw [localized_piece_eq_zero_outside _ _ _ _ complex_coordinates (Real.log_nonneg tan_101)]
      rcases hu with hu | hu
      · exact Or.inl hu
      · right
        show 2 * Real.log R.q₀ ≤ u
        linarith

end ExtendedRiemannHypothesis_1.GaloisAction_2

