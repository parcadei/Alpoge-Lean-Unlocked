module

public import P.ExistsUniformAdjointResidualBound_M84161

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
open MetricCone

structure CountingScaleBounds (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem eventually_counting_scale_bounds : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, CountingScaleBounds s := by
  filter_upwards [eval_threshold_atom 100, aeval_bind_of_aeval_eq 100 2, eventually_mul_pow_le_scale 1 1] with s h₁ h₂ h₃
    using ⟨h₁, h₂, by simpa using h₃⟩

namespace CountingScaleBounds
variable {s : Sc} (h : CountingScaleBounds s)
include h
theorem prime_measure_estimate_pos : 0 < s.t := by linarith [h.t]
theorem prime_measure_le_square : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem exi_138 : 100 ≤ s.lam := by nlinarith [h.t, h.lam]
theorem one_le_log_norm_discr_sum : 1 ≤ s.lam := by linarith [h.exi_138]
theorem eventually_lambda_pos : 0 < s.lam := by linarith [h.exi_138]
theorem scale_function_pos (a : ℕ) : 0 < s.eval_append_rename_right a := pow_pos (inv_pos.2 h.prime_measure_estimate_pos) a
theorem inverse_unit_bound_pos (c : ℕ) : 0 < s.inu_100 c := pow_pos (inv_pos.2 h.eventually_lambda_pos) c
theorem weighted_valuation_bound {a b : ℕ} (hab : a ≤ b) : s.eval_append_rename_right b ≤ s.eval_append_rename_right a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.prime_measure_estimate_pos.le) (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem inverse_unit_intertwines_antitone {a b : ℕ} (hab : a ≤ b) : s.inu_100 b ≤ s.inu_100 a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.eventually_lambda_pos.le) (inv_le_one_of_one_le₀ h.one_le_log_norm_discr_sum) hab
theorem inverse_unit_weight_le_one (c : ℕ) : s.inu_100 c ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 h.eventually_lambda_pos.le) (inv_le_one_of_one_le₀ h.one_le_log_norm_discr_sum)
theorem scale_mul_inverse_one : s.lam * s.inu_100 1 = 1 := by
  rw [Sc.inu_100, pow_one, mul_inv_cancel₀ h.eventually_lambda_pos.ne']
theorem pow_mul_shift (r a : ℕ) : s.t ^ r * s.eval_append_rename_right (a + r) = s.eval_append_rename_right a := by
  rw [Sc.eval_append_rename_right, Sc.eval_append_rename_right, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.prime_measure_estimate_pos.ne', one_pow,
    mul_one]
theorem hundred_mul_succ_le (a : ℕ) : 100 * s.eval_append_rename_right (a + 1) ≤ s.eval_append_rename_right a := by
  have h₁ : 100 * s.t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h.prime_measure_estimate_pos]; exact h.t
  rw [Sc.eval_append_rename_right, Sc.eval_append_rename_right, pow_succ]; nlinarith [pow_pos (inv_pos.2 h.prime_measure_estimate_pos) a]
theorem hundred_mul_le_of_lt {a b : ℕ} (hab : a < b) : 100 * s.eval_append_rename_right b ≤ s.eval_append_rename_right a :=
  (mul_le_mul_of_nonneg_left (h.weighted_valuation_bound hab) (by norm_num)).trans (h.hundred_mul_succ_le a)
theorem scaled_evaluation_le_one {a : ℕ} (ha : 0 < a) : 100 * s.eval_append_rename_right a ≤ 1 := by
  simpa [Sc.eval_append_rename_right] using h.hundred_mul_le_of_lt ha
theorem pow_le_span_bounded_monomials {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le_log_norm_discr_sum hab
theorem norm_pow_sub_pow_lt_one {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b := by
  have := h.pow_le_span_bounded_monomials hab; rw [pow_succ'] at this; nlinarith [h.exi_138, pow_pos h.eventually_lambda_pos a]
theorem one_le_relation_prime_pow (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le_log_norm_discr_sum
theorem abs_add_pow_le {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.norm_pow_sub_pow_lt_one ha, h.norm_pow_sub_pow_lt_one hb, pow_pos h.eventually_lambda_pos m]
theorem scaled_square_le_lambda_sq : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.eventually_lambda_pos]
theorem le_cube : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le_log_norm_discr_sum.trans h.J) (by norm_num)
theorem parameter_le_twice_square : s.J ≤ 2 * s.J ^ 2 := by
  nlinarith [le_self_pow₀ (h.one_le_log_norm_discr_sum.trans h.J) two_ne_zero, sq_nonneg s.J]

end CountingScaleBounds

theorem exists_prime_power_lower_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 1 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [eventually_le_scale 1] with s hs using Nat.ceil_pos.2 (pow_pos (by linarith) _)
theorem uniform_log_bound_on_powers (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ k ≤ m,
    400 * Real.log (s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [eventually_pairing_and_power_bounds n h, exists_prime_power_lower_bound n h, eval_threshold_atom (800 + 400 * m * ((n + 4) * C₀ + 21)), eval_threshold_atom 1]
    with s hD hb hc h₁ k hk
  have hB : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := by exact_mod_cast hb
  have log_height_le_of_size_bound : ((s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) : ℝ) ≤ 3 * (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ m := by
    push_cast; linarith [pow_le_pow_right₀ hB hk, one_le_pow₀ (n := m) hB]
  have hl := Real.log_le_log (by positivity) log_height_le_of_size_bound
  rw [Real.log_mul (by norm_num) (pow_pos (by linarith) m).ne', Real.log_pow] at hl
  have h3 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hD.2.1 (Nat.cast_nonneg m)
  have ht := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ s.t)
  rw [Sc.FinitePlacePairing] at hm
  nlinarith

theorem choose_outside_small_exception {C₀ : ℕ} {J ε : ℝ} {α : TupleClosureAxioms C₀ J → Type*} [∀ p, Nonempty (α p)]
    {Q : ∀ p, α p → Prop}
    (h : hol_101 ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, hol_101 ε fun p => Q p (f p) := by
  classical
  refine ⟨fun p => if hp : ∃ x, Q p x then hp.choose else Classical.arbitrary _, h.mono le_rfl ?_⟩
  exact fun p hp => by simpa only [hp, ↓reduceDIte] using hp.choose_spec

theorem residue_generator_uniformization {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : siegel_uniformization_1 (exists_geometric_bound_of_generators q l) :=
  FiniteMeasureModels.siegel_uniformization_of_card_eq (factorial_exp_bound_spec hq l)
    ((FiniteMeasureModels.singleton_configuration_card hq l).trans (ZMod.card q).symm)
theorem locality_preserved {q : ℕ} {X : characteristic_locus → ZMod q} (h : Loc X) : Loc (exists_uniform_adjoint_residual_bound X) := h.comp fun x => (x.val : ℤ)
theorem abs_residue_representative_le_modulus {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : |(exists_uniform_adjoint_residual_bound X ω : ℝ)| ≤ q := by
  show |(((X ω).val : ℤ) : ℝ)| ≤ q
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem uniformization_of_indep {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X)
    (hi : Indep X V) : siegel_uniformization_1 (valuation_of_directional_difference X V) :=
  (hi.finite_polynomial_system_estimate hX fun v => Equiv.addRight (v : ZMod q)).1
theorem reindex_inv_reindex_1 {Γ : Type} (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z := by
  rw [← FiniteMeasureModels.reindex_mul, inv_mul_cancel]; rfl
theorem reindex_inv_cancel {Γ : Type} (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ Z) = Z := by
  rw [← FiniteMeasureModels.reindex_mul, mul_inv_cancel]; rfl
theorem exists_ne_factorial_exp_bound (q : ℕ) (m : prime_measure_index) : ∃ l, m ≠ sum_sq_norm_inner_matrix_mul_vec_eq q l :=
  ⟨m.2 + 1, fun e => Nat.succ_ne_self m.2 (congrArg Prod.snd e).symm⟩

theorem prime_power_window_iteration {Y : Type*} {St : ℕ → Y → Prop} {Num_100 : Y → Prop} {N : Y → ℝ}
    {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → Num_100 y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ Num_100 y := by
  by_contra hno
  push Not at hno
  have key : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i
    induction i with
    | zero => intro _; obtain ⟨y, hy, hy'⟩ := start; exact ⟨y, hy, by simpa using hy'⟩
    | succ i ih =>
      intro hi
      obtain ⟨y, hy, hy'⟩ := ih (Nat.le_of_succ_le hi)
      rcases step i hi y hy (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
        with hg | ⟨y', hy₂, h_ne_zero_942⟩
      · exact absurd hg (hno i hi y hy)
      · exact ⟨y', hy₂, by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := key M le_rfl
  linarith [hN y]

end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
