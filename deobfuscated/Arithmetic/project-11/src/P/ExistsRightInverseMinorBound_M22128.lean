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
  filter_upwards [eval_threshold_atom 100, aeval_bind_of_aeval_eq 100 2, eventually_scale_bounds] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace CountingScaleBounds
variable {s : Sc} (h : CountingScaleBounds s)
include h
theorem prime_measure_estimate_pos : 0 < s.t := by linarith [h.t]
theorem prime_measure_le_square : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem exi_138 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.prime_measure_le_square]
theorem one_le_log_norm_discr_sum : 1 ≤ s.lam := by linarith [h.exi_138]
theorem eventually_lambda_pos : 0 < s.lam := by linarith [h.exi_138]
theorem scale_function_pos (a : ℕ) : 0 < s.eval_append_rename_right a := pow_pos (inv_pos.2 h.prime_measure_estimate_pos) a
theorem inverse_unit_bound_pos (c : ℕ) : 0 < s.inu_100 c := pow_pos (inv_pos.2 h.eventually_lambda_pos) c
theorem weighted_valuation_bound {a b : ℕ} (hab : a ≤ b) : s.eval_append_rename_right b ≤ s.eval_append_rename_right a :=
  pow_le_pow_of_le_one (inv_pos.2 h.prime_measure_estimate_pos).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem inverse_unit_intertwines_antitone {a b : ℕ} (hab : a ≤ b) : s.inu_100 b ≤ s.inu_100 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.eventually_lambda_pos).le (inv_le_one_of_one_le₀ h.one_le_log_norm_discr_sum) hab
theorem inverse_unit_weight_le_one (c : ℕ) : s.inu_100 c ≤ 1 := h.inverse_unit_intertwines_antitone (Nat.zero_le c)
theorem scale_mul_inverse_one : s.lam * s.inu_100 1 = 1 := by rw [Sc.inu_100, pow_one, mul_inv_cancel₀ h.eventually_lambda_pos.ne']
theorem pow_mul_shift (r a : ℕ) : s.t ^ r * s.eval_append_rename_right (a + r) = s.eval_append_rename_right a := by
  rw [Sc.eval_append_rename_right, Sc.eval_append_rename_right, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.prime_measure_estimate_pos.ne', one_pow, mul_one]
theorem hundred_mul_succ_le (a : ℕ) : 100 * s.eval_append_rename_right (a + 1) ≤ s.eval_append_rename_right a := by
  rw [← h.pow_mul_shift 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.scale_function_pos _).le
theorem hundred_mul_le_of_lt {a b : ℕ} (hab : a < b) : 100 * s.eval_append_rename_right b ≤ s.eval_append_rename_right a :=
  le_trans (mul_le_mul_of_nonneg_left (h.weighted_valuation_bound hab) (by norm_num)) (h.hundred_mul_succ_le a)
theorem scaled_evaluation_le_one {a : ℕ} (ha : 0 < a) : 100 * s.eval_append_rename_right a ≤ 1 := h.hundred_mul_le_of_lt ha
theorem pow_le_span_bounded_monomials {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le_log_norm_discr_sum hab
theorem norm_pow_sub_pow_lt_one {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.exi_138 (pow_pos h.eventually_lambda_pos a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.pow_le_span_bounded_monomials hab
theorem one_le_relation_prime_pow (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le_log_norm_discr_sum
theorem abs_add_pow_le {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.norm_pow_sub_pow_lt_one ha, h.norm_pow_sub_pow_lt_one hb, h.one_le_relation_prime_pow m]
theorem scaled_square_le_lambda_sq : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.eventually_lambda_pos]
theorem le_cube : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le_log_norm_discr_sum.trans h.J) three_ne_zero
theorem parameter_le_twice_square : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.one_le_log_norm_discr_sum]
end CountingScaleBounds

theorem uniform_log_bound_on_powers (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ k ≤ m,
    400 * Real.log (s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [eventually_pairing_and_power_bounds n h, eval_threshold_atom (400 * ((m + 1) * ((n + 4) * C₀ + 21))), eval_threshold_atom 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := by
    have := Real.log_le_self (x := s.exists_valuation_adapted_coordinates n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.FinitePlacePairing at this
    linarith
  have ten_101 : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ ^ (m + 1) :=
    calc ((s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ * s.exists_valuation_adapted_coordinates n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.exists_valuation_adapted_coordinates n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.FinitePlacePairing n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.FinitePlacePairing
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem exists_prime_power_lower_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 1 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [eventually_pairing_and_power_bounds n h, eval_threshold_atom 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.FinitePlacePairing, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem choose_outside_small_exception {C₀ : ℕ} {J ε : ℝ} {α : TupleClosureAxioms C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : hol_101 ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, hol_101 ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem residue_generator_uniformization {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : siegel_uniformization_1 (exists_geometric_bound_of_generators q l) :=
  (uniformization_row_sum hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (uniform_fibers_of_equiv (Equiv.funUnique Unit _))
theorem locality_preserved {q : ℕ} {X : characteristic_locus → ZMod q} (h : Loc X) : Loc (exists_uniform_adjoint_residual_bound X) := h.comp fun x => (x.val : ℤ)
theorem abs_residue_representative_le_modulus {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (ω : characteristic_locus) : |(exists_uniform_adjoint_residual_bound X ω : ℝ)| ≤ q := by
  rw [exists_uniform_adjoint_residual_bound, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem uniformization_of_indep {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X) (hi : Indep X V) : siegel_uniformization_1 (valuation_of_directional_difference X V) :=
  (Indep.finite_polynomial_system_estimate hX hi fun v => Equiv.addRight (v : ZMod q)).1
theorem reindex_inv_reindex_1 {Γ : Type} (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem reindex_inv_cancel {Γ : Type} (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem exists_ne_factorial_exp_bound (q : ℕ) (m : prime_measure_index) : ∃ l, m ≠ sum_sq_norm_inner_matrix_mul_vec_eq q l :=
  (exists_factorial_index_outside q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem prime_power_window_iteration {Y : Type*} {St : ℕ → Y → Prop} {Num_100 : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → Num_100 y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ Num_100 y := by
  by_contra none
  have h_loc_13151 : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, h_loc_11452⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := h_loc_13151 M le_rfl
  linarith [hN y]

end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
