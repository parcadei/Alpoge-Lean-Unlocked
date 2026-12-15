import P.ExistsPowBound_M37232
set_option autoImplicit false
namespace PolynomialMatrix_4
open SiegelGeometry

def period_lattice (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace period_lattice
variable {f f' : ℕ → ℕ} {c c' : ℕ}
theorem const (a : ℕ) : period_lattice a fun _ => a := fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)
theorem analytic_at_matrix_of : period_lattice 1 fun X => X := fun X _ => by simp
theorem mul (h : period_lattice c f) (h' : period_lattice c' f') : period_lattice (c + c') fun X => f X * f' X := fun X hX => by
  rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)
theorem add (h : period_lattice c f) (h' : period_lattice c' f') : period_lattice (max c c' + 1) fun X => f X + f' X := fun X hX => by
  have a : f X ≤ X ^ max c c' := (h X hX).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have b : f' X ≤ X ^ max c c' := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have := Nat.mul_le_mul_left (X ^ max c c') hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
theorem pow (h : period_lattice c f) (n : ℕ) : period_lattice (c * n) fun X => f X ^ n := fun X hX => by
  rw [pow_mul]; exact Nat.pow_le_pow_left (h X hX) n
theorem ex (h : period_lattice c f) : ∃ c', c' = c ∧ ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c' := ⟨c, rfl, h⟩
end period_lattice

theorem closed_projective_embedding_mono {σ : Type} {f : MvPolynomial σ ℤ} {b b' : ℕ} (h : scalar_extension_condition_1.ClosedProjectiveEmbedding f b (2 ^ b)) (hb : b ≤ b') : scalar_extension_condition_1.ClosedProjectiveEmbedding f b' (2 ^ b') :=
  fun t ρ h1 h2 => (h t ρ h1 h2).trans (mul_le_mul (pow_le_pow_right₀ one_le_two hb) (pow_le_pow_right₀ h1 hb)
    (by positivity) (by positivity))
theorem closed_embedding_pow_sub_one {σ : Type} (i : σ) {n Y : ℕ} (h : n + 1 ≤ Y) : scalar_extension_condition_1.ClosedProjectiveEmbedding (MvPolynomial.X i ^ n - 1) Y (2 ^ Y) := fun t ρ h1 h2 => by
  rw [map_sub, map_pow, MvPolynomial.aeval_X, map_one]
  have a : ‖t i ^ n‖ ≤ ρ ^ Y := by
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (h2 i) n).trans (pow_le_pow_right₀ h1 (by omega))
  have b : 1 ≤ ρ ^ Y := one_le_pow₀ h1
  have c : (2 : ℝ) ≤ 2 ^ Y := le_self_pow₀ one_le_two (by omega)
  have d := norm_sub_le (t i ^ n) 1
  rw [norm_one] at d
  nlinarith
theorem number_field_log_product_formula_3 (M : ℕ) : ∃ C : ℕ, C = (M + 1) * M ∧ ∑ p ∈ Finset.range (M + 1), Real.log p ≤ C := ⟨_, rfl, by
  have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (fun p : ℕ => Real.log p) (M : ℝ) fun p hp =>
    (Real.log_le_self (Nat.cast_nonneg p)).trans (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)))
  simpa using this⟩

variable {g M b b' c c' : ℕ}
theorem Num_100.mono (h : Num_100 g M b) (hb : b ≤ b') : Num_100 g M b' := by
  have exi_122 : (0 : ℝ) < b := Nat.cast_pos.2 (h.localized_indicator_weight_sub_eq.trans_le h.le.1)
  have map_polynomial_family_comp : (b : ℝ) ≤ b' := Nat.cast_le.2 hb
  have bi : 1 / (b' : ℝ) ≤ 1 / b := one_div_le_one_div_of_le exi_122 map_polynomial_family_comp
  refine ⟨h.low, ⟨h.le.1.trans hb, h.le.2.trans hb⟩, h.dvd, h.field_tower_polynomial_criterion, h.exists_independent_descent, h.as, ⟨h.red.1, h.red.2.1, h.red.2.2.trans
    (by exact_mod_cast hb)⟩, h.base, fun τ hτ => ?_, fun τ k _ c₀ y h1 h2 h3 => (h.sz τ k c₀ y h1 h2 h3).trans ?_,
    fun c => ?_, fun e c => ?_⟩
  · obtain ⟨⟨i, h1⟩, h2, h3⟩ := h.decay τ hτ
    have s0 : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => (hτ.1.2.diag_pos (i := i)).le
    exact ⟨⟨i, bi.trans h1⟩, fun i => (h2 i).trans map_polynomial_family_comp, fun T hT => (h3 T hT).trans (by gcongr)⟩
  · have analytic_at_of_local_condition : 0 ≤ Real.log |(NumberField.discr k : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast    Module.finrank_pos
    gcongr
  · obtain ⟨P, p0, p1, p2⟩ := h.derivation_comparison_of_transcendence_basis c
    exact ⟨P, p0, closed_projective_embedding_mono p1 hb, p2⟩
  · obtain ⟨P, p0, p1, p2⟩ := h.exists_compatible_ring_extension e c
    exact ⟨P, p0, p1.trans hb, p2⟩
theorem graded_analytic_condition.mono (h : graded_analytic_condition g M b) (hb : b ≤ b') : graded_analytic_condition g M b' := fun τ k η h1 h2 =>
  let ⟨N, n1, power_growth_estimate_of_le_pow⟩ := h τ k η h1 h2
  ⟨N, n1, power_growth_estimate_of_le_pow.trans (pow_le_pow_right₀ (by have := h2.1; have : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _; linarith) hb)⟩
theorem period_bound_condition_1.mono (h : period_bound_condition_1 g M b) (hb : b ≤ b') : period_bound_condition_1 g M b' := fun c₀ =>
  let ⟨𝓔, e0, e1⟩ := h c₀
  ⟨𝓔, fun f hf => closed_projective_embedding_mono (e0 f hf) hb, e1⟩
theorem uniform_level_bound_1.mono (h : uniform_level_bound_1 g M b) (hb : b ≤ b') : uniform_level_bound_1 g M b' := ⟨h.1.mono hb, h.2.1.mono hb, h.2.2.mono hb⟩
theorem theta_frame_condition_2.mono (h : theta_frame_condition_2 g M c) (hc : c ≤ c') : theta_frame_condition_2 g M c' := fun τ k N h1 h2 => by
  have analytic_at_of_local_condition : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have w : (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c' :=
    pow_le_pow_right₀ (by have : 0 ≤ Module.finrank ℚ k * Real.log (3 * N) := by positivity
                          linarith) hc
  rcases h τ k N h1 h2 with ⟨a, s, s0, hs⟩ | ⟨𝔫, X, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩
  · exact Or.inl ⟨a.trans w, s, s0, fun i => ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 w)⟩⟩
  · exact Or.inr ⟨𝔫, X, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack.trans w⟩
end PolynomialMatrix_4
