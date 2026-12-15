import Mathlib
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace differential_continuity_condition.ClosedProjectiveEmbedding
open Filter Topology

variable {G X : Type} [Group G] [MulAction G X] (h : X → X → ℂ) (j : G → X → ℂ) (n : X → ℝ)
def lie_representation_of_adjoint_generation (x y : X) : ℝ := ‖h x y‖ / (n x * n y)
structure AutomorphyMetricCompatibility : Prop where
  pos : ∀ x, 0 < n x
  automorphy_factor_action : ∀ γ δ x, j (γ * δ) x = j γ (δ • x) * j δ x
  off_diagonal_entry_eq_zero : ∀ γ x, n (γ • x) * ‖j γ x‖ = n x
  diag : ∀ x, h x x = (n x * n x : ℝ)
  one : ∀ x y, x ≠ y → 1 < lie_representation_of_adjoint_generation h n x y
  exi_200 : ∃ (C : ℝ) (c : ℕ), ∀ (γ : G) x y, lie_representation_of_adjoint_generation h n (γ • y) y ≤ C * (lie_representation_of_adjoint_generation h n x y * lie_representation_of_adjoint_generation h n (γ • x) y) ^ c
  sum : ∀ y, ∃ m : ℕ, Summable fun γ : G => (lie_representation_of_adjoint_generation h n (γ • y) y)⁻¹ ^ m
def term (k : ℕ) (y x : X) (γ : G) : ℂ := (h (γ • x) y * j γ x)⁻¹ ^ k
def exists_etale_chart_auxiliary (k : ℕ) (y x : X) : ℂ := ∑' γ, term h j k y x γ

variable {h j n} (K : AutomorphyMetricCompatibility h j n)
include K
theorem AutomorphyMetricCompatibility.derivation_criterion_of_generators (γ : G) (x : X) : j γ x ≠ 0 := fun e => (K.pos x).ne' (by rw [← K.off_diagonal_entry_eq_zero γ x, e, norm_zero, mul_zero])
theorem AutomorphyMetricCompatibility.self (x : X) : lie_representation_of_adjoint_generation h n x x = 1 := by
  have := mul_pos (K.pos x) (K.pos x)
  rw [lie_representation_of_adjoint_generation, K.diag, Complex.norm_real, Real.norm_of_nonneg this.le, div_self this.ne']
theorem AutomorphyMetricCompatibility.finrank_le_sum_local_contributions (x y : X) : 1 ≤ lie_representation_of_adjoint_generation h n x y := by
  by_cases e : x = y
  · rw [e, K.self]
  · exact (K.one x y e).le
theorem AutomorphyMetricCompatibility.eva_108 (x y : X) : h x y ≠ 0 := fun e => by
  have := K.finrank_le_sum_local_contributions x y
  rw [lie_representation_of_adjoint_generation, e, norm_zero, zero_div] at this
  exact absurd this (by norm_num)
theorem AutomorphyMetricCompatibility.norm_theta_term_2 (k : ℕ) (y x : X) (γ : G) :
    ‖term h j k y x γ‖ * (n x * n y) ^ k = (lie_representation_of_adjoint_generation h n (γ • x) y)⁻¹ ^ k := by
  have h1 := norm_pos_iff.2 (K.derivation_criterion_of_generators γ x)
  have h2 := norm_pos_iff.2 (K.eva_108 (γ • x) y)
  rw [term, norm_pow, ← mul_pow, norm_inv, norm_mul, lie_representation_of_adjoint_generation, inv_div, ← K.off_diagonal_entry_eq_zero γ x]
  congr 1
  field_simp
theorem AutomorphyMetricCompatibility.exists_computable_theta_level (k : ℕ) (y x : X) (δ : G) : exists_etale_chart_auxiliary h j k y (δ • x) = j δ x ^ k * exists_etale_chart_auxiliary h j k y x := by
  rw [exists_etale_chart_auxiliary, exists_etale_chart_auxiliary, ← tsum_mul_left, ← (Equiv.mulRight δ).tsum_eq fun γ => j δ x ^ k * term h j k y x γ]
  refine tsum_congr fun γ => ?_
  have := K.derivation_criterion_of_generators δ x
  rw [Equiv.coe_mulRight, term, term, ← mul_pow, K.automorphy_factor_action, mul_smul, ← mul_assoc, mul_inv _ (j δ x), mul_comm (j δ x),
    inv_mul_cancel_right₀ this]
theorem AutomorphyMetricCompatibility.exists_orbit_inverse_power_bound (y : X) : ∃ (m : ℕ) (u : G → ℝ), Summable u ∧ ∀ (γ : G) x,
    (lie_representation_of_adjoint_generation h n x y * lie_representation_of_adjoint_generation h n (γ • x) y)⁻¹ ^ m ≤ u γ := by
  obtain ⟨C, c, hC⟩ := K.exi_200
  obtain ⟨m, hm⟩ := K.sum y
  refine ⟨c * m, _, hm.mul_left (C ^ m), fun γ x => ?_⟩
  have h1 := K.finrank_le_sum_local_contributions (γ • y) y
  have h2 := mul_pos (one_pos.trans_le (K.finrank_le_sum_local_contributions x y)) (one_pos.trans_le (K.finrank_le_sum_local_contributions (γ • x) y))
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith), one_mul]
  exact hC γ x y
theorem AutomorphyMetricCompatibility.exists_exponential_summability (y : X) : ∃ m : ℕ, ∀ R : ℝ, ∃ u : G → ℝ, Summable u ∧ ∀ k, m ≤ k → ∀ x, lie_representation_of_adjoint_generation h n x y ≤ R → ∀ γ,
    ‖term h j k y x γ‖ * (n x * n y) ^ k ≤ u γ := by
  obtain ⟨m, u, hu, h1⟩ := K.exists_orbit_inverse_power_bound y
  refine ⟨m, fun R => ⟨_, hu.mul_left (R ^ m), fun k hk x hx γ => ?_⟩⟩
  have a1 := K.finrank_le_sum_local_contributions x y
  have a2 := K.finrank_le_sum_local_contributions (γ • x) y
  rw [K.norm_theta_term_2]
  refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ a2) hk).trans
    (le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hx m) (h1 γ x) (by positivity)
      (pow_nonneg (by linarith) m)))
  rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by linarith)]
theorem AutomorphyMetricCompatibility.derivation_coordinate_valuation (y : X) : ∃ m : ℕ, ∀ k, m ≤ k → ∃ B : ℝ, ∀ x, ‖exists_etale_chart_auxiliary h j k y x‖ * n x ^ k ≤ B := by
  obtain ⟨m, u, hu, h1⟩ := K.exists_orbit_inverse_power_bound y
  refine ⟨2 * m, fun k hk => ⟨(∑' γ, 2 ^ m * u γ) / n y ^ k, fun x => ?_⟩⟩
  have map_polynomial_family_comp : BddBelow (Set.range fun γ : G => lie_representation_of_adjoint_generation h n (γ • x) y) := ⟨1, Set.forall_mem_range.2 fun γ => K.finrank_le_sum_local_contributions _ _⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => lie_representation_of_adjoint_generation h n (γ • x) y) one_pos
  have p1 := K.pos (δ • x)
  have p2 := K.pos y
  have h2 : ∀ γ, ‖term h j k y (δ • x) γ * ((n (δ • x) * n y) ^ k : ℝ)‖ ≤ 2 ^ m * u γ := fun γ => by
    have a1 := K.finrank_le_sum_local_contributions (δ • x) y
    have a2 := K.finrank_le_sum_local_contributions (γ • δ • x) y
    have a3 := csInf_le map_polynomial_family_comp ⟨γ * δ, rfl⟩
    simp only [mul_smul] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.norm_theta_term_2]
    refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ a2) hk).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ (δ • x)) (by positivity)))
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded (hu.mul_left (2 ^ m)).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, term h j k y (δ • x) γ = _ from K.exists_computable_theta_level k y x δ, norm_mul, norm_pow] at h3
  rw [le_div_iff₀ (by positivity), ← K.off_diagonal_entry_eq_zero δ x]
  refine le_of_eq_of_le ?_ h3
  rw [mul_pow, mul_pow]
  ring
theorem AutomorphyMetricCompatibility.fin (y : X) : Finite (MulAction.stabilizer G y) := by
  obtain ⟨m, hm⟩ := K.sum y
  refine Set.Finite.subset (hm.tendsto_cofinite_zero.eventually_lt_const one_pos) fun γ (hγ : γ • y = y) hh => ?_
  simp only [Set.mem_setOf_eq, hγ, K.self, inv_one, one_pow, lt_irrefl] at hh
open Classical in
theorem AutomorphyMetricCompatibility.uniform_bound_of_projective_generators (y x : X) (e : ℕ) (he : 0 < e) (hx : ∀ γ : G, γ • x = y → x = y ∧ j γ x ^ e = 1) :
    Tendsto (fun m => exists_etale_chart_auxiliary h j (e * m) y x * ((n x * n y) ^ (e * m) : ℝ)) atTop
      (𝓝 (∑' γ : G, if γ • x = y then 1 else 0)) := by
  obtain ⟨m₀, hm⟩ := K.exists_exponential_summability y
  obtain ⟨u, hu, h1⟩ := hm (lie_representation_of_adjoint_generation h n x y)
  have p := mul_pos (K.pos x) (K.pos y)
  have mul_le_small_rpow : ∀ k γ, ‖term h j k y x γ * ((n x * n y) ^ k : ℝ)‖ = ‖term h j k y x γ‖ * (n x * n y) ^ k := fun k γ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [exists_etale_chart_auxiliary, ← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence hu (fun γ => ?_) ((eventually_ge_atTop m₀).mono fun m hm γ =>
    (mul_le_small_rpow _ γ).trans_le (h1 _ (hm.trans (Nat.le_mul_of_pos_left m he)) x le_rfl γ))
  split_ifs with a
  · obtain ⟨rfl, a1⟩ := hx γ a
    refine tendsto_const_nhds.congr fun m => ?_
    rw [term, a, K.diag, Complex.ofReal_pow, ← mul_pow, mul_inv, mul_right_comm,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 p.ne'), one_mul, pow_mul, inv_pow, a1, inv_one, one_pow]
  · have a1 := K.one _ _ a
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [mul_le_small_rpow, K.norm_theta_term_2, pow_mul (lie_representation_of_adjoint_generation h n _ _)⁻¹]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ a1) he.ne')
theorem AutomorphyMetricCompatibility.tendsto_scaled_chart_subsequence (y : X) : ∃ e₀ : ℕ, 0 < e₀ ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ e, 0 < e → e₀ ∣ e →
    Tendsto (fun m => exists_etale_chart_auxiliary h j (e * m) y y * ((n y * n y) ^ (e * m) : ℝ)) atTop (𝓝 s) := by
  classical
  have := K.fin y
  have hf : (MulAction.stabilizer G y : Set G).Finite := Set.toFinite _
  let χ : MulAction.stabilizer G y →* ℂˣ := MonoidHom.mk' (fun γ => Units.mk0 (j γ y) (K.derivation_criterion_of_generators _ _)) fun γ δ =>
    Units.ext ((K.automorphy_factor_action γ δ y).trans (by rw [δ.2]; rfl))
  refine ⟨Nat.card (MulAction.stabilizer G y), Nat.card_pos, _, ?_, fun e he ⟨d, hd⟩ => K.uniform_bound_of_projective_generators y y e he fun γ hγ => ⟨rfl, ?_⟩⟩
  · rw [tsum_eq_sum (s := hf.toFinset) fun γ hγ => if_neg fun a : γ • y = y => hγ (hf.mem_toFinset.2 a),
      Finset.sum_congr rfl fun γ hγ => if_pos (show γ • y = y from hf.mem_toFinset.1 hγ), Finset.sum_const, nsmul_one]
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (hf.mem_toFinset.2 (one_smul G y)))
  · have h1 := congrArg Units.val ((map_pow χ ⟨γ, hγ⟩ _).symm.trans ((congrArg χ pow_card_eq_one').trans (map_one χ)))
    rw [Units.val_pow_eq_pow_val] at h1
    rw [hd, pow_mul, show j γ y ^ _ = 1 from h1, one_pow]
theorem AutomorphyMetricCompatibility.eval_ne_zero_iff_eventually (y : X) : ∃ e : ℕ, 0 < e ∧ ∀ᶠ m in atTop, exists_etale_chart_auxiliary h j (e * m) y y ≠ 0 := by
  obtain ⟨e, he, s, hs, h1⟩ := K.tendsto_scaled_chart_subsequence y
  exact ⟨e, he, ((h1 e he dvd_rfl).eventually_ne hs).mono fun m hm => left_ne_zero_of_mul hm⟩
theorem AutomorphyMetricCompatibility.coefficient_property_of_finite_expansion (y t : X) (field_condition_of_dehomogenization_1 : ∀ γ : G, γ • y ≠ t) : ∃ e : ℕ, 0 < e ∧ ∀ᶠ m in atTop,
    exists_etale_chart_auxiliary h j (e * m) t t * exists_etale_chart_auxiliary h j (e * m) y y - exists_etale_chart_auxiliary h j (e * m) y t * exists_etale_chart_auxiliary h j (e * m) t y ≠ 0 := by
  obtain ⟨e, he, s, hs, h1⟩ := K.tendsto_scaled_chart_subsequence y
  obtain ⟨e', lie_bracket_eq_zero_of_ne, s', hs', h_loc_21736⟩ := K.tendsto_scaled_chart_subsequence t
  have p := mul_pos he lie_bracket_eq_zero_of_ne
  have h2 := K.uniform_bound_of_projective_generators t y _ p fun γ a => absurd a (field_condition_of_dehomogenization_1 γ)
  have h3 := K.uniform_bound_of_projective_generators y t _ p fun γ a => absurd (inv_smul_eq_iff.2 a.symm) (field_condition_of_dehomogenization_1 γ⁻¹)
  simp only [field_condition_of_dehomogenization_1, if_false, tsum_zero] at h2
  have h4 := ((h_loc_21736 _ p (dvd_mul_left _ _)).mul (h1 _ p (dvd_mul_right _ _))).sub (h3.mul h2)
  rw [mul_zero, sub_zero] at h4
  refine ⟨_, p, (h4.eventually_ne (mul_ne_zero hs' hs)).mono fun m hm e0 => hm ?_⟩
  push_cast
  simp only [mul_pow]
  linear_combination ((n t : ℂ) ^ (e * e' * m) * (n y : ℂ) ^ (e * e' * m)) ^ 2 * e0

end differential_continuity_condition.ClosedProjectiveEmbedding
