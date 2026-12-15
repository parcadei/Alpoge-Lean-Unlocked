import P.InseparableResidueComparison_M45289
import P.IdealParameterBoundOfPolynomialPair_M77817

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces_1 (arithmetic_point_condition Pol_100)
open SmoothHypersurfaces_1.EffectiveForm_1 (norm_sq_mul_pow_le_sum_of_squares dedekind_domain_arithmetic_condition_2)
open SmoothHypersurfaces_1.PolynomialGrowth (valuation_factors_eq_one)

namespace NumberFieldSpecialization
theorem sq_le_sum_norm_pow_sq {m u Z : ℝ} (u1 : 1 ≤ u) (rational_matrix_subspace_power_bounds : 1 ≤ Z) (e : u ^ 2 = m + 1) (l : m ≤ Z * u) : u ≤ (2 : ℕ) * Z := by
  have : u ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
  push_cast
  linarith

theorem weighted_monomial_mem {c r c₀ : ℕ} {X H : ℝ} (l : r ≤ c₀) (first_variable_not_mem_ideal : 0 ≤ X) (H1 : 1 ≤ H) : norm_sq_mul_pow_le_sum_of_squares c r (X * H) ≤ norm_sq_mul_pow_le_sum_of_squares c r X * H ^ (2 * c₀) ^ c := by
  rw [norm_sq_mul_pow_le_sum_of_squares, norm_sq_mul_pow_le_sum_of_squares, ← mul_assoc, mul_pow (2 * X)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H1 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 l) c)) (by positivity)

theorem exists_quartic_duplication_matrix (o : ReductionAndAtlasHypotheses) (block_diagonal_adjoint : dedekind_domain_arithmetic_condition_2) {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : matrix_coordinate_polynomial s N K} (hF : cone_transform_condition n d a b F)
    {r σ q c₁ c₂ cm c₆ M c : ℕ} {nat_matrix_to_real : ℕ → ℕ} {Δ : ℝ} (r1 : 1 ≤ r) (h_arg_2992 : r ≤ σ) (a2 : 1 ≤ Δ) (hM : 0 < M) (q0 : 0 < q)
    (hG : uniform_polynomial_criterion M fun O => valuation_polynomial_bounds n d a b O F)
    (hq : ∀ F' : matrix_coordinate_polynomial s N K, cone_transform_condition n d a b F' → uniform_polynomial_criterion q fun O => valuation_polynomial_bounds n d a b O F' → iterated_derivative_bound (N - (n + 1)) d O F')
    (abv_100 : ∀ F' : matrix_coordinate_polynomial s N K, cone_transform_condition n d a b F' → ∀ H : ℝ, 1 ≤ H → (∀ α, Pol_100 H (F'.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c₆ * H ^ c₆ ∧
      ∀ α, arithmetic_point_condition (c₆ * H ^ c₆) ((C ((t : K) ^ ((s + 1) * d)) * F').coeff α))
    (h2 : ∀ F' : matrix_coordinate_polynomial s N K, cone_transform_condition n d a b F' → ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (uniform_polynomial_criterion M fun O => iterated_derivative_bound (N - (n + 1)) d O F') →
      (∀ α, Pol_100 H (F'.coeff α)) → ∃ c₀ ≤ c₂, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ (2 * (2 * c₀) ^ nat_matrix_to_real c₀) →
        matrix_polynomial_height_bound (c₀ * r) (norm_sq_mul_pow_le_sum_of_squares c₂ r (M * Δ) * H') F')
    (h1 : ∀ c₀, σ ≤ c₀ → ∀ H : ℝ, 1 ≤ H → matrix_polynomial_height_bound (c₀ * r) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c₁ r Δ ∧
      bounded_linear_change_condition (M * t) 1 g ∧ ∀ α, Pol_100 (norm_sq_mul_pow_le_sum_of_squares (nat_matrix_to_real c₀) r (M * Δ * H)) ((matrix_action_on_polynomial g.val F).coeff α))
    (hm : ∀ c ≤ c₂, nat_matrix_to_real c ≤ cm) (hc : 2 * c₆ + 2 * cm + 2 * c₂ + q + c₁ + 11 ≤ c) :
    ∃ g : GL (Fin N) K, ∀ α, arithmetic_point_condition (norm_sq_mul_pow_le_sum_of_squares c r (M * Δ)) ((matrix_action_on_polynomial g.val F).coeff α) := by
  have combine_algebra_blocks := o.matrix_action_on_polynomial
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have l1 : ∀ c (H : ℝ), 1 ≤ H → H ≤ norm_sq_mul_pow_le_sum_of_squares c r H := fun c H h => (block_diagonal_adjoint c 0 r r 0 H H r1 h).1
  have exists_square_decomposition_of_quartic : ∀ k : ℕ, (k : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares k r (M * Δ) := fun k => (block_diagonal_adjoint 0 0 r r k _ 1 r1 hX).2.1
  have exi_119 : ∀ {c c' : ℕ} {H H' : ℝ}, 1 ≤ H → c ≤ c' → H ≤ H' → norm_sq_mul_pow_le_sum_of_squares c r H ≤ norm_sq_mul_pow_le_sum_of_squares c' r H' := fun h l l' => (block_diagonal_adjoint _ _ r r 0 _ _ r1 h).2.2.1 l le_rfl l'
  have vector_submodule_of_matrix : ∀ c, 1 ≤ norm_sq_mul_pow_le_sum_of_squares c r (M * Δ) := fun c => hX.trans (l1 c _ hX)
  have scaled_det_eq_of_mem_span : ∀ {c c' : ℕ} {x y : ℝ}, 0 ≤ y → x ≤ norm_sq_mul_pow_le_sum_of_squares c r (M * Δ) → y ≤ norm_sq_mul_pow_le_sum_of_squares c' r (M * Δ) → x * y ≤ norm_sq_mul_pow_le_sum_of_squares (c + c' + 1) r (M * Δ) := fun frame_residual h h' =>
    (mul_le_mul h h' frame_residual (zero_le_one.trans (vector_submodule_of_matrix _))).trans (block_diagonal_adjoint _ _ r r 0 _ 1 r1 hX).2.2.2.1
  have cp : ∀ {c c' c'' : ℕ} {x : ℝ}, 1 ≤ x → x ≤ norm_sq_mul_pow_le_sum_of_squares c' r (M * Δ) → c ≤ c'' → norm_sq_mul_pow_le_sum_of_squares c r x ≤ norm_sq_mul_pow_le_sum_of_squares (c'' * (1 + 1) + c' + 1) r (M * Δ) := fun x1 h l =>
    (exi_119 x1 l h).trans ((block_diagonal_adjoint _ _ r r 1 _ 1 r1 hX).2.2.2.2.2.2.1 (one_mul r).ge).1
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ (c k : ℕ), norm_sq_mul_pow_le_sum_of_squares c r (M * Δ) ^ k ≤ norm_sq_mul_pow_le_sum_of_squares (c + k) r (M * Δ) := fun c k => (block_diagonal_adjoint c 0 r r k _ 1 r1 hX).2.2.2.2.1
  obtain ⟨m, ⟨g, t, t0, t1, compatible_lift_of_unit_eval, sz⟩, exi_136⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c₁ r Δ ∧ bounded_linear_change_condition (M * t) 1 g ∧ ∀ α, Pol_100 (m + 1 : ℕ) ((matrix_action_on_polynomial g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := PolynomialHeightBounds.all (matrix_action_on_polynomial (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, Nat.cast_one.trans_le (a2.trans (l1 _ _ a2)), fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : cone_transform_condition n d a b (matrix_action_on_polynomial g.val F) := (((o.finite_field_condition_2 s N n d a b K F).1 hF).1 g).1
  have m1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  obtain ⟨c₀, analytic_at_of_local_condition, h_ne_zero_1027, h2⟩ := h2 _ hF' (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) m1 (fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_factors_eq_one O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := compatible_lift_of_unit_eval O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.field_valuation_condition s N n d a b K O F hF.multiadditive_extension).2.2 (hG O (valuation_factors_eq_one O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq _ hF' O v1 f) sz
  obtain ⟨H, H1, scaled_pairing_coeff_square_bound⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * (2 * c₀) ^ nat_matrix_to_real c₀) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow m1 (by positivity), Real.rpow_inv_natCast_pow (by positivity) (mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega)))⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 scaled_pairing_coeff_square_bound.ge
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have evr_100 : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ norm_sq_mul_pow_le_sum_of_squares (q + c₁ + 1 + 0 + 1) r (M * Δ) :=
    (show ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) by push_cast; ring).trans_le (scaled_det_eq_of_mem_span (c := q + c₁ + 1) (c' := 0) (zero_le_one.trans hX)
      (scaled_det_eq_of_mem_span t.cast_nonneg (exists_square_decomposition_of_quartic q) (t1.trans (exi_119 a2 le_rfl (le_mul_of_one_le_left (zero_le_one.trans a2) a1)))) (l1 0 _ hX))
  have blm_100 : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  obtain ⟨e, he, DedekindArithmetic_10⟩ : ∃ e, e = 2 * c₂ + q + c₁ + 3 ∧ norm_sq_mul_pow_le_sum_of_squares c₂ r (((q * (M * t) : ℕ) : ℝ) * Δ) ≤ norm_sq_mul_pow_le_sum_of_squares e r (M * Δ) :=
    ⟨_, by omega, cp (c'' := c₂) blm_100 evr_100 le_rfl⟩
  obtain ⟨g', t', u0, u1, h_integrable_59, sz'⟩ := h1 c₀ h_ne_zero_1027 (norm_sq_mul_pow_le_sum_of_squares e r (M * Δ) * H) (one_le_mul_of_one_le_of_one_le (vector_submodule_of_matrix e) H1)
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((combine_algebra_blocks s N K F).2.2.2.2.2.1 L _).1, (combine_algebra_blocks s N L _).2.1] at this
      exact PolynomialHeightBounds.mono this (mul_le_mul_of_nonneg_right DedekindArithmetic_10 H0)⟩
  have h_le_4436 : 1 ≤ M * Δ * norm_sq_mul_pow_le_sum_of_squares e r (M * Δ) := one_le_mul_of_one_le_of_one_le hX (vector_submodule_of_matrix e)
  have mem_subfield_of_algebraic_sequence : 1 ≤ H ^ (2 * c₀) ^ nat_matrix_to_real c₀ := one_le_pow₀ H1
  obtain ⟨z, hz, singleton_height_bound_iff⟩ : ∃ z, z = 2 * cm + e + 2 ∧ norm_sq_mul_pow_le_sum_of_squares (nat_matrix_to_real c₀) r (M * Δ * (norm_sq_mul_pow_le_sum_of_squares e r (M * Δ) * H)) ≤ norm_sq_mul_pow_le_sum_of_squares z r (M * Δ) * H ^ (2 * c₀) ^ nat_matrix_to_real c₀ := by
    refine ⟨cm * (1 + 1) + (0 + e + 1) + 1, by omega, ?_⟩
    rw [← mul_assoc]
    exact (weighted_monomial_mem (h_arg_2992.trans h_ne_zero_1027) (zero_le_one.trans h_le_4436) H1).trans (mul_le_mul_of_nonneg_right
      (cp h_le_4436 (scaled_det_eq_of_mem_span (zero_le_one.trans (vector_submodule_of_matrix e)) (l1 0 _ hX) le_rfl) (hm _ analytic_at_of_local_condition)) (zero_le_one.trans mem_subfield_of_algebraic_sequence))
  rw [mul_comm 2, pow_mul] at scaled_pairing_coeff_square_bound
  generalize H ^ (2 * c₀) ^ nat_matrix_to_real c₀ = u at scaled_pairing_coeff_square_bound mem_subfield_of_algebraic_sequence singleton_height_bound_iff
  have le : (m : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares z r (M * Δ) * u := (Nat.le_floor_iff (mul_nonneg (zero_le_one.trans (vector_submodule_of_matrix z)) (zero_le_one.trans mem_subfield_of_algebraic_sequence))).1 (not_lt.1 (exi_136 _
    ⟨g', t', u0, u1, h_integrable_59, fun α => PolynomialHeightBounds.mono (sz' α) (singleton_height_bound_iff.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares (2 + z + 1 + 2) r (M * Δ) := scaled_pairing_coeff_square_bound.ge.trans ((pow_le_pow_left₀ (zero_le_one.trans mem_subfield_of_algebraic_sequence)
    ((sq_le_sum_norm_pow_sq mem_subfield_of_algebraic_sequence (vector_submodule_of_matrix z) (scaled_pairing_coeff_square_bound.trans (Nat.cast_succ m)) le).trans (scaled_det_eq_of_mem_span (zero_le_one.trans (vector_submodule_of_matrix z)) (exists_square_decomposition_of_quartic 2) le_rfl)) 2).trans (exists_uniform_valuation_bound_of_is_algebraic _ 2))
  obtain ⟨w, wei_121, -, hT⟩ := abv_100 _ hF' _ (vector_submodule_of_matrix _) fun α => PolynomialHeightBounds.mono (sz α) fin
  have tez_100 : (w : K) ≠ 0 := Nat.cast_ne_zero.2 wei_121.ne'
  rw [← ((combine_algebra_blocks s N K _).2.2.2.1 d hF.multiadditive_extension).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ tez_100, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ tez_100, one_smul, Units.inv_mul]⟩, fun α => NumberFieldValuation.mono (hT α)
      ((scaled_det_eq_of_mem_span (pow_nonneg (zero_le_one.trans (vector_submodule_of_matrix _)) _) (exists_square_decomposition_of_quartic c₆) (exists_uniform_valuation_bound_of_is_algebraic _ c₆)).trans (exi_119 hX (by omega) le_rfl))⟩
end NumberFieldSpecialization

theorem discrete_condition_of_pos_le : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_ideal_hypothesis_1 → arithmetic_extension_condition_7 → dedekind_integrality_condition_18 → matrix_height_bound_of_power_majorant → ideal_norm_condition_5 → uniform_parameter_condition fun b r σ => 0 < b ∧ r ≤ σ := by
  rintro o e local_congruence_of_intertwining ⟨q, cartier_operator_of_perfect_field, hq⟩ ⟨c₆, valuation_extension_of_approximation, abv_100⟩ ge ⟨c₁, c1, nat_matrix_to_real, cr, h1⟩
  have ad := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.primitive_recursive f g).2 a b).1
  have mu := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.primitive_recursive f g).2 a b).2.1
  have two : Computable fun _ : ℕ => 2 := Computable.const 2
  obtain ⟨c₂, c2, h2⟩ := ge (fun c => 2 * (2 * c) ^ nat_matrix_to_real c) (mu two ((e.primitive_recursive _ nat_matrix_to_real).2 (mu two Computable.id) cr).2.2.1)
  obtain ⟨g₁, a1, m1, l1⟩ := local_congruence_of_intertwining c₁ c1
  obtain ⟨directional_data_of_sequence, degree_factor, mem_theta_addition_law_iff, lR⟩ := local_congruence_of_intertwining nat_matrix_to_real cr
  refine ⟨fun σ => 2 * c₆ σ + 2 * directional_data_of_sequence (c₂ σ) + 2 * c₂ σ + q σ + g₁ σ + 11,
    ad (ad (ad (ad (ad (mu two valuation_extension_of_approximation) (mu two (degree_factor.comp c2))) (mu two c2)) cartier_operator_of_perfect_field) a1) (Computable.const 11), ?_⟩
  rintro σ s N n d a b K _ _ F l ha hF ⟨hb, h_arg_2992⟩ M hM hG
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have : c₁ N ≤ g₁ σ := (l1 N).trans (m1 (by omega))
  exact NumberFieldSpecialization.exists_quartic_duplication_matrix (c₁ := c₁ N) (cm := directional_data_of_sequence (c₂ σ)) o e.log_exp_condition hF finrank_pos h_arg_2992 a2 hM (hq σ s N n d a b K F l ha hF).1 hG (fun F' h => (hq σ s N n d a b K F' l ha h).2)
    (fun F' h H H1 => (abv_100 σ s N n d a b K F' l ha h H H1).2) (fun F' h => h2 σ s N n d a b K F' l ha h hb h_arg_2992)
    (fun c₀ l' H H1 => h1 c₀ s N n d a b K F (l.trans l') ha hF hb M H hM H1 hG) (fun c h => (lR c).trans (mem_theta_addition_law_iff h))
    (Nat.add_le_add_right (Nat.add_le_add_left this _) 11)

end ProjectiveVarieties_1.E
