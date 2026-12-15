import P.IsAdicCompleteSpanGenerator_M49723
import P.ExistsUniformResidueBound_M76108
import P.ExistsSpanningFamiliesOfPowerBound_M47800
import P.ContDiffAtComplexLinearApply_M73811

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weighted_residue_bound
open Matrix Complex Metric Filter Topology finite_scale_index finite_scale_index.filtration_degree_additivity Polynomial
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings deriv_div_sub_of_eigenvectors)

theorem exists_polynomial_of_unit_derivative {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F']
    [NormedSpace ℂ F'] (f : E →L[ℂ] F) (g : E →L[ℂ] F') {K M : ℝ} (h : ∀ a, K * ‖a‖ < 1 → ‖f a‖ ≤ M * ‖g a‖) (a : E) :
    ‖f a‖ ≤ M * ‖g a‖ := by
  obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small (K * ‖a‖) one_pos).and self_mem_nhdsWithin).exists
  have := h ((s : ℂ) • a) (by rw [norm_smul, Complex.norm_of_nonneg s0.le]; linarith)
  rw [map_smul, map_smul, norm_smul, norm_smul, Complex.norm_of_nonneg s0.le, mul_left_comm] at this
  exact le_of_mul_le_mul_left this s0
theorem bounded_integer_polynomial_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : Module.End ℂ E} (i : ∀ w, T w = 0 → w = 0) {M : ℝ} (FreeGradedGenerators : 1 ≤ M)
    (h : ∀ a, ‖T a‖ ≤ M * ‖a‖) (R m : ℕ) : ∀ P : ℤ[X], P ≠ 0 → P.natDegree < m → (∀ i, |P.coeff i| ≤ R) → aeval T P = 0 →
      ∀ w, ‖w‖ ≤ m * (R * M ^ m) * ‖T w‖ := by
  have pb : ∀ (j : ℕ) a, ‖(T ^ j) a‖ ≤ M ^ j * ‖a‖ := fun j a => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', mul_assoc]; exact (h _).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  induction m with
  | zero => exact fun P _ l => absurd l (Nat.not_lt_zero _)
  | succ m ih =>
    intro P p l c e w
    have c' : ∀ i, |P.divX.coeff i| ≤ R := fun i => coeff_divX (p := P) ▸ c _
    by_cases z : P.coeff 0 = 0
    · have k := X_mul_divX_add P
      rw [z, C_0, add_zero] at k
      have p' : P.divX ≠ 0 := fun o => p (by rw [← k, o, mul_zero])
      refine (ih _ p' (by rw [← k, natDegree_X_mul p'] at l; omega) c' (LinearMap.ext fun u => i _ ?_) w).trans ?_
      · rw [← k, map_mul, aeval_X] at e
        exact LinearMap.congr_fun e u
      · gcongr <;> first | omega | linarith
    rw [← divX_mul_X_add P, map_add, map_mul, aeval_X, aeval_C, aeval_eq_sum_range' (natDegree_divX_le.trans_lt l)] at e
    have k := congrArg norm (eq_neg_of_add_eq_zero_right (LinearMap.congr_fun e w))
    rw [norm_neg, Module.End.mul_apply, LinearMap.sum_apply, eq_intCast, Module.End.intCast_apply, norm_zsmul ℂ, norm_intCast] at k
    refine (le_mul_of_one_le_left (norm_nonneg w) (by exact_mod_cast Int.one_le_abs z)).trans (k.trans_le ((norm_sum_le_of_le _
      (n := fun _ => R * M ^ (m + 1) * ‖T w‖) fun j o => ?_).trans_eq (by simp [mul_assoc])))
    rw [LinearMap.smul_apply, norm_zsmul ℂ, norm_intCast, mul_assoc]
    exact mul_le_mul (by exact_mod_cast c' j) ((pb _ _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ FreeGradedGenerators
      (Finset.mem_range.1 o).le) (norm_nonneg _))) (norm_nonneg _) R.cast_nonneg
theorem polynomial_intertwine_of_linear {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] {β : E → complex_coordinate_condition n ℂ} (a : ∀ u v, β (u + v) = β u + β v)
    (s : ∀ (z : ℂ) u, β (z • u) = z • β u) {T : Module.End ℂ E} {A : transform_compatible n ℝ} (h : ∀ w, β (T w) = A.map ofReal *ᵥ β w) (P : ℤ[X]) :
    ∀ w, β (aeval T P w) = (aeval A P).map ofReal *ᵥ β w := by
  induction P using Polynomial.induction_on with
  | C z =>
    intro w
    rw [aeval_C, aeval_C, eq_intCast, eq_intCast, Module.End.intCast_apply, ← Int.cast_smul_eq_zsmul ℂ, s,
      show (z : transform_compatible n ℝ).map ofReal = (z : transform_compatible n ℂ) from map_intCast ofRealHom.mapMatrix z, intCast_mulVec]
  | add p q hp hq => intro w; rw [map_add, map_add, LinearMap.add_apply, a, hp, hq, Matrix.map_add _ ofReal_add, add_mulVec]
  | monomial j z ih =>
    intro w
    rw [pow_succ, ← mul_assoc, map_mul (aeval T), map_mul (aeval A), aeval_X, aeval_X, Module.End.mul_apply, ih, h, mulVec_mulVec]
    exact congrArg (· *ᵥ _) (Matrix.map_mul (f := ofRealHom)).symm
theorem one_add_pow_add_le (m : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ m + t ≤ 1 + 2 ^ m * t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one h0), mul_nonneg (mul_nonneg (sub_nonneg.2
      (one_le_pow₀ (one_le_two (α := ℝ)) (n := m))) h0) (sub_nonneg.2 h1)]
theorem valuation_eq_one_and_power_bound {n : ℕ} {J T : transform_compatible n ℝ} (H : ∀ w, T *ᵥ J *ᵥ w = 0 → J *ᵥ w = 0) {ξ : complex_coordinate_condition n ℂ} (h : T.map ofReal *ᵥ J.map ofReal *ᵥ ξ = 0) :
    J.map ofReal *ᵥ ξ = 0 := by
  have r : ∀ (A : transform_compatible n ℝ) (v : complex_coordinate_condition n ℂ), re ∘ (A.map ofReal *ᵥ v) = A *ᵥ (re ∘ v) ∧ im ∘ (A.map ofReal *ᵥ v) = A *ᵥ (im ∘ v) :=
    fun A v => ⟨funext fun i => by simp [mulVec, dotProduct], funext fun i => by simp [mulVec, dotProduct]⟩
  exact funext fun i => Complex.ext (congrFun ((r J ξ).1.trans (H _ (by rw [← (r J ξ).1, ← (r T _).1, h]; rfl))) i)
    (congrFun ((r J ξ).2.trans (H _ (by rw [← (r J ξ).2, ← (r T _).2, h]; rfl))) i)

variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X)
include hy
theorem quadratic_form_comparison_under_exp {v : complex_coordinate_condition D.n ℝ} (p : v ∈ D.pp y) {l : ℝ} (a : N.ProductFieldAutomorphism D (NormedSpace.exp (ad D.L ℝ v)))
    (h : ∀ w, quadratic_forms_eq_sum_embeddings D (NormedSpace.exp (ad D.L ℝ v) *ᵥ y) w ≤ l * quadratic_forms_eq_sum_embeddings D y w ∧ quadratic_forms_eq_sum_embeddings D y w ≤ l * quadratic_forms_eq_sum_embeddings D (NormedSpace.exp (ad D.L ℝ v) *ᵥ y) w) (w) :
    quadratic_forms_eq_sum_embeddings D y ((NormedSpace.exp (ad D.L ℝ v) - 1) *ᵥ w) ≤ 2 * (l - 1) * quadratic_forms_eq_sum_embeddings D y w := by
  obtain ⟨u, rfl⟩ := p
  obtain ⟨c⟩ := L.auxiliary_hypotheses_of_self_adjoint (L.fiber_matrix_pos_def (L.mem_homogeneous_system_1 hy)) ((L.adjoint_mul_vec_condition (L.mem_homogeneous_system_1 hy) u).sym (L.mem_homogeneous_system_1 hy))
  have i := L.exp_mul_exp_neg (ad D.L ℝ (ad D.L ℝ y *ᵥ u))
  have s := SeparatingCoordinateFamily.exists_spanning_families_of_power_bound (c.sym Real.exp)
  have s' := SeparatingCoordinateFamily.exists_spanning_families_of_power_bound (c.sym (Real.exp ∘ Neg.neg))
  have q := (c.pos (Real.exp ∘ Neg.neg) fun _ _ => Real.exp_pos _).posSemidef.dotProduct_mulVec_nonneg
  rw [← (L.exp_ad_and_neg_eq c).1] at s
  rw [← (L.exp_ad_and_neg_eq c).2] at s' q
  rw [mulVecLin_apply] at a h ⊢
  generalize NormedSpace.exp (-ad D.L ℝ (ad D.L ℝ y *ᵥ u)) = g' at *
  generalize NormedSpace.exp (ad D.L ℝ (ad D.L ℝ y *ᵥ u)) = g at *
  have shifted_commutator_sandwich_eq_zero := (h (g *ᵥ w)).2
  have mul_106 := (h (g *ᵥ g' *ᵥ w)).1
  have e1 : g *ᵥ g' *ᵥ w = w := by rw [mulVec_mulVec, i, one_mulVec]
  have e2 : g' *ᵥ g *ᵥ w = w := by rw [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
  rw [is_adjoint_weight_basis.Std.quadratic_pairing_invariant_1 a] at shifted_commutator_sandwich_eq_zero mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := q (g *ᵥ w - w)
  have scaled_product_le_scaled_sq := quadratic_embedding_sum_nonneg ⟨y, hy⟩ (w - g' *ᵥ w)
  have connected_invariant_open_comparison := s w w
  have card_orthogonal_set_le := s' w w
  have differential_generating_system_seven := s w (g' *ᵥ w)
  rw [show L.finite_type_of_open_fiber_point D.L y = D.exists_exponential_summability y from rfl] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection connected_invariant_open_comparison card_orthogonal_set_le differential_generating_system_seven
  simp only [quadratic_forms_eq_sum_embeddings, star_trivial, ← mulVec_mulVec, mulVec_sub, sub_mulVec, one_mulVec, e1, e2, sub_dotProduct, dotProduct_sub]
    at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq differential_generating_system_seven ⊢
  linarith
variable {N : Seminorm ℝ (complex_coordinate_condition D.n ℝ)} (hN : ∀ v, N v ^ 2 = quadratic_forms_eq_sum_embeddings D y v)
include hN
theorem is_transcendence_basis_sum_elim (P : Submonoid (transform_compatible D.n ℝ)) : (𝓝 (1 : P)).HasBasis (0 < ·) fun r : ℝ => {u | ∀ v, N ((u.1 - 1) *ᵥ v) ≤ r * N v} := by
  obtain ⟨μ, S, mu_ne_zero, S0, a⟩ := is_adjoint_weight_basis.Std.exists_rescaled_parameter_bounds hy
  replace a : ∀ v, √μ * ‖v‖ ≤ N v ∧ N v ≤ √S * ‖v‖ := fun v =>
    ⟨(abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt mu_ne_zero.le, hN]; exact (a v).1) (apply_nonneg N v)).2,
      (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt S0.le, hN]; exact (a v).2) (by positivity)).2⟩
  replace mu_ne_zero := Real.sqrt_pos.2 mu_ne_zero
  replace S0 := Real.sqrt_pos.2 S0
  generalize √μ = μ, √S = S at *
  refine (exists_integer_basis_of_coeff_bound P).to_hasBasis (fun r (tendsto_inv_pow_at_top_zero : 0 < r) => ⟨μ * r / S, by positivity, fun u h i j => le_of_mul_le_mul_left ?_ mu_ne_zero⟩)
    fun r (tendsto_inv_pow_at_top_zero : 0 < r) => ⟨r * μ / (S * (D.n + 1)), by positivity, fun u h v => (a _).2.trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (a v).1 tendsto_inv_pow_at_top_zero.le))⟩
  · have := ((mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) mu_ne_zero.le).trans (a _).1).trans ((h (Pi.single j 1)).trans
      (mul_le_mul_of_nonneg_left (a _).2 (by positivity)))
    rwa [Pi.norm_single, norm_one, mul_one, div_mul_cancel₀ _ S0.ne', mulVec_single_one] at this
  · refine (le_div_iff₀' S0).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => le_trans (show ‖∑ q, (u.1 - 1) p q * v q‖ ≤ _ from
      norm_sum_le_of_le _ fun q _ => (norm_mul _ _).trans_le (mul_le_mul (h p q) (norm_le_pi_norm v q) (norm_nonneg _)
        (by positivity))) ?_)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq (by field_simp)
end PolynomialMethods.weighted_residue_bound
