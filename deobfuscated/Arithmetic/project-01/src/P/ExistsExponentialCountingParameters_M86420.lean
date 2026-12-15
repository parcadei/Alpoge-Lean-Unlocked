import P.FiniteRelationWitnesses_M99403
import P.ContDiffAtSmulFderivApply_M72489
set_option autoImplicit false
noncomputable section
open MvPolynomial Module NumberField
namespace SmoothHypersurfaces_1.EffectiveForm_1
open IntegralExtensionTheory

def arithmetic_polynomial_eq.ex (c c₂ c₃ σ : ℕ) : ℕ := 2 ^ (c₃ + (c₂ * (1 + 1) + c + 1) + 1 + ((6 * σ + 13) ^ σ + (σ + 0 + 1 + (c₂ * (1 + 1) + c + 1) + 1) + 1 + σ) + 1)

theorem arithmetic_polynomial_eq.exists_computable_bound (arithmetic_analytic_parametrization_base_change : primrec_computable_arithmetic_closure) {c c₂ c₃ : ℕ → ℕ} (h : Computable c) (h₂ : Computable c₂) (h₃ : Computable c₃) : Computable fun σ => arithmetic_polynomial_eq.ex (c σ) (c₂ σ) (c₃ σ) σ := by
  have ad := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((arithmetic_analytic_parametrization_base_change f g).2 p q).1
  have mu := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((arithmetic_analytic_parametrization_base_change f g).2 p q).2.1
  have exists_uniform_valuation_bound_of_is_algebraic := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((arithmetic_analytic_parametrization_base_change f g).2 p q).2.2.1
  have k : ∀ m : ℕ, Computable fun _ : ℕ => m := fun m => Computable.const m
  have i : Computable fun σ : ℕ => σ := Computable.id
  have a := ad (ad (mu h₂ (k (1 + 1))) h) (k 1)
  exact exists_uniform_valuation_bound_of_is_algebraic (k 2) (ad (ad (ad (ad h₃ a) (k 1)) (ad (ad (ad (exists_uniform_valuation_bound_of_is_algebraic (ad (mu (k 6) i) (k 13)) i) (ad (ad (ad (ad i (k 0)) (k 1)) a) (k 1))) (k 1)) i)) (k 1))

theorem arithmetic_polynomial_eq.exists_exponential_counting_parameters (block_diagonal_adjoint : dedekind_domain_arithmetic_condition_2) {c c₂ c₃ n d σ : ℕ} {N E : ℝ} (exists_symplectic_action_with_shift : 1 ≤ N) (inverse_matrix_relations : 0 ≤ E) (hE : E ≤ norm_sq_mul_pow_le_sum_of_squares c₂ 1 (norm_sq_mul_pow_le_sum_of_squares c 1 N)) (hn : n ≤ σ) (hd : d ≤ σ) :
    c₃ * norm_sq_mul_pow_le_sum_of_squares c₂ 1 (norm_sq_mul_pow_le_sum_of_squares c 1 N) * ((6 * n + 13) ^ n * (d * N * E)) ^ d ≤ (2 * N) ^ arithmetic_polynomial_eq.ex c c₂ c₃ σ := by
  have is_compatible_lie_extension : 0 ≤ N := zero_le_one.trans exists_symplectic_action_with_shift
  have p : ∀ x, N ≤ norm_sq_mul_pow_le_sum_of_squares x 1 N := fun x => (block_diagonal_adjoint x 0 1 1 0 N N le_rfl exists_symplectic_action_with_shift).1
  have mul : ∀ {u v : ℝ} {x y : ℕ}, 0 ≤ v → u ≤ norm_sq_mul_pow_le_sum_of_squares x 1 N → v ≤ norm_sq_mul_pow_le_sum_of_squares y 1 N → u * v ≤ norm_sq_mul_pow_le_sum_of_squares (x + y + 1) 1 N := fun {_ _ x y} v0 hu wed_100 =>
    (mul_le_mul hu wed_100 v0 (is_compatible_lie_extension.trans (p x))).trans (block_diagonal_adjoint x y 1 1 0 N N le_rfl exists_symplectic_action_with_shift).2.2.2.1
  have nat : ∀ {k K : ℕ}, k ≤ K → (k : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares K 1 N := fun {_ K} h => (Nat.cast_le.2 h).trans (block_diagonal_adjoint 0 0 1 1 K N N le_rfl exists_symplectic_action_with_shift).2.1
  have a := ((block_diagonal_adjoint c₂ c 1 1 1 N N le_rfl exists_symplectic_action_with_shift).2.2.2.2.2.2.1 le_rfl).1
  have scaled_product_le_scaled_sq : ((6 * n + 13) ^ n : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares ((6 * σ + 13) ^ σ) 1 N := by
    have := nat ((Nat.pow_le_pow_left (by omega : 6 * n + 13 ≤ 6 * σ + 13) n).trans (Nat.pow_le_pow_right (by omega) hn))
    push_cast at this
    exact this
  have b := mul (by positivity) scaled_product_le_scaled_sq (mul inverse_matrix_relations (mul is_compatible_lie_extension (nat hd) (p 0)) (hE.trans a))
  have b' := ((pow_le_pow_left₀ (by positivity) b d).trans (block_diagonal_adjoint _ 0 1 1 d N N le_rfl exists_symplectic_action_with_shift).2.2.2.2.1).trans
    ((block_diagonal_adjoint _ _ 1 1 0 N N le_rfl exists_symplectic_action_with_shift).2.2.1 (Nat.add_le_add_left hd _) le_rfl le_rfl)
  exact mul (by positivity) (mul (inverse_matrix_relations.trans hE) (nat (le_refl c₃)) a) b'

theorem shafarevich_finiteness_of_norm_bound : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → ray_independence_condition → homogeneous_polynomial_valuation_tests → place_sum_condition → lattice_basis_coordinate_bound → uniform_parameter_condition → shafarevich_finiteness_2 := by
  rintro arithmetic_analytic_parametrization_base_change block_diagonal_adjoint exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker ⟨f₂, k₂, tm⟩ integral_field_realization_norm_of_coords ⟨f₃, k₃, nonarchimedean_sum_le_one_mul⟩ pow_100 ⟨f, k₁, ms⟩
  refine ⟨_, arithmetic_polynomial_eq.exists_computable_bound arithmetic_analytic_parametrization_base_change k₁ k₂ k₃, fun n d hd F D hF padic_field_derivation hD => ?_⟩
  have hc : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 1 → ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → ThetaValueCompatibility N F →
      ∃ g : GL (Fin n) K, ∀ α, arithmetic_point_condition (norm_sq_mul_pow_le_sum_of_squares (f (n + d)) 1 (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α) := fun K _ _ e N F p q r => by
    have := ms (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) hd K N F p q r
    rwa [e] at this
  have h₂ : ∀ (L : Type) [Field L] [NumberField L] (F : MvPolynomial (Fin n) L) (H : ℝ), finrank ℚ L = 1 → 1 ≤ H → F.IsHomogeneous d → IsSmoothForm_1 F → (∀ α, Pol_100 H (F.coeff α)) →
      ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares (f₂ (n + d)) 1 H ∧ SublatticeShiftAndTailConditions d D (norm_sq_mul_pow_le_sum_of_squares (f₂ (n + d)) 1 H) (C ((b : L) ^ d) * F) := fun L _ _ F H e p q r t => by
    obtain ⟨b, D, exi_122, padic_field_derivation, l, u⟩ := tm (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) (by omega) L F H p q r t
    have u' := u L
    rw [Algebra.algebraMap_self, MvPolynomial.map_id] at u'
    rw [e] at l u'
    exact ⟨b, D, exi_122, padic_field_derivation, l, u'⟩
  have h₃ := nonarchimedean_sum_le_one_mul (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _)
  have h₄ := pow_100 n
  have hQ := hF.map (Int.castRingHom ℚ)
  obtain ⟨-, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators, -⟩ := exists_subst_hom_preserving_constant n ℚ (map (Int.castRingHom ℚ) F)
  obtain ⟨g, hg⟩ := hc ℚ (finrank_self ℚ) D.natAbs _ (Int.natAbs_pos.2 padic_field_derivation) hQ fun O h => ⟨map (Int.castRingHom O) F, by rw [map_map, RingHom.ext_int (RingHom.comp _ _)],
    cont_diff_at_smul_fderiv_apply hD ((O.valuation_eq_one_iff _).2 (by
      show O.valuation (D : ℚ) = 1
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rcases abs_choice (D : ℚ) with e | e
      · rwa [e] at h
      · rwa [e, Valuation.map_neg] at h))⟩
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs padic_field_derivation
  have H1 : 1 ≤ norm_sq_mul_pow_le_sum_of_squares (f (n + d)) 1 |(D : ℝ)| := exists_symplectic_action_with_shift.trans (block_diagonal_adjoint _ 0 1 1 0 _ 0 le_rfl exists_symplectic_action_with_shift).1
  simp only [discr_rat, Int.cast_one, abs_one, mul_one, Nat.cast_natAbs, Int.cast_abs] at hg
  obtain ⟨b, E, exi_122, inverse_matrix_relations, hE, t1, t2, matrix_submodule_bound_combined⟩ := h₂ ℚ _ _ (finrank_self ℚ) H1 (mul_vec_eq_zero_of_det_ne_zero g.val d hQ) (det_102 g (cont_diff_at_smul_fderiv_apply hD (Int.cast_ne_zero.2 padic_field_derivation).isUnit)) fun α =>
    ⟨⟨1, one_pos, Nat.cast_one.trans_le H1, by rw [Nat.cast_one, one_mul]; exact (hg α).1⟩, (hg α).2⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin n) ℚ, γ.val = (b : ℚ) • g.val := ⟨Units.mk0 (b : ℚ) (Nat.cast_ne_zero.2 exi_122.ne') • g, rfl⟩
  rw [← determinant_product_equations_of_pos _ _ d hQ, ← hγ] at t1 t2 matrix_submodule_bound_combined
  have io (y : ℚ) : (∀ O : ValuationSubring ℚ, y ∈ O) ↔ IsIntegral ℤ y := by simpa using rel_index_eq_map_mul_ker.1 ℚ 1 y one_pos
  have t0 : (d * D * E : ℤ) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) padic_field_derivation) (by omega)
  have exists_uniform_adjoint_residual_bound (O : ValuationSubring ℚ) := (integral_field_realization_norm_of_coords n d ℚ O _ hQ).2.2 γ ((d * D * E : ℤ) : ℚ) hd (intCast_mem O _) (fun α => ⟨by rw [coeff_map]; exact intCast_mem O _, (io _).2 (t1 α) O⟩)
    (by push_cast; exact (integral_field_realization_norm_of_coords n d ℚ O _ hQ).2.1 _ _ (natCast_mem O E) (low hF hD O)) (by
      rw [mul_comm]
      push_cast
      exact (integral_field_realization_norm_of_coords n d ℚ O _ (mul_vec_eq_zero_of_det_ne_zero γ.val d hQ)).2.1 _ _ (mul_mem (natCast_mem O d) (intCast_mem O D)) (t2 O))
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_invertible_matrix_of_embeddings t0 fun i j => ⟨(io _).1 fun O => (exists_uniform_adjoint_residual_bound O i j).1, (io _).1 fun O => (exists_uniform_adjoint_residual_bound O i j).2⟩
  obtain ⟨β, hβ⟩ := h₄ _ _ Q (finrank_fin_fun ℤ) bracket_quadratic_form_le
  obtain ⟨u, hu⟩ := definable_formula_exists_arrays _ β hβ
  refine ⟨u, fun α => ?_⟩
  have T1 : (1 : ℝ) ≤ |((d * D * E : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs t0
  have curve_point_bound_of_auxiliary_bounds : (1 : ℝ) ≤ (6 * n + 13) ^ n := one_le_pow₀ (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have k := (h₃ _ _ ((mul_vec_eq_zero_of_det_ne_zero γ.val d hQ).map (algebraMap ℚ ℂ)) ((Nat.one_le_cast.2 inverse_matrix_relations).trans hE)).2 (((γ⁻¹).val * u.val.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) _ (matrix_submodule_bound_combined _).1
    (one_le_mul_of_one_le_of_one_le curve_point_bound_of_auxiliary_bounds T1) hu α
  rw [← ((exists_subst_hom_preserving_constant n ℚ _).2.2.2.2.2.1 ℂ _).1, s2, Units.mul_inv_cancel_left, ← ((exists_subst_hom_preserving_constant n ℤ F).2.2.2.2.2.1 ℚ _).1, coeff_map, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast] at k
  rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at k
  have := k.trans (arithmetic_polynomial_eq.exists_exponential_counting_parameters block_diagonal_adjoint exists_symplectic_action_with_shift (Nat.cast_nonneg E) hE (Nat.le_add_right n d) (Nat.le_add_left d n))
  exact_mod_cast this
end SmoothHypersurfaces_1.EffectiveForm_1
