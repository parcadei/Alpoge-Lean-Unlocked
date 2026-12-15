import P.WeightedIrreducibilityBounds_M35247
import P.IsTranscendenceBasisSumElim_M91571
import P.FinrankAdjoinLeCardOfGaloisLabels_M71608
import P.ExistsAdjoinCoeffsOfValuationCover_M40905

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index Matrix MvPolynomial Filter Topology polynomial_differential_condition_15.K
open W (differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation deriv_eval_eq_sum_linear_coeff_mul_deriv)
open analytic_matrix_data (analytic_at_point)
variable {D : IsHypersurfacePresentation} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {y : complex_coordinate_condition D.n ℝ}
  {u : complex_coordinate_condition D.n ℝ → σ → ℂ} {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : complex_coordinate_condition D.n ℝ → ℂ}
variable (c : ConvexCoordinateChart D β cd)
include c
omit c in
structure WeightedPullbackData (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (α : transform_compatible D.n ℚ) (q : ℕ) (δ : complex_coordinate_condition D.n ℝ → ℂ) : Prop where
  ne : (∀ y ∈ D.X, δ y ≠ 0 ∧ aeval_eq_zero_iff_of_prime_relation α y ∈ D.X) ∧ D.DifferentiablePointGerm δ ∧ ∀ f, D.DifferentiablePointGerm f → D.DifferentiablePointGerm fun x => f (aeval_eq_zero_iff_of_prime_relation α x)
  wr : ∀ s, (∀ j, D.DifferentiablePointGerm (s · j)) → ∀ y ∈ D.X, W.exists_auxiliary_polynomial_degree_bound D β (fun x => s (aeval_eq_zero_iff_of_prime_relation α x)) y = δ y * W.exists_auxiliary_polynomial_degree_bound D β s (aeval_eq_zero_iff_of_prime_relation α y)
  exists_valuation_comparison_family : ∀ M k f, D.OrthogonalTripotentDecomposition M k f → D.OrthogonalTripotentDecomposition (M * q) k fun y => δ y ^ k * f (aeval_eq_zero_iff_of_prime_relation α y)
variable {α : transform_compatible D.n ℚ} {q : ℕ} {δ : complex_coordinate_condition D.n ℝ → ℂ}
theorem exists_congruent_factor (ja : polynomial_differential_condition_15.polynomial_boundedness) (a : D.OrderedFamilyIso D α) {N : ℕ} (n : ∀ i k, (α i k).den ∣ N) (p : 0 < N) :
    ∃ δ, WeightedPullbackData β α (N ^ 2 * (scaled_mul_mem_filtration D.L ℤ).det.natAbs) δ := by
  obtain ⟨-, h, J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := ja D D α N β β a n p c.bs c.bs
  exact ⟨_, ⟨fun y m => ⟨derivation_coordinate_eq_sum y m, a.2.2.2 y m⟩, deriv_eq_sub_base_value, fun f h => (tensor_valuation_bound f h).1⟩, fun s h y m => Eq.trans (congrArg (det_scaled_evaluations_eq_smul _)
    (funext fun j => funext ((tensor_valuation_bound _ (h j)).2 y m))) (det_cons_mul_vec_eq_mul_det (J y) (s (aeval_eq_zero_iff_of_prime_relation α y)) fun j k => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β k) (s · j) (aeval_eq_zero_iff_of_prime_relation α y)),
      fun M k f h => mul_assoc M _ _ ▸ coordinate_ratio_bound M k f h⟩
omit c in
theorem pairing_eq_zero_of_weight_sum_ne_zero : 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun e => L.killing_det_ne_zero (R := ℝ) D.mem
  ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [e, Int.cast_zero]))
theorem uniform_bound_of_orthogonal_decomposition (ja : polynomial_differential_condition_15.polynomial_boundedness) (a : D.OrderedFamilyIso D α) (h : WeightedPullbackData β α q δ) (p : 0 < w) (ho : ∀ i, D.DifferentiablePointGerm (η · i))
    (im : ∀ y ∈ D.X, ∃ I, W.exists_auxiliary_polynomial_degree_bound D β (fun x => η x ∘ I) y ≠ 0)
    (b : ∀ M j f, 0 < M → D.OrthogonalTripotentDecomposition M (w * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖η y‖ ^ j) :
    auxiliary_matrix_minor D w fun y i => δ y ^ w * η (aeval_eq_zero_iff_of_prime_relation α y) i := ⟨p, fun j f m => by
  obtain ⟨δ', h'⟩ := exists_congruent_factor c ja (is_adjoint_weight_basis.Int_101.ordered_family_iso_inv a) (N := ∏ x : _ × _, (α⁻¹ x.1 x.2).den)
    (fun i k => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, k))) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  have e : ∀ x, aeval_eq_zero_iff_of_prime_relation α⁻¹ (aeval_eq_zero_iff_of_prime_relation α x) = x := fun x => ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x)
    ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans ((congrArg (Matrix.map · (Rat.castHom ℝ)) (mul_eq_one_comm.1 (is_adjoint_weight_basis.Int_101.ordered_iso_mul_inv a))).trans
      (Matrix.map_one _ (map_zero _) (map_one _)))))).trans (one_mulVec x)
  refine (b _ j _ (mul_pos three_pos (mul_pos (Nat.pow_pos (Finset.prod_pos fun _ _ => Rat.den_pos _)) pairing_eq_zero_of_weight_sum_ne_zero))
    (h'.exists_valuation_comparison_family 3 _ f m)).imp fun C t y n => ?_
  obtain ⟨I, i⟩ := im y n
  have s := h.wr (fun x => η (aeval_eq_zero_iff_of_prime_relation α⁻¹ x) ∘ I) (fun j => h'.ne.2.2 _ (ho _)) y n
  rw [h'.wr (fun x => η x ∘ I) (fun j => ho _) _ (h.ne.1 y n).2] at s
  simp only [e] at s
  rw [← mul_assoc, right_eq_mul₀ i] at s
  have := mul_le_mul_of_nonneg_left (t _ (h.ne.1 y n).2) (norm_nonneg (δ y ^ (w * j)))
  rw [← norm_mul, ← mul_assoc, ← mul_pow, s, one_pow, one_mul, e, mul_left_comm, pow_mul, norm_pow, ← mul_pow, ← norm_smul] at this
  exact this⟩
theorem germ_rigidity_of_local_constancy (it : analytic_matrix_data.analytic_differentiability_condition_5) (h : WeightedPullbackData β α q δ) (m : y ∈ D.X) (fx : aeval_eq_zero_iff_of_prime_relation α y = y) (li : ∀ u a, analytic_at_point D u y → u y ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y, u (aeval_eq_zero_iff_of_prime_relation α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y, u x = u y) (a : D.DifferentiablePointGerm f) (b : D.DifferentiablePointGerm g) (pair_eq_code_of_equality : f y ≠ 0) (symmetric_shear_conjugation : g y ≠ 0)
    {ρ : ℂ} (e : ∀ x ∈ D.X, f (aeval_eq_zero_iff_of_prime_relation α x) * g x = ρ * (g (aeval_eq_zero_iff_of_prime_relation α x) * f x)) : ∀ x ∈ D.X, f x = f y / g y * g x := by
  have ho := fun f h => (it D f).1.1 h
  have n := (c.continuous_at_gram_of_coordinates b y m).eventually_ne symmetric_shear_conjugation
  refine (it D f).2.2 (fun x => f y / g y * g x) D.X (fun x p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun x p => ⟨ho f a x p, ho _ ((period_comparison_family D).smul_mem b _) x p⟩) y m ((n.and (li (fun x => f x / g x) ρ ?_ (div_ne_zero pair_eq_code_of_equality symmetric_shear_conjugation)
      ((n.and (((c.continuous_at_gram_of_coordinates (h.ne.2.2 g b) y m).eventually_ne ((congrArg g fx).trans_ne symmetric_shear_conjugation)).and self_mem_nhdsWithin)).mono fun x t => ?_))).mono
        fun x t => (div_eq_iff t.1).1 t.2)
  · obtain ⟨φ, p1, p2⟩ := ho f a y m
    obtain ⟨ψ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ho g b y m
    exact ⟨_, p1.div bracket_quadratic_form_le ((definable_formula_exists_arrays.self_of_nhdsWithin m).symm.trans_ne symmetric_shear_conjugation), (p2.and definable_formula_exists_arrays).mono fun x t => congrArg₂ (· / ·) t.1 t.2⟩
  · rw [← mul_div_assoc, div_eq_div_iff t.2.1 t.1, e x t.2.2]; ring
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
