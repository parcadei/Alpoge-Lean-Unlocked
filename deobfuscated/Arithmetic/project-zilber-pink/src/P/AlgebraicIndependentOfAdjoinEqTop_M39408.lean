import P.PolynomialExpressionBoundMapOfMonomial_M23094
import P.DeterminantProductEquationsOfFintype_M88316
import P.LieWordBoundOfInjectiveSumElim_M31884

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
open Matrix NormedSpace Filter Topology int_102 finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings ModularDivisibilityData)
open polynomial_differentiation_condition_1.A
variable {D D₀ : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z A A' Y : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {g g' : transform_compatible D.n ℝ} {y : complex_coordinate_condition D.n ℝ}

theorem continuous_matrix_exp : Continuous (exp : transform_compatible m ℝ → transform_compatible m ℝ) := by open scoped Matrix.Norms.Operator in exact exp_continuous
theorem exists_column_submatrix_factorization (h : g ∈ BoundedCentralizerWitness D) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := ⟨mul_nonsing_inv _ (finite_family_of_mem_centralizer h).1.1, nonsing_inv_mul _ (finite_family_of_mem_centralizer h).1.1⟩
theorem algebraic_independent_of_adjoin_eq_top {P : transform_compatible D.n ℝ → Prop} (o : P 1) (k : ∀ g x, P g → P (exp (ad D.L ℝ x) * g)) : ∀ g ∈ BoundedCentralizerWitness D, P g :=
  constant_of_local_ad_invariance isPreconnected_connectedComponentIn subset_rfl one_mem_bounded_centralizer univ_mem (fun g _ x _ _ => ⟨k g x, fun u => by
    simpa only [← mul_assoc, ad_neg_2, mul_eq_one_comm.1 (exp_mul_exp_neg (ad D.L ℝ x)), one_mul] using k _ (-x) u⟩) o
theorem continuous_at_period_matrix {n : ℕ} {A B C : transform_compatible n ℝ} (i : A⁻¹ * A = 1) (h : A * B = C * A) : A⁻¹ * C = B * A⁻¹ := by
  rw [← mul_one (_ * C), ← mul_eq_one_comm.1 i, mul_assoc, ← mul_assoc C, ← h, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem function_algebra_obstruction {U E : Fin 2 → transform_compatible m ℝ} {p : transform_compatible m ℝ} (i : ∀ j, (U j)⁻¹ * U j = 1) (c : U 0 * p = p * U 0) :
    (U 0 * E 0 * (U 0)⁻¹ * p).rank = (E 0 * p).rank ∧
      (U 1 * E 1 * (U 1)⁻¹ * (U 0 * E 0 * (U 0)⁻¹ * p)).rank = (E 1 * (U 1)⁻¹ * U 0 * E 0 * p).rank := by
  have l := fun B : transform_compatible m ℝ => rank_mul_eq_left_of_isUnit_det _ B (isUnit_det_of_right_inverse (i 0))
  have r := fun j (B : transform_compatible m ℝ) => rank_mul_eq_right_of_isUnit_det _ B (isUnit_det_of_left_inverse (i j))
  rw [mul_assoc _ _ p, continuous_at_period_matrix (i 0) c, ← mul_assoc, ← mul_assoc, l, l]
  simp only [mul_assoc, r, and_self]
variable (ρ a Y) in
def hypersurface_coefficient_family (t : transform_compatible D.n ℚ) : Prop := Commute Y (bifiltration_and_deriv_compatibility_of_over a) ∧ ∀ x, bifiltration_and_deriv_compatibility_of_over t *ᵥ x = x → Commute Y (optional_sum_weight ρ x)
theorem hypersurface_coefficient_family.exists_alg_equiv_of_fixed_values {t} (h : hypersurface_coefficient_family ρ a Y t) (u : Lift ρ ψ a g A) (u' : Lift ρ ψ a g' A') (i : g * g' = 1) (c : g' * bifiltration_and_deriv_compatibility_of_over t = bifiltration_and_deriv_compatibility_of_over t * g') :
    hypersurface_coefficient_family ρ a (A * Y * A') t := ⟨(Commute.mul_left u.2.1 h.1).mul_left u'.2.1, fun x f => show _ = _ by
  rw [mul_assoc, u'.2.2, ← mul_assoc, mul_assoc A, (h.2 _ (by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, f])).eq, ← mul_assoc, u.2.2,
    mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, mul_assoc]⟩
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem exists_analytic_local_left_inverse (h : g ∈ BoundedCentralizerWitness D) (u : Lift ρ ψ a g A) : Lift ρ ψ a g⁻¹ A⁻¹ := have i := lift_inverse p u
  ⟨by rw [← congrArg (A⁻¹ᵀ * · * A⁻¹) u.1, mul_assoc, mul_assoc, i.2.1, mul_one, ← mul_assoc, ← transpose_mul, i.2.1, transpose_one, one_mul],
    continuous_at_period_matrix i.1 u.2.1, fun x => continuous_at_period_matrix i.1 (by rw [u.2.2, mulVec_mulVec, (exists_column_submatrix_factorization h).1, one_mulVec])⟩
theorem complex_linear_part_basis (i) : Commute (bifiltration_and_deriv_compatibility_of_over (e i)) (bifiltration_and_deriv_compatibility_of_over a) := Commute.map (p.inv i).2.2.2.2.2.1.symm rational_matrix_to_real_1
theorem eval_product_coeff_relation (i) : bifiltration_and_deriv_compatibility_of_over (e i) * bifiltration_and_deriv_compatibility_of_over (e i) = bifiltration_and_deriv_compatibility_of_over (e i) := (map_mul rational_matrix_to_real_1 _ _).symm.trans (congrArg rational_matrix_to_real_1 (p.inv i).2.2.2.1)
theorem hom_200 (i) : bifiltration_and_deriv_compatibility_of_over (t i) * bifiltration_and_deriv_compatibility_of_over (t i) = 1 := (map_mul rational_matrix_to_real_1 _ _).symm.trans ((congrArg rational_matrix_to_real_1 (p.inv i).2.1).trans (map_one rational_matrix_to_real_1))
theorem conjugate_idempotent (u : Lift ρ ψ a g A) (i) : A * bifiltration_and_deriv_compatibility_of_over (e i) * A⁻¹ * (A * bifiltration_and_deriv_compatibility_of_over (e i) * A⁻¹) = A * bifiltration_and_deriv_compatibility_of_over (e i) * A⁻¹ := by
  rw [mul_assoc, mul_assoc A _ A⁻¹, ← mul_assoc A⁻¹, (lift_inverse p u).1, one_mul, mul_assoc, ← mul_assoc (bifiltration_and_deriv_compatibility_of_over _), eval_product_coeff_relation p]
end
theorem exists_valuation_adapted_coordinates (d : ModularDivisibilityData ρ ψ a y z t e) : ∃ p ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}, p ≠ 0 ∧ p * p = p ∧ ∃ η > 0, ∀ (g : Fin 2 → _) (A : Fin 2 → transform_compatible m ℝ),
    (∀ i, g i ∈ BoundedCentralizerWitness D ∧ Lift ρ ψ a (g i) (A i) ∧ ∀ u, quadratic_forms_eq_sum_embeddings D y ((g i * bifiltration_and_deriv_compatibility_of_over (t i) * (g i)⁻¹ - bifiltration_and_deriv_compatibility_of_over (t i)) *ᵥ u) ≤ η * quadratic_forms_eq_sum_embeddings D y u) →
    (A 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * bifiltration_and_deriv_compatibility_of_over (e 1) * (A 1)⁻¹ * (A 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * (A 0)⁻¹ * p)).rank + 2 := by
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  let 𝓔 : Fin 2 → Set (transform_compatible m ℝ) := fun i => {E | ∃ c C, c ∈ BoundedCentralizerWitness D ∧ c * bifiltration_and_deriv_compatibility_of_over (t i) = bifiltration_and_deriv_compatibility_of_over (t i) * c ∧ Lift ρ ψ a c C ∧ E = C * bifiltration_and_deriv_compatibility_of_over (e i) * C⁻¹}
  have group_action_of_lie_data : ∀ i, (𝓔 i).Finite := fun i => finite_of_commuting_idempotents (by rintro _ ⟨c, C, -, -, u, rfl⟩; exact conjugate_idempotent q u i) (by
    rintro _ ⟨c, C, h, k, u, rfl⟩ _ ⟨c', C', h', k', u', rfl⟩
    have z := ((show hypersurface_coefficient_family ρ a (bifiltration_and_deriv_compatibility_of_over (e i)) (t i) from ⟨complex_linear_part_basis q i, fun x f => ((NumberFieldLinearAlgebra.fixed_vector_iff_commute (R := ℝ) q i x).1 f).symm⟩).exists_alg_equiv_of_fixed_values u' (exists_analytic_local_left_inverse q h' u') (exists_column_submatrix_factorization h').1
      (continuous_at_period_matrix (exists_column_submatrix_factorization h').2 k')).exists_alg_equiv_of_fixed_values (exists_analytic_local_left_inverse q h u) u (exists_column_submatrix_factorization h).2 k
    generalize C' * bifiltration_and_deriv_compatibility_of_over (e i) * C'⁻¹ = Y at z
    have : bifiltration_and_deriv_compatibility_of_over (e i) * _ = _ * bifiltration_and_deriv_compatibility_of_over (e i) := mem_of_intertwining_equations (W := (Subalgebra.centralizer ℝ {bifiltration_and_deriv_compatibility_of_over (e i)}).toSubmodule)
      (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
        rintro _ rfl
        exact Commute.map (d.exists_common_valuation_denominator i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm rational_matrix_to_real_1) (x := C⁻¹ * Y * C) (by
        rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
        exacts [z.1, show _ * bifiltration_and_deriv_compatibility_of_over _ = bifiltration_and_deriv_compatibility_of_over _ * _ from extend_sum_smul (ρ := ρ) x ▸ z.2 _ ((lifted_matrix_mul_vec _ x).trans (congrArg cartier_operator_of_perfect_field f))]) _ rfl
    simpa only [mul_assoc, (lift_inverse q u).2.1, mul_one, ← mul_assoc C C⁻¹, one_mul] using congrArg (C * · * C⁻¹) this)
  have c := (real_linear_combination ρ).continuous_of_finiteDimensional
  obtain ⟨h_loc_21430, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (group_action_of_lie_data 0)).2 fun E₀ _ => (eventually_all_finite (group_action_of_lie_data 1)).2 fun E₁ _ =>
    ((show Continuous fun x : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ => E₁ * exp (-real_linear_combination ρ x.2) * exp (real_linear_combination ρ x.1) * E₀ * p from (((continuous_const.mul
      (continuous_matrix_exp.comp (c.comp continuous_snd).neg)).mul (continuous_matrix_exp.comp (c.comp continuous_fst))).mul continuous_const).mul continuous_const).tendsto'
        (0, 0) (E₁ * (E₀ * p)) (by simp [mul_assoc])).eventually (eventually_rank_ge _))
  have bounded_relation_complexity_of_section_coordinate : ∀ i, analytic_on_complex_ball.differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over (t i)) := fun i =>
    ⟨⟨isUnit_det_of_right_inverse (hom_200 q i), hom_intertwines_ad (q.inv i).1.2.2⟩, (q.inv i).1.2.2.2⟩
  choose η eta_pos hη using fun i => coefficient_specialization_nonvanishing (local_approximation_bound.matrix_pos_def_of_mem d.cut.exists_limit_polynomial_system.2.2.2) (exists_local_intertwiner (bounded_relation_complexity_of_section_coordinate i) (hom_200 q i) (mab_100 (inter_mem h₀ h₁)))
  refine ⟨p, mp, p0, pp, min (η 0) (η 1), lt_min (eta_pos 0) (eta_pos 1), fun g A h => ?_⟩
  have : ∀ i, ∃ x ∈ h_loc_21430 ∩ O₁, ∃ c C, c ∈ BoundedCentralizerWitness D ∧ c * bifiltration_and_deriv_compatibility_of_over (t i) = bifiltration_and_deriv_compatibility_of_over (t i) * c ∧ Lift ρ ψ a c C ∧ A i = exp (optional_sum_weight ρ x) * C := fun i => by
    obtain ⟨m, l, k⟩ := h i
    have s : g i * bifiltration_and_deriv_compatibility_of_over (t i) * (g i)⁻¹ * (g i * bifiltration_and_deriv_compatibility_of_over (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (exists_column_submatrix_factorization m).2, one_mul, mul_assoc, ← mul_assoc (bifiltration_and_deriv_compatibility_of_over _), hom_200 q, one_mul, (exists_column_submatrix_factorization m).1]
    obtain ⟨u, ⟨mu, o⟩, e⟩ := hη i _ (fun u => (k u).trans (mul_le_mul_of_nonneg_right (by fin_cases i <;> simp) (Int_101.quadratic_form_nonneg_of_mem d.cut.exists_limit_polynomial_system.2.2.2 u)))
      ⟨isUnit_det_of_right_inverse s, SurjectiveParabolicLieEndomorphism.mul (SurjectiveParabolicLieEndomorphism.mul (finite_family_of_mem_centralizer m).1.2 (bounded_relation_complexity_of_section_coordinate i).1.2) (finite_family_of_mem_centralizer (bounded_centralizer_inv m)).1.2⟩ s
    obtain ⟨x, o', rfl⟩ := o (finite_family_of_mem_centralizer mu).1
    exact ⟨x, o', _, _, bounded_centralizer_mul_mem (bounded_centralizer_inv mu) m, by
      rw [← mul_assoc, ← continuous_at_period_matrix (exists_column_submatrix_factorization mu).2 e.symm, mul_assoc, mul_assoc, mul_assoc, (exists_column_submatrix_factorization m).2, mul_one], lift_mul_1 (exists_analytic_local_left_inverse q mu (lift_exp_ad q x)) l, by
      rw [← mul_assoc, (lift_inverse q (lift_exp_ad q x)).2.1, one_mul]⟩
  choose x o c C com_124 k u e₁ using this
  have r₁ := function_algebra_obstruction (E := fun i => bifiltration_and_deriv_compatibility_of_over (e i)) (fun i => (lift_inverse q (u i)).1) (commute_of_mem_adjoin (u 0).2.1 mp)
  have r₂ := function_algebra_obstruction (E := fun i => C i * bifiltration_and_deriv_compatibility_of_over (e i) * (C i)⁻¹) (fun i => (lift_inverse q (lift_exp_ad q (x i))).1) (commute_of_mem_adjoin (lift_exp_ad q (x 0)).2.1 mp)
  have r₃ := gen c C fun i => ⟨com_124 i, k i, .of_mul_eq_one _ (lift_inverse q (u i)).2.1, (u i).2.1, fun j => by
    rw [← weighted_sum_single, (u i).2.2, mulVec_single_one]; rfl⟩
  have r₄ := hO (Set.mk_mem_prod (o 0).1 (o 1).2) _ ⟨_, _, com_124 0, k 0, u 0, rfl⟩ _ ⟨_, _, com_124 1, k 1, u 1, rfl⟩
  simp only [e₁, Matrix.mul_inv_rev, Matrix.exp_neg, ← coordinate_map_eq_sum, mul_assoc] at r₁ r₂ r₃ r₄ ⊢
  omega

theorem quadratic_pairing_invariant (h : g ∈ BoundedCentralizerWitness D) (w) : quadratic_forms_eq_sum_embeddings D (g *ᵥ y) (g *ᵥ w) = quadratic_forms_eq_sum_embeddings D y w := by
  rw [quadratic_forms_eq_sum_embeddings, analytic_on_complex_ball.P.form_matrix_transform (finite_family_of_mem_centralizer h).1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, mul_assoc,
    (exists_column_submatrix_factorization h).2, mul_one, one_mulVec, quadratic_forms_eq_sum_embeddings]
theorem exists_rational_intertwiner_of_weight_vanishing {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {π : Matrix (Fin n) (Fin n') ℝ} {y y'} (h : ad L ℝ y * π = π * ad L' ℝ y') :
    affine_map_intertwines L y * π = π * affine_map_intertwines L' y' := by
  simp only [affine_map_intertwines, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
theorem quadratic_form_nonincreasing (hy : y ∈ D.X) (c : ind_102 D g) (i : g * g = g) (w) : quadratic_forms_eq_sum_embeddings D y (g *ᵥ w) ≤ quadratic_forms_eq_sum_embeddings D y w := by
  have k : ∀ {f}, ind_102 D f → f * f = f → quadratic_forms_eq_sum_embeddings D y (f *ᵥ w) = w ⬝ᵥ D.exists_exponential_summability y *ᵥ f *ᵥ w := fun c i => by
    rw [quadratic_forms_eq_sum_embeddings, local_approximation_bound.bilinear_form_eq_trace, local_approximation_bound.bilinear_form_eq_trace, mulVec_mulVec w, exists_rational_intertwiner_of_weight_vanishing (c y), ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, c.ad, c.ad, ← c w, mul_assoc,
      ← mul_assoc _ _ (ad _ _ _), i]
  have := Int_101.quadratic_form_nonneg_of_mem hy ((1 - g) *ᵥ w)
  rw [k (fun x => by rw [mul_sub, sub_mul, c x, mul_one, one_mul]) (by simp [mul_sub, sub_mul, i]), sub_mulVec, one_mulVec, mulVec_sub,
    dotProduct_sub, ← k c i] at this
  exact sub_nonneg.1 this
variable {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ} (c : lie_coordinate_transform D g) (S : Sc D₀ D (g * exists_positive_trace_ratio ι) g s)
include S
theorem exists_local_analytic_test : s * (g * exists_positive_trace_ratio ι) * s = s := by rw [Matrix.mul_assoc, S.zero_free_polydisc_iff_ring_bifiltration, S.matrix_transform_bound_mono_1]
theorem adjoint_intertwining_1 (x) : ad D₀.L ℝ (s *ᵥ x) * (s * (g * exists_positive_trace_ratio ι)) = ad D₀.L ℝ (s *ᵥ x) := by rw [S.pm.1, ← S.pm.1.ad, mulVec_mulVec, exists_local_analytic_test S]
include c
theorem intertwine_ad_mul_vec (x) : s * ad D.L ℝ x = ad D₀.L ℝ (s *ᵥ x) * s := by
  rw [← adjoint_intertwining_1 S, S.pm.1, Matrix.mul_assoc s, Matrix.mul_assoc s, ← S.ad, mulVec_mulVec, S.zero_free_polydisc_iff_ring_bifiltration, c.1.ad, ← Matrix.mul_assoc, S.matrix_transform_bound_mono_1]
theorem quadratic_form_transform_eq (y u) : quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y) ((g * exists_positive_trace_ratio ι) *ᵥ u) = quadratic_forms_eq_sum_embeddings D₀ y ((s * (g * exists_positive_trace_ratio ι)) *ᵥ u) := by
  have : ad D.L ℝ (aeval_eq_zero_iff_of_prime_relation ι y) * (g * exists_positive_trace_ratio ι) = g * exists_positive_trace_ratio ι * ad D₀.L ℝ y := by
    rw [← S.f670928, ← Matrix.mul_assoc, c.1, ← c.1.ad, show g *ᵥ aeval_eq_zero_iff_of_prime_relation ι y = _ from mulVec_mulVec y g (exists_positive_trace_ratio ι), S.ad, Matrix.mul_assoc,
      Matrix.mul_assoc _ (ad _ _ _), S.pm.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ s, S.zero_free_polydisc_iff_ring_bifiltration]
  rw [quadratic_forms_eq_sum_embeddings, quadratic_forms_eq_sum_embeddings, local_approximation_bound.bilinear_form_eq_trace, local_approximation_bound.bilinear_form_eq_trace, mulVec_mulVec u (affine_map_intertwines _ _), mulVec_mulVec u (affine_map_intertwines _ _), exists_rational_intertwiner_of_weight_vanishing this, exists_rational_intertwiner_of_weight_vanishing (S.pm.1 y), ← mulVec_mulVec u _ (affine_map_intertwines _ _),
    ← mulVec_mulVec u _ (affine_map_intertwines _ _),
    dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, S.ad, S.ad, S.pm.1.ad, S.pm.1.ad, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
theorem specialization_of_eventually_local {y} (h : y ∈ D₀.X) (h' : aeval_eq_zero_iff_of_prime_relation ι y ∈ D.X) {B : transform_compatible D.n ℝ} {η : ℝ} (eta_pos : 0 ≤ η) (k : ∀ v, quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y) (B *ᵥ v) ≤ η * quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y) v)
    (u) : quadratic_forms_eq_sum_embeddings D₀ y ((s * B * (g * exists_positive_trace_ratio ι)) *ᵥ u) ≤ η * quadratic_forms_eq_sum_embeddings D₀ y u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec _ s, ← exists_local_analytic_test S, ← mulVec_mulVec _ _ s, ← quadratic_form_transform_eq c S, mulVec_mulVec _ _ s, S.zero_free_polydisc_iff_ring_bifiltration]
  exact ((quadratic_form_nonincreasing h' c.1 c.2.1 _).trans (k _)).trans (mul_le_mul_of_nonneg_left (quadratic_form_transform_eq c S y u ▸ quadratic_form_nonincreasing h S.pm.1 S.pm.2.1 u) eta_pos)

end finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
