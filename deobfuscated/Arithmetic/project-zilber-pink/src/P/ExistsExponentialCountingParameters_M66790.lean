import P.FieldRangeLeOfRatiosGenerate_M08388

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.field_predicate
open MvPolynomial Matrix W W.IntegralPolynomials_2 polynomial_differential_condition_15.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
variable (Y z) in
def satisfies_hypersurface_equations (a : Option τ × κ → ℂ) : Prop := ∀ i, ∃ g h : MvPolynomial (Option τ) ℂ, ¬CanonicalAnticommutationRelations Y z a g ∧
  ∀ x ∈ hypersurface_coefficient_family Y 1 z, eval (weighted_derivative_sequence a x) g * x i = eval (weighted_derivative_sequence a x) h
def ev (p : σ → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ := (aeval p).toLinearMap
def exists_valuation_witnesses (p : Option τ → ℂ) : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ := (ev p).comp (pderiv none).toLinearMap
theorem eval_eq_quadratic_remainder (p : σ → ℂ) (F : MvPolynomial σ ℂ) : ev p F = eval p F := by
  rfl
theorem valuation_witness_eq_eval_pderiv (p : Option τ → ℂ) (F : MvPolynomial (Option τ) ℂ) : exists_valuation_witnesses p F = eval p (pderiv none F) := by
  rfl
attribute [irreducible] ev exists_valuation_witnesses

theorem exists_primitive_residue_multiple [Fintype τ] [DecidableEq τ] (v : (Option τ × κ → ℂ) → FiniteEvaluationScheme (Option τ) d → ℂ) (wed_100 : ∀ μ, Differentiable ℂ (v · μ))
    (h : ∀ a, CanonicalAnticommutationRelations Y z a (G (v a))) (a) (ha : ¬CanonicalAnticommutationRelations Y z a (pderiv none (G (v a)))) : satisfies_hypersurface_equations Y z a := by
  classical
  intro i
  let b : ℂ → Option τ × κ → ℂ := fun t => weighted_coloring_bound a ((fun i => a (none, i)) + t • Pi.single i 1)
  have exi_122 : b 0 = a := by simp only [b, zero_smul, add_zero, weighted_coloring_self]
  have evr_100 : Differentiable ℂ b := (differentiable_weighted_coloring a).comp (by fun_prop)
  refine ⟨_, -G fun μ => deriv (fun t => v (b t) μ) 0, ha, fun x hx => ?_⟩
  have d1 : ∀ F, HasDerivAt (fun t => eval (weighted_derivative_sequence (b t) x) F) (exists_valuation_witnesses (weighted_derivative_sequence a x) F * x i) 0 := fun F => by
    have e : ∀ t, weighted_derivative_sequence (b t) x none = weighted_derivative_sequence a x none + t * x i := fun t => by
      simp [weighted_derivative_sequence, b, weighted_coloring_bound, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have := ((map_aeval_eq_zero_of_ker_le F (weighted_derivative_sequence a x ∘ some)).hasDerivAt (weighted_derivative_sequence a x none)).comp_of_eq 0
      ((hasDerivAt_mul_const (x := (0 : ℂ)) (x i)).const_add (weighted_derivative_sequence a x none)) (by simp)
    rw [← specialize_pderiv_eq_derivative, eval_specialization_eq_eval_1, ← valuation_witness_eq_eval_pderiv] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => (eval_specialization_eq_eval_1 F (weighted_derivative_sequence (b t) x)).symm.trans ?_)
    rw [e]
    rfl
  have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (d1 (local_congruence_of_intertwining μ)).fun_mul (((wed_100 μ).comp evr_100) 0).hasDerivAt
  have d3 := d2.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (eval_expansion_dot_product (weighted_derivative_sequence (b t) x) (v (b t))).symm.trans (h (b t) x hx)))
  rw [map_neg, ← valuation_witness_eq_eval_pderiv, linear_map_expansion_dot_product, eval_expansion_dot_product, eq_neg_iff_add_eq_zero, dotProduct, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) d3
  simp only [Function.comp_def, exi_122]
  ring

theorem exists_quartic_duplication_matrix {e Δ N : ℕ} [IsDomain (BoundedProductRing Y 1 z)] (hd : PolynomialGrowthFiltration Y 1 z e Δ) {Φ : (Fin (e + 1) → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0)
    (h2 : Function.Injective (fderiv ℂ Φ 0)) (h3 : map Φ (𝓝 0) = 𝓝[hypersurface_coefficient_family Y 1 z] (Φ 0)) (h0 : Φ 0 ≠ 0) (hx : Φ 0 ∈ hypersurface_coefficient_family Y 1 z)
    (hδ : (e + 1) * (Δ * (e + 1) ^ e) = d) (hN : Fintype.card (FiniteEvaluationScheme (Option (Fin (e + 1))) d) = N) :
    ∃ M : Option (Fin (e + 1)) × κ → ℕ, (∀ i, M i ≤ N * d + (d + N * d)) ∧ coordinate_linear_map_2 Y z (M ·) ∧ AlgebraicIndependent ℂ (sum_mul_map_sub_sum Y z (M ·)) ∧
      satisfies_hypersurface_equations Y z (M ·) ∧ ∃ v : FiniteEvaluationScheme _ d → ℂ, CanonicalAnticommutationRelations Y z (M ·) (G v) ∧ exists_valuation_witnesses (weighted_derivative_sequence (M ·) (Φ 0)) (G v) ≠ 0 := by
  classical
  obtain ⟨p, v, p1, ⟨a₀, p0⟩, v1, v2, v3⟩ := exists_nonzero_comparison_polynomial (α := Option (Fin (e + 1)) × κ) (ι := hypersurface_coefficient_family Y 1 z) (κ := FiniteEvaluationScheme _ d)
    (fun a x μ => eval (weighted_derivative_sequence a x.1) (local_congruence_of_intertwining μ)) d fun x μ => by exact residue_comparison_of_homogeneous (homogeneous_of_evaluation_scheme μ) x.1
  rw [hN] at p1 v1
  have r1 : ∀ k a, CanonicalAnticommutationRelations Y z a (G (v k a)) := fun k a x hx => (eval_expansion_dot_product _ _).trans (v2 k a ⟨x, hx⟩)
  have key : ∀ a, p a ≠ 0 → ∀ F : MvPolynomial _ ℂ, F.IsHomogeneous d → CanonicalAnticommutationRelations Y z a F → ∀ φ : _ →ₗ[ℂ] ℂ, φ F ≠ 0 →
      ∃ k, φ (G (v k a)) ≠ 0 := fun a ha F f1 f2 φ map_ring_bifiltration_exp_mul_exp => by
    obtain ⟨w, rfl⟩ := exists_homogeneous_coordinates f1
    simp only [linear_map_expansion_dot_product] at map_ring_bifiltration_exp_mul_exp ⊢
    exact v3 a ha w (fun x => (eval_expansion_dot_product (weighted_derivative_sequence a x.1) w).symm.trans (f2 x x.2)) _ map_ring_bifiltration_exp_mul_exp
  obtain ⟨F, pair_eq_code_of_equality, f1, -, f2⟩ := count_1 hd 1 (L a₀) fun o => by cases o <;> exact linear_form_is_homogeneous_3 a₀ _
  rw [mul_one, hδ, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from extend_one_1] at f1
  let sh : (Option (Fin (e + 1)) → ℂ) → Option (Fin (e + 1)) × κ → ℂ := fun c q =>
    q.1.elim (a₀ q) fun j => c none * a₀ q - c (some j) * a₀ (none, q.2)
  have s1 : Continuous sh := continuous_pi fun ⟨o, i⟩ => by cases o <;> simp only [sh, Option.elim] <;> fun_prop
  obtain ⟨c, c1, c2⟩ := (eval_comparison_and_exists_ne_zero F pair_eq_code_of_equality).1.both (y := Pi.single none 1) (eval_comparison_and_exists_ne_zero F pair_eq_code_of_equality).2.choose_spec (p1.continuous_at_gram_of_coordinates.comp s1) (by
    rwa [Function.comp, show sh _ = a₀ from funext fun ⟨o, i⟩ => by cases o <;> simp [sh]])
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero⟩ := key _ c2 (aeval (fun o => C (c o) * X none + o.elim 0 fun j => X (some j)) F)
    (IntegralCoordinates_3.weighted_homogeneous_aeval (w := 1) (w' := 1) (fun o => ((isHomogeneous_X _ _).C_mul _).add (by
      cases o; exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _])) f1) (fun x hx => by
      rw [ev_aeval]
      refine Eq.trans (congrArg (eval · F) (funext fun o => ?_)) (exists_annihilating_coefficient_matrix.1 (eval_germ_of_proportional_coordinates.2 f2) _ (local_parameter_nsmul_1 x hx (c none)))
      cases o <;> simp [weighted_derivative_sequence, sh, sub_mul, Finset.mul_sum, mul_assoc, mul_left_comm]) (ev (Pi.single none 1)) (by
      rw [eval_eq_quadratic_remainder, ev_aeval]
      exact (congrArg (eval · F) (funext fun o => by cases o <;> simp)).trans_ne c1)
  have l1 : InseparableResidueComparison (N * d) fun a => ev (Pi.single none 1) (G (v k₁ a)) := by
    simp only [linear_map_expansion_dot_product]
    exact InseparableResidueComparison.pol_100 _ fun μ => ((InseparableResidueComparison.const (n := 0) _).mul (v1 k₁ μ)).mono (by simp)
  have nn := exists_relation_of_continuous_functional _ l1.continuous_at_gram_of_coordinates fun a ha => ⟨_, homogeneous_of_coefficients _, eval_eq_quadratic_remainder _ _ ▸ ha, r1 k₁ a⟩
  obtain ⟨a₁, a1, a2⟩ := exists_column_choice_for_det_product h1 h2 h3 (p1.mul l1) (mul_ne_zero c2 shifted_commutator_sandwich_eq_zero)
  have n1 := nn _ (right_ne_zero_of_mul a1)
  generalize Φ 0 = x₀ at *
  obtain ⟨bracket_quadratic_form_le, b₀, definable_formula_exists_arrays⟩ := eval_comparison_and_exists_ne_zero (∏ x ∈ (n1.exi_113 (weighted_derivative_sequence a₁ x₀ ∘ some)).toFinset.erase x₀, ∑ i, C (x i - x₀ i) * X i)
    (Finset.prod_ne_zero_iff.2 fun x hx e0 => Finset.ne_of_mem_erase hx (funext fun i => by
      simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single i 1)) e0))
  obtain ⟨b, evr_100, blm_100⟩ := bracket_quadratic_form_le.both (y := fun i => a₁ (none, i)) definable_formula_exists_arrays (p1.continuous_at_gram_of_coordinates.comp (differentiable_weighted_coloring a₁).continuous) (by
    rw [Function.comp, weighted_coloring_self]; exact left_ne_zero_of_mul a1)
  have power_growth_estimate_of_le_pow : coordinate_linear_map_2 Y z (weighted_coloring_bound a₁ b) := n1
  obtain ⟨n, m1, H, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := exists_integral_polynomial_simple_root hd power_growth_estimate_of_le_pow (x₀ := x₀) a2 fun x hx e0 => by_contra fun hn => by
    rw [map_prod] at evr_100
    refine Finset.prod_ne_zero_iff.1 evr_100 x (Finset.mem_erase.2 ⟨hn, (Set.Finite.mem_toFinset _).2
      ⟨hx, funext fun j => congrFun e0 (some j)⟩⟩) ?_
    simpa [weighted_derivative_sequence, weighted_coloring_bound, mul_sub, mul_comm, sub_eq_zero] using congrFun e0 none
  obtain ⟨o, ho⟩ := Function.ne_iff.1 fun e0 => h0 (power_growth_estimate_of_le_pow.exists_bounded_local_ideal_expansion _ hx e0)
  have d0 : n ≤ d := m1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨k₂, mul_106⟩ := key _ blm_100 (H * X o ^ (d - n)) (by
      simpa only [one_mul, Nat.add_sub_cancel' d0] using dot_product_singleton_words.mul ((isHomogeneous_X ℂ o).pow (d - n)))
    (fun x hx => by rw [map_mul, ad_cube_apply_eq_ad_apply x hx, zero_mul]) (exists_valuation_witnesses (weighted_derivative_sequence (weighted_coloring_bound a₁ b) x₀)) (by
      rw [valuation_witness_eq_eval_pderiv, pderiv_mul, map_add, map_mul, map_mul, ad_cube_apply_eq_ad_apply _ hx, zero_mul, add_zero, map_pow, eval_X]
      exact mul_ne_zero number_field_polynomial_data_2 (pow_ne_zero _ ho))
  have exists_square_decomposition_of_quartic : InseparableResidueComparison (d + N * d) fun a => exists_valuation_witnesses (weighted_derivative_sequence a x₀) (G (v k₂ a)) := by
    simp only [linear_map_expansion_dot_product]
    simp only [valuation_witness_eq_eval_pderiv]
    exact InseparableResidueComparison.pol_100 _ fun μ => ((residue_comparison_of_homogeneous (homogeneous_of_evaluation_scheme μ).pderiv x₀).mono (Nat.sub_le _ _)).mul (v1 k₂ μ)
  obtain ⟨a, a3, le_one_sub_inv_mul⟩ := l1.both shifted_commutator_sandwich_eq_zero exists_square_decomposition_of_quartic.continuous_at_gram_of_coordinates mul_106
  obtain ⟨M, core_condition_22, linear_independence_eq⟩ := (l1.mul exists_square_decomposition_of_quartic).linear_differential_operator_identity (mul_ne_zero a3 le_one_sub_inv_mul)
  have polynomial_bound_by_sixth_power := nn _ (left_ne_zero_of_mul linear_independence_eq)
  exact ⟨M, core_condition_22, polynomial_bound_by_sixth_power, (algebraic_independent_of_generation _ _ a2.algebraic_independent_of_adjoin_eq_top polynomial_bound_by_sixth_power 0).1, exists_primitive_residue_multiple (v k₂) (fun μ x => ((v1 k₂ μ).ana_103 x trivial).differentiableAt) (r1 k₂) _
    fun h => right_ne_zero_of_mul linear_independence_eq ((valuation_witness_eq_eval_pderiv _ _).trans (h _ hx)), _, r1 k₂ _, right_ne_zero_of_mul linear_independence_eq⟩

theorem sum_mul_pow_eq_pow_mul_sum {R : Type} [CommRing R] (c : ℕ → R) (f q : R) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), c m * (f * q) ^ m * q ^ (n - m) = q ^ n * ∑ m ∈ Finset.range (n + 1), c m * f ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  rw [Nat.add_sub_cancel_left]
  ring
theorem homogeneous_relation_on_product_ring [IsDomain (BoundedProductRing Y 1 z)] [Fintype τ] {a : Option τ × κ → ℂ} (nn : coordinate_linear_map_2 Y z a) (ind : AlgebraicIndependent ℂ (sum_mul_map_sub_sum Y z a))
    (pr : satisfies_hypersurface_equations Y z a) {F : MvPolynomial (Option τ) ℂ} (f1 : F.IsHomogeneous d) (f2 : CanonicalAnticommutationRelations Y z a F) (k : ℕ) (f : A → ℂ) (i : ℕ)
    (P Q : MvPolynomial κ ℂ) (hi : Int Y Set.univ k f z) (hP : P.IsHomogeneous (i + k)) (hQ : Q.IsHomogeneous i)
    (q0 : ∃ y ∈ Y, eval (z y) Q ≠ 0) (h : ∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) : ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) (aeval (L a) (pderiv none F)) = eval (z y) R := by
  let _ := (aeval (sum_mul_map_sub_sum Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (BoundedProductRing Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) (BoundedProductRing Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 ind
  have : Algebra.IsIntegral (MvPolynomial τ ℂ) (BoundedProductRing Y 1 z) := ⟨nn.int⟩
  have tr : ∀ H, (optionEquivLeft ℂ τ H).aeval (bilinear_indexed_matrix Y 1 z (L a none)) = bilinear_indexed_matrix Y 1 z (aeval (L a) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have bracket_quadratic_form_le : bilinear_indexed_matrix Y 1 z Q ≠ 0 := fun e0 => by
    obtain ⟨y, hy, e⟩ := q0
    exact e ((weighted_matrix_eq_zero_iff hQ).1 e0 y hy)
  obtain ⟨r, hr⟩ := cond_1 (P := MvPolynomial τ ℂ) (bilinear_indexed_matrix Y 1 z (L a none)) (fun i => bilinear_indexed_matrix Y 1 z (X i)) (fun T hT => gen (T.restrictScalars ℂ) hT) (fun i => by
    obtain ⟨g, h, symmetric_shear_conjugation, e⟩ := pr i
    refine ⟨optionEquivLeft ℂ τ g, optionEquivLeft ℂ τ h, by rw [tr]; exact mt exists_annihilating_coefficient_matrix.1 symmetric_shear_conjugation, ?_⟩
    rw [tr, tr, ← map_mul, ← sub_eq_zero, ← map_sub, restriction_eq_zero_iff_vanishes]
    intro x hx
    rw [map_sub, map_mul, eval_aeval_eq_eval_weighted_derivative_sequence, eval_aeval_eq_eval_weighted_derivative_sequence, eval_X, e x hx, sub_self]) _ ((tr F).trans (exists_annihilating_coefficient_matrix.2 f2)) (bilinear_indexed_matrix Y 1 z P) _ bracket_quadratic_form_le (by
    obtain ⟨H, h1, h2, h3⟩ := hi
    refine ⟨H.map (bilinear_indexed_matrix Y 1 z).toRingHom, h1.map _, ?_⟩
    have h4 : bilinear_indexed_matrix Y 1 z (∑ m ∈ Finset.range (H.natDegree + 1), H.coeff m * P ^ m * Q ^ (H.natDegree - m)) = 0 := by
      refine (weighted_matrix_eq_zero_iff (j := H.natDegree * (i + k)) (IsHomogeneous.sum _ _ _ fun m hm => ?_)).2 fun y hy => ?_
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        convert ((h2 m).1.mul (hP.pow m)).mul (hQ.pow (H.natDegree - m)) using 1
        rw [hj, Nat.add_sub_cancel_left]
        ring
      · simp only [map_sum, map_mul, map_pow, ← h y hy]
        rw [sum_mul_pow_eq_pow_mul_sum, ← Polynomial.eval₂_eq_sum_range, h3 y hy, mul_zero]
    have h5 := congrArg (algebraMap _ (FractionRing (BoundedProductRing Y 1 z))) h4
    have definable_formula_exists_arrays := (map_ne_zero_iff _ (IsFractionRing.injective _ (FractionRing (BoundedProductRing Y 1 z)))).2 bracket_quadratic_form_le
    simp only [map_sum, map_mul, map_pow, map_zero] at h5
    rw [← div_mul_cancel₀ (algebraMap _ _ (bilinear_indexed_matrix Y 1 z P)) definable_formula_exists_arrays, sum_mul_pow_eq_pow_mul_sum] at h5
    rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    exact (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ definable_formula_exists_arrays))
  obtain ⟨r, rfl⟩ := bilinear_matrix_surjective r
  rw [← option_equiv_left_pderiv_none, tr, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, eval_germ_of_proportional_coordinates, map_sub, sub_eq_zero] at hr
  refine ⟨_, homogeneousComponent_isHomogeneous _ r, fun y hy e => mul_right_cancel₀ e ?_⟩
  have h1 := congrArg (fun p => (p ⟨y, hy⟩).coeff (d - 1 + k + i)) hr
  rw [homogeneous_aeval_mul_variable Y 1 z ((homogeneous_linear_substitution a f1.pderiv).mul hP), map_mul (con_100 Y 1 z), Pi.mul_apply, homogeneous_aeval_mul_variable Y 1 z hQ, ← mul_assoc,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow, cone_coeff_eq_eval_weighted_component, Polynomial.coeff_X_pow,
    ite_eq_left (by omega), one_mul, map_mul, ← h y hy] at h1
  exact Eq.trans (by ring) h1

theorem coeff_substituted_partial_derivative [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (μ : FiniteEvaluationScheme (Option τ) d) (ν : κ →₀ ℕ) :
    ∃ c ≤ d * (Fintype.card κ * D + 1) ^ d, (aeval (L (M ·)) (pderiv none (local_congruence_of_intertwining μ))).coeff ν = (c : ℕ) := by
  let E : MvPolynomial κ ℕ := C (μ.1 none) * ∏ o, (∑ i, C (M (o, i)) * X i) ^ (μ.1 - Finsupp.single none 1 : _ →₀ ℕ) o
  refine ⟨E.coeff ν, le_trans (b := eval 1 E) ?_ ?_, ?_⟩
  · by_cases h : ν ∈ E.support
    · rw [eval_eq]
      simpa using Finset.single_le_sum (f := E.coeff) (fun _ _ => Nat.zero_le _) h
    · rw [notMem_support_iff.1 h]; exact Nat.zero_le _
  · simp only [E, map_mul, map_prod, map_pow, map_sum, eval_C, eval_X, Pi.one_apply, mul_one]
    refine Nat.mul_le_mul ((Finset.single_le_sum (f := μ.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans (monomial_sum_eq_prod μ).le) ?_
    conv_rhs => rw [← monomial_sum_eq_prod μ, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun o _ => (Nat.pow_le_pow_left (Nat.le_succ_of_le ?_) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _))
    simpa using Finset.sum_le_card_nsmul Finset.univ _ D fun i _ => hM (o, i)
  · refine Eq.trans (congrArg (fun p : MvPolynomial κ ℂ => p.coeff ν) ?_) (coeff_map (Nat.castRingHom ℂ) E ν)
    rw [local_congruence_of_intertwining, pderiv_monomial, aeval_monomial, Finsupp.prod_pow]
    simp [E, L]

theorem bounded_integral_weighted_coeff [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : FiniteEvaluationScheme (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, BoundedAlgebraicInteger B (w μ)) (ν : κ →₀ ℕ) : BoundedAlgebraicInteger (Fintype.card (FiniteEvaluationScheme (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : FiniteEvaluationScheme _ d => coeff_substituted_partial_derivative M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := IntegralLinearIndependence.polynomial_expression_bound_map_of_monomials (B' := Fintype.card (FiniteEvaluationScheme (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, linear_map_expansion_dot_product]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem exists_independent_subfamily_span_eq {S : Set (κ → ℂ)} {x w : κ → ℂ} (h : x ∈ Submodule.span ℂ S) (h0 : w ⬝ᵥ x ≠ 0) : ∃ v ∈ S, w ⬝ᵥ v ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h0 (Submodule.span_induction (p := fun v _ => w ⬝ᵥ v = 0) hn ?_ ?_ ?_ h) <;> simp +contextual
theorem analytic_bound_of_arithmetic_data [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : WeightedIrreducibilityBounds Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (FiniteEvaluationScheme (Option τ) d) = N) (v : FiniteEvaluationScheme _ d → ℂ) (wed_100 : CanonicalAnticommutationRelations Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : FiniteEvaluationScheme _ d → ℂ, CanonicalAnticommutationRelations Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      BoundedAlgebraicInteger (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.homogeneous_system_of_integral_extension
  choose! l analytic_at_of_local_condition l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ hypersurface_coefficient_family Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := IntegralLinearIndependence.integral_linear_independence S _ (fun y (μ : FiniteEvaluationScheme _ d) => eval (weighted_derivative_sequence (M ·) (l y • z y)) (local_congruence_of_intertwining μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [local_congruence_of_intertwining, eval_monomial, one_mul, Finsupp.prod_pow]
      refine IntegralLinearIndependence.mono (IntegralLinearIndependence.witt_filtration_finset_prod _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => IntegralLinearIndependence.pow ?_ _) ?_
      · simpa [weighted_derivative_sequence] using IntegralLinearIndependence.polynomial_expression_bound_map_of_monomials Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, monomial_sum_eq_prod])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (eval_expansion_dot_product _ v).symm.trans (wed_100 _ (zc y y.2))
  rw [linear_map_expansion_dot_product] at h0
  obtain ⟨w, ⟨tez_100, twm_100⟩, wei_121⟩ := exists_independent_subfamily_span_eq sp h0
  rw [← linear_map_expansion_dot_product] at wei_121
  refine ⟨w, exists_annihilating_coefficient_matrix.1 ((weighted_matrix_eq_zero_iff (homogeneous_linear_substitution _ (homogeneous_of_coefficients w))).2 (s2 d hQ _ (homogeneous_linear_substitution _ (homogeneous_of_coefficients w)) fun y hy => ?_)), wei_121, fun ν => ?_⟩
  · have := (eval_expansion_dot_product _ w).trans (tez_100 ⟨y, hy⟩)
    rw [weighted_derivative_sequence_smul_1, ev_algebra_map_mul (homogeneous_of_coefficients w)] at this
    rw [eval_aeval_eq_eval_weighted_derivative_sequence]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (analytic_at_of_local_condition y hy))
  · have := bounded_integral_weighted_coeff M D hM w twm_100 ν
    rwa [hN] at this

theorem exists_exponential_counting_parameters (N d k B W : ℝ) (n0 : 0 ≤ N) (d0 : 0 ≤ d) (com_109 : 0 ≤ k) (exi_122 : 0 ≤ B) (a1 : N ≤ W) (a2 : d ≤ W) (a3 : k ≤ W) (le_one_sub_inv_mul : B ≤ W)
    (iterate_two_pow_le_ack : 2 ≤ W) : N + (d + d * (k * (N * d + (d + N * d)))) + N * (d * (k * (N * d + (d + N * d)) + B) + N) ≤ W ^ 9 := by
  have up : ∀ i ≤ 5, W ^ i ≤ W ^ 5 := fun i hi => pow_le_pow_right₀ (by linarith) hi
  have wei_121 : 0 ≤ W := by linarith
  calc _ ≤ W + (W + W * (W * (W * W + (W + W * W)))) + W * (W * (W * (W * W + (W + W * W)) + W) + W) := by gcongr
    _ = 2 * W ^ 1 + W ^ 2 + 2 * W ^ 3 + 3 * W ^ 4 + 2 * W ^ 5 := by ring
    _ ≤ 2 ^ 4 * W ^ 5 := by linarith [pow_nonneg wei_121 5, up 1 (by omega), up 2 (by omega), up 3 (by omega), up 4 (by omega)]
    _ ≤ W ^ 4 * W ^ 5 := by gcongr
    _ = _ := by ring

theorem exists_places_discriminant_bound : kronecker_local_valuation_condition := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (FiniteEvaluationScheme (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_evaluation_scheme_le _ d).trans (d2 _ (by simp))
  have analytic_complexity_bound := d2 1 (by omega)
  have valuation_bound_of_zero_free_polydisc := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have derivation_six_eq_zero : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have padic_field_derivation : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have tez_100 : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have twm_100 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have triple_sub_one_mul_eq_zero : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at analytic_complexity_bound
  have hW := exists_exponential_counting_parameters N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) twm_100)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) twm_100) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, BoundedAlgebraicInteger (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := hs y y.2
    have : IsDomain (BoundedProductRing Y 1 z) := bounded_product_ring_is_domain h.minimal_relation_of_independent_eval ⟨y, y.2⟩
    rw [← homogeneous_vanishing_locus_description, ← p2] at closed_pair_orbit_bound
    obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, v, core_condition_22, linear_independence_eq⟩ := exists_quartic_duplication_matrix h.deg p1 transpose_mul_form_eq_form_mul closed_pair_orbit_bound (p2 ▸ projection_eq_of_bracket_eq_zero) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, matrix_submodule_bound_combined⟩ := analytic_bound_of_arithmetic_data h hB (by omega) M _ m1 hN v core_condition_22 _ linear_independence_eq
    exact ⟨_, by rw [eval_aeval_eq_eval_weighted_derivative_sequence, ← p2, ← valuation_witness_eq_eval_pderiv]; exact t2, homogeneous_linear_substitution _ (homogeneous_of_coefficients w).pderiv, fun μ => IntegralLinearIndependence.mono (matrix_submodule_bound_combined μ) (by push_cast; exact hW),
      homogeneous_relation_on_product_ring dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 (homogeneous_of_coefficients w) t1⟩
  obtain ⟨m, m1, I, ⟨J, derivation_coordinate_eq_sum⟩, deriv_eq_sub_base_value⟩ := exists_nonzero_balancing_minor (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J blo_104 =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) blo_104
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) valuation_bound_of_zero_free_polydisc))) triple_sub_one_mul_eq_zero, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := deriv_eq_sub_base_value J derivation_coordinate_eq_sum ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end finite_scale_index.polynomial_differentiation_condition_1.field_predicate
