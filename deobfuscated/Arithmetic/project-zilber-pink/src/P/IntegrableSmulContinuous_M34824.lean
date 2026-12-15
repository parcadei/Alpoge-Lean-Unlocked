import P.ReductionBounds_M55320
import P.AevalPreservesCongruence_M86627
import P.ExistsSectionDerivativeMatrix_M71544

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.number_field_polynomial_bound
open finite_scale_index NumberFieldPolynomials_5 Matrix MvPolynomial finite_scale_index.idempotent_component_hom.Q finite_scale_index.polynomial_differential_condition_15.T finite_scale_index.Z.Ari_100
open W (BoundedAlgebraicInteger bounded_complex_family LieFactorIsomorphism)

theorem exists_independent_monomials {Y : Type} (X : Set Y) {r : ℕ} (θ : Y → Fin r → ℂ) (w : ℕ) : ∃ (r' : ℕ) (μ : Fin r' → Fin r →₀ ℕ), (∀ i, (μ i).degree = w) ∧
    LinearIndependent ℂ (fun i (y : X) => eval (θ y) (monomial (μ i) (1 : ℂ))) ∧ ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous w →
      ∃ x : Fin r' → ℂ, ∀ y ∈ X, eval (θ y) P = x ⬝ᵥ fun i => eval (θ y) (monomial (μ i) 1) := by
  haveI : Finite {μ : Fin r →₀ ℕ // μ.degree = w} := ((Finsupp.finite_of_degree_le w).subset fun _ (h : _ = w) => h.le).to_subtype
  obtain ⟨κ, a, ia, sp, li⟩ := exists_linearIndependent' ℂ fun (μ : {μ : Fin r →₀ ℕ // μ.degree = w}) (y : X) =>
    eval (θ y) (monomial μ.1 (1 : ℂ))
  haveI := Finite.of_injective a ia
  obtain ⟨r', ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨r', fun i => (a (e.symm i)).1, fun i => (a _).2, li.comp _ e.symm.injective, fun P h => ?_⟩
  rw [← e.symm.surjective.range_comp] at sp
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (sum_mem fun μ (m : μ ∈ P.support) =>
    Submodule.smul_mem _ (P.coeff μ) (x := fun y : X => eval (θ y) (monomial μ (1 : ℂ)))
      (Submodule.subset_span ⟨⟨μ, by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)⟩, rfl⟩)))
  refine ⟨x, fun y m => ?_⟩
  have := congrFun hx ⟨y, m⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this
  refine Eq.trans ?_ this.symm
  rw [eval_eq]
  exact Finset.sum_congr rfl fun μ _ => by rw [eval_monomial, one_mul, Finsupp.prod]
theorem integrable_smul_continuous {Y κ : Type} {X : Set Y} {k : ℕ} {b : Y → κ → ℂ} {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous k) :
    W.Int X Set.univ k (fun y => eval (b y) Q) b := by
  refine ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
    fun x _ => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  exacts [by simpa using q.neg, by simpa using isHomogeneous_one _ _, by simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]

theorem dou_100 (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (S : DerivationEmbeddingInvariance) : arithmetic_field_condition_2 S := by
  rintro D n R R' definable_vector_combination sz ⟨add_le_mul_add_div, k, transcendence_basis_specialization_step, wt⟩ ⟨c₁, l1, derivation_residue_set⟩ ⟨c, lc, r, z, exists_rational_intertwiner_of_weight_vanishing, matrix_transform_bound_mono_1⟩ lR hp
  have kl := abs_det_le_of_expression_bound definable_vector_combination sz
  have maximal_valuation_difference : R ≤ R' := (polynomial_sum_range_bound le_rfl).trans lR
  have h_le_5000 : ContainsSpecialLinear_1 R' := definable_vector_combination.trans maximal_valuation_difference
  refine ⟨c, polynomial_sum_range_bound (lc.trans maximal_valuation_difference), r, z, exists_rational_intertwiner_of_weight_vanishing, fun w em => ?_⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (mul_ad_eq_zero_of_weights D + 5) ^ c + k + (S.C D).r 3 + 3 := ⟨_, rfl⟩
  have h_le_8315 : Δ ≤ A 11 R := hΔ.trans_le (NumberFieldPolynomials_5.ad definable_vector_combination (NumberFieldPolynomials_5.ad definable_vector_combination (NumberFieldPolynomials_5.ad definable_vector_combination (exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (NumberFieldPolynomials_5.ad definable_vector_combination kl (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))) (polynomial_sum_range_bound lc)) (polynomial_sum_range_bound transcendence_basis_specialization_step)) (polynomial_sum_range_bound add_le_mul_add_div)) (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)))
  obtain ⟨Ξ, s1, s2⟩ := matrix_transform_bound_mono_1 ((Δ + 2) ^ c₁)
  have h_loc_2072 : (mul_ad_eq_zero_of_weights D + (Δ + 2) ^ c₁ + 5) ^ c ≤ A 20 R := up (exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (NumberFieldPolynomials_5.ad definable_vector_combination (NumberFieldPolynomials_5.ad definable_vector_combination (up kl) (exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (NumberFieldPolynomials_5.ad definable_vector_combination h_le_8315 (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))) (polynomial_sum_range_bound l1)))
    (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))) (polynomial_sum_range_bound lc))
  obtain ⟨-, -, -, wei_121, lw⟩ := em.pos
  obtain ⟨r', μ, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := exists_independent_monomials D.X ((S.C D).θ 3) w
  have number_field_polynomial_data_2 : ∀ i, (monomial (μ i) (1 : ℂ)).IsHomogeneous w := fun i => isHomogeneous_monomial _ (m1 i)
  have core_condition_22 : ∀ i, D.OrthogonalTripotentDecomposition 3 (k * w) fun y => eval ((S.C D).θ 3 y) (monomial (μ i) 1) := fun i => (wt.2 _ _).2 ⟨_, number_field_polynomial_data_2 i, fun _ _ => rfl⟩
  have vector_submodule_of_matrix : (R' : ℝ) ≤ (w * R' : ℕ) := Nat.cast_le.2 (Nat.le_mul_of_pos_left _ wei_121)
  obtain ⟨d, ρ, d0, hz, t⟩ := derivation_residue_set D _ 3 w (z D 3) Δ le_rfl (by omega) (tagged_preservation_mono em (by omega)) k w _ _ r' ((S.C D).θ 3) (z D 3)
    (fun y i => eval ((S.C D).θ 3 y) (monomial (μ i) 1)) Ξ (w * R' : ℕ) (Nat.cast_nonneg _) wt.1 wei_121 (by omega) s1 (weight_submonoid.P.coordinate_decomposition wt) em.exists_valuation_comparison_family dot_product_singleton_words
    (fun f => (wt.2 _ _).trans ⟨fun ⟨P, a, b⟩ => (ad_cube_apply_eq_ad_apply P a).imp fun _ e y m => (b y m).trans (e y m), fun ⟨x, e⟩ =>
      ⟨∑ i, C (x i) * monomial (μ i) 1, IsHomogeneous.sum _ _ _ fun i _ => (number_field_polynomial_data_2 i).C_mul _, fun y m => by
        rw [e y m, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]⟩⟩)
    (fun i => ⟨integrable_smul_continuous (number_field_polynomial_data_2 i), em.int 3 k _ three_pos (mul_comm k w ▸ core_condition_22 i)⟩) (compatible_level_coordinates_reindex exists_integral_commutator_expansion em) (fun _ => tagged_coordinates_ne_zero em) fun y m => by
      obtain ⟨n0, s, s0, p⟩ := hp y (is_adjoint_weight_basis.Int_101.germ_bound_of_dvd (s2 y m).1 h_loc_2072)
      refine ⟨coordinate_bound_mono_1 ⟨n0, s, s0, p⟩ vector_submodule_of_matrix, coordinate_bound_mono_1 (s2 y m).2 ((Nat.cast_le.2 (h_loc_2072.trans lR)).trans vector_submodule_of_matrix), fun o => ?_, s ^ w, pow_ne_zero _ s0,
        fun i => ?_⟩
      · obtain ⟨i, n1⟩ := Function.ne_iff.1 n0
        obtain ⟨x, e⟩ := ad_cube_apply_eq_ad_apply (X i ^ w) (isHomogeneous_X_pow i w)
        exact pow_ne_zero w n1 (by simpa using (e y (s1.1 m)).trans ((congrArg _ o).trans (dotProduct_zero x)))
      · rw [← ev_algebra_map_mul (number_field_polynomial_data_2 i), eval_monomial, one_mul, Finsupp.prod]
        refine W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.witt_filtration_finset_prod _ _ _ fun j _ => W.IntegralLinearIndependence.pow (p j) (μ i j)) (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul, ← m1 i, Finsupp.degree_apply]
  have family_projection_1 : ρ ≠ 0 := by
    rintro rfl
    obtain ⟨i, n1⟩ := Function.ne_iff.1 (tagged_coordinates_ne_zero em analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
    have := (theta_bound_apply (t.2 i) analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).2 (.refl ℂ)
    rw [zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin ((S.C D).r 3) → ℂ) = 0 from rfl, norm_zero, zero_pow wei_121.ne', mul_zero] at this
    exact mul_ne_zero d0 (pow_ne_zero _ n1) (norm_le_zero_iff.1 this)
  obtain ⟨τ, e⟩ := IsAlgClosed.exists_pow_nat_eq (ρ⁻¹ ^ w) wt.1
  have t2 := lie_factor_isomorphism_smul t (σ := fun _ => ρ⁻¹) (τ := fun _ => τ) fun _ => e.symm
  simp only [inv_smul_smul₀ family_projection_1] at t2
  have exists_square_decomposition_of_quartic : Δ ≤ R' := (up h_le_8315).trans lR
  have exi_119 : ((Δ : ℝ) + (w * R' : ℕ) + 2) ^ c₁ ≤ (A 9 R' : ℕ) := by
    exact_mod_cast up (k := 9) (exists_uniform_valuation_bound_of_is_algebraic h_le_5000 (NumberFieldPolynomials_5.ad h_le_5000 (NumberFieldPolynomials_5.ad h_le_5000 (polynomial_sum_range_bound exists_square_decomposition_of_quartic) (exists_bounded_conjugate_cocharacter (j := 0) h_le_5000 (show w ≤ R' by omega) le_rfl)) (algebraic_relation_of_cofinite_specializations h_le_5000 (by decide)))
      (polynomial_sum_range_bound (l1.trans maximal_valuation_difference)))
  exact ⟨τ, d, k, polynomial_sum_range_bound (transcendence_basis_specialization_step.trans maximal_valuation_difference), ne_zero_pow wt.1.ne' (e.trans_ne (pow_ne_zero _ (inv_ne_zero family_projection_1))), d0, W.IntegralLinearIndependence.mono hz exi_119, wt.1,
    lie_factor_isomorphism_mono ⟨t2.2, t2.1⟩ exi_119⟩

end PolynomialMethods.number_field_polynomial_bound
