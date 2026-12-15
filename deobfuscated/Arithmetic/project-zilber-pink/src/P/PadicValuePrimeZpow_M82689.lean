import P.ExistsImagePairOfCartier_M33797
import P.ExistsExponentialCountingParameters_M28074
import P.IntermediateFieldOfPolynomialHypothese_M50717

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PeriodUniformization
open Matrix Module finite_scale_index.L finite_scale_index.LT.A.K finite_scale_index.integral_polynomial_hypothesis.B Filter
open Algebra (adjoin)
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open E (Equ_100 complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row (matrix_complexity recursive_degree_bound_1 local_bracket_compatibility intermediate_field_condition_46 Ext)
open finitary_prime_condition (SeparatingLevelCoordinates exists_homogeneous_polynomial_over_algebra)
open integral_polynomial_hypothesis (PrimeAnalyticFamily BoundedAnalyticChart absolute_value_bound_statement chart_index_and_discriminant_condition kernel_generator_valuation_condition number_field_prime_condition frobenius_intertwining_matrix_criterion integer_kernel_valuation_condition valuation_condition_over_number_fields_1 number_field_data_nonempty)
open polynomial_differentiation_condition_1 (com_124)

theorem valuation_parameter_of_differential_span (differential_span_of_derivation_stability : absolute_value_bound_statement) (h_loc_9632 : chart_index_and_discriminant_condition) : ∃ c : ℕ, ∀ (k : Equ_100) [FiniteDimensional ℚ k] (A : Subgroup (BoundedAnalyticChart k)) (τ : BoundedAnalyticChart k) (r p₀ : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → NumberFieldGenerationBounds A → integral_polynomial_hypothesis.mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k) → action_order_condition r A → ∃ (p : ℕ) (v : Pad_200 p), ∃ g ∈ A, IntegralValuations_3.val_166 v ∧ ¬ p ∣ r ∧ p ≠ p₀ ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 1 + 2) ^ c := differential_span_of_derivation_stability.imp fun c h k _ A τ r p₀ n tendsto_inv_pow_at_top_zero ⟨k', _, o⟩ u u' => by
  have := exists_extension_matrix_data k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (BoundedAnalyticChart k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, bounded_analytic_chart_antitone le_sup_left m⟩, o _ (bounded_analytic_chart_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) tendsto_inv_pow_at_top_zero
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (h_loc_9632 k).1] using f⟩
section
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} {R : PrimeAnalyticFamily C k y} {σ : BoundedAnalyticChart k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ)
variable (R) in
def ev (σ : BoundedAnalyticChart k) : ℕ := matrix_complexity ((R.ϱ l σ).map i)
theorem uniform_polynomial_relations (mul_le_small_rpow : number_field_prime_condition) (h : σ ∈ K R (l ^ 2)) {m : ℕ} (o : 0 < m) : ev R i (σ ^ m) = ev R i σ := by
  rw [ev, map_pow, Matrix.map_pow]
  have := matrix_complexity_idempotent_pow (g := (R.ϱ l σ).map i) (mul_one 1) (.one_left _) ((mem_level_three_of_related R l σ).1.1.map i.mapMatrix) ((mul_le_small_rpow _).1 l i _ (radius_of_mem_prime_power_kernel h)) o
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem semiconj_complexify_pow {W : transform_compatible D.n ℚ_[l]} {δ : transform_compatible D.n ℚ} {c e : ℕ} (p : W * complex_linear_map_of_rational δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    SemiconjBy (W.map i) (com_124 δ ^ (e * j)) ((R.ϱ l (σ ^ (c * j))).map i) := by
  rw [← complex_linear_map_eq_complexification i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact (SemiconjBy.pow_right p j).map i.mapMatrix
theorem matrix_power_complexity_eq {W : transform_compatible D.n ℚ_[l]} {δ : transform_compatible D.n ℚ} {c e : ℕ} (u : local_bracket_compatibility D.L W) (p : W * complex_linear_map_of_rational δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    ev R i (σ ^ (c * j)) = matrix_complexity (com_124 δ ^ (e * j)) := by
  have := matrix_complexity_idempotent_conj (W := W.map i) (u.1.1.map i.mapMatrix) (.one_left _) (semiconj_complexify_pow i p j).eq
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem padic_value_prime_zpow (j : ℕ) : ‖(l : ℚ_[l])‖ ^ j = ((l : ℝ) ^ j)⁻¹ := by rw [Padic.norm_p, inv_pow]
theorem exists_related_test_points {u} (h : C.GaloisLevelCompatibility σ.1 y y u) : TwoPointTestFunction u (R.ϱ l σ) := fun j a b => by
  simpa [complex_linear_map_of_rational, pairing_condition_of_abs_det_le] using (R.lim σ u h l).2 (l ^ j) (pow_pos (Fact.out : l.Prime).pos j) a b
variable (eta_100 : polynomial_relation_condition_18) (P : PadicComplexValuation l)
include eta_100
theorem residual_ad_complexity_le {m} (h : ∀ τ ∈ K R (l ^ 2), ev R P.j τ ≤ m) : ∀ b ∈ lie_residual_commutes C k y P, matrix_complexity (ad D.L ℂ b) ≤ m := fun b p => by
  refine (eta_100 l _ P.j).2.2 ((K R (l ^ 2)).toSubmonoid.map (R.ϱ l)) m (by rintro _ ⟨τ, q, rfl⟩; exact h τ q) (matrix_to_derivation_polynomial D.L ℂ b)
    (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ p))
  rintro _ ⟨u, g, x, ⟨τ, t, mk⟩, a, b, rfl⟩
  obtain rfl : g = R.ϱ l ⟨τ, mem_stabilizer_iff_1.2 t⟩ := Matrix.ext fun r s => eq_of_norm_sub_le_zero (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))) fun j => by
      rw [← sub_add_sub_cancel _ (u (l ^ j) r s : ℚ_[l]), padic_value_prime_zpow]
      exact (Padic.nonarchimedean _ _).trans (max_le (a j r s) ((norm_sub_rev _ _).trans_le (exists_related_test_points (σ := ⟨τ, _⟩) mk j r s))))
  refine Submodule.subset_span ⟨_, ⟨_, fun q _ => ?_, rfl⟩, _, b, (finitary_prime_condition.MatrixAction.map_matrix_ad P.j x).symm⟩
  rw [map_one]
  obtain rfl | o := eq_or_ne q l
  · rw [Nat.cast_pow, norm_pow, padic_value_prime_zpow]; exact b.1
  · rw [Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out Fact.out).2 o).pow_right 2), sub_eq_add_neg]
    exact SeparatingLevelCoordinates.add (v := exists_homogeneous_polynomial_over_algebra q) (mem_level_three_of_related R q _).2.1 (finitary_prime_condition.MatrixAction.separating_coordinates_neg finitary_prime_condition.separating_identity)
theorem mutual_mem_adjoin_of_power (log : indexed_polynomial_row.polynomial_relation_condition_18) (h : σ ∈ K R (l ^ 2)) : ∃ m, 0 < m ∧ ∃ a ∈ lie_residual_commutes C k y P, ad D.L ℂ a ∈ adjoin ℂ {(R.ϱ l (σ ^ m)).map P.j} ∧
    (R.ϱ l (σ ^ m)).map P.j ∈ adjoin ℂ {ad D.L ℂ a} := by
  obtain ⟨a, m, o, t⟩ := (log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)).1
  obtain ⟨g1, g2, -⟩ := eta_100 l (Fin D.n) P.j
  obtain ⟨A, q⟩ := g1 _ (padic_value_prime_zpow (l := l) 2 ▸ radius_of_mem_prime_power_kernel h)
  replace q := (g2 _ _ q).2.1 m
  simp only [pow_mul] at t
  rw [tendsto_nhds_unique (g2 _ _ q).2.2 t, ← map_pow] at q
  obtain ⟨u, mk⟩ := R.ex (σ ^ m)
  refine ⟨m, o, _, Submodule.subset_span ⟨u, _, a, ⟨_, mem_stabilizer_iff_1.1 (σ ^ m).2, mk⟩, exists_related_test_points mk, q, rfl⟩, ?_⟩
  rw [← finitary_prime_condition.MatrixAction.map_matrix_ad]
  exact ⟨mul_vec_mem_of_mem_adjoin _ ((g2 _ _ q).1.ge (Algebra.self_mem_adjoin_singleton _ _)), mul_vec_mem_of_mem_adjoin _ ((g2 _ _ q).1.le (Algebra.self_mem_adjoin_singleton _ _))⟩
end
theorem small (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {n p N N' j : ℕ} {θ : transform_compatible n ℚ} {Q : transform_compatible n ℝ} (hp : p.Prime) (q : Q.PosDef) (i : (exists_positive_trace_ratio θ)ᵀ * Q * exists_positive_trace_ratio θ = Q)
    (sep : (minpoly ℚ θ).Separable) (d : polynomial_ideal_point_set_condition (N * p ^ j) θ) (o : 0 < N') (z : IsIntegral ℤ ((N' : ℚ) • θ)) : ∃ (b : ℕ) (s : Set ℂ), 0 < b ∧
      (b : ℝ) ≤ (2 * (N * N')) ^ n ^ 2 ∧ (∀ a ∈ s, IsAlgebraic ℚ a ∧ mem_and_fixed_by_compatible_automorphisms b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : PadicComplexValuation l) (W : transform_compatible n ℚ_[l]), l ≠ p →
        IsUnit W → recursive_degree_bound_1 1 W → recursive_degree_bound_1 1 W⁻¹ → ∃ (T : transform_compatible n ℂ) (e : Fin n → transform_compatible n ℂ), ideal_tuple_condition T ∧ CompleteOrthogonalIdempotents e ∧ (∀ χ, complex_matrix_condition_9 P.O ((b : ℂ) • e χ)) ∧
          (∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)) ∧ (∀ M ∈ adjoin ℂ {T}, M ∈ Submodule.span ℂ (Set.range e)) ∧
          ∀ A ∈ adjoin ℂ {com_124 θ}, ∀ B, SemiconjBy (W.map P.j) A B → B ∈ adjoin ℂ {T} := by
  have is_compatible_lie_extension : 0 < N * N' := mul_pos (Nat.pos_of_mul_pos_right d.1) o
  have c0 : ((N * N' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := spec (A := ((N * N' : ℕ) : ℚ) • θ) (by rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]; exact z.nsmul N)
  have t0 : (((N * N' : ℕ) : ℚ) • θ).map (Rat.castHom ℂ) = ((N * N' : ℕ) : ℂ) • com_124 θ := Matrix.ext fun _ _ => by simp [com_124]
  rw [t0] at s2
  have dg : ideal_tuple_condition (((N * N' : ℕ) : ℂ) • com_124 θ) := (ideal_tuple_of_separable_minpoly ((sep.map (f := Rat.castHom ℂ)).of_dvd (minpoly.dvd ℂ (com_124 θ)
    ((aeval_matrix_map (Rat.castHom ℂ) θ _).symm.trans (by rw [minpoly.aeval]; simp))))).reindex_bounded_family (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _)
  obtain ⟨b, exi_122, evr_100, blm_100⟩ := scaled_ball_mean_le_integral (Q := N * N') (fun _ => LT.A.fixed_of_rational_approximation a2) mul_vec_eq_zero_of_det_ne_zero (by exact_mod_cast is_compatible_lie_extension) (fun a m => ⟨determinant_product_equations_of_pos a m, by
    obtain ⟨v, o, e⟩ := mem_spec_iff.1 ((s2 a).1 m)
    have := symplectic_similitude_product_transport q i (μ := ((N * N' : ℕ) : ℂ)⁻¹ * a) o (by
      rw [mul_smul, ← e, smul_mulVec, inv_smul_smul₀ c0]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    rw [norm_mul, norm_inv, inv_mul_eq_one₀ (norm_ne_zero_iff.2 c0)] at this
    simp [← this]⟩) s1
  refine ⟨b, s, exi_122, evr_100, fun a m => ⟨(determinant_product_equations_of_pos a m).tower_top.isAlgebraic, fun r O σ r1 r2 add_le_mul_add_div mul_pow_add_sq_le => (blm_100 a m).elim fun c h =>
    derivation_of_leibniz_1 determinant_product_equations_of_pos m (mul_vec_eq_zero_of_det_ne_zero σ a m) h.1 h.2 O r1 r2 add_le_mul_add_div (mul_pow_add_sq_le a (exists_monic_of_mem_valuation_subrings O (determinant_product_equations_of_pos a m)) (determinant_product_equations_of_pos a m).tower_top.isAlgebraic)⟩, fun l _ P W lp u w w' => ?_⟩
  have sc : SemiconjBy (W.map P.j) (((N * N' : ℕ) : ℂ) • com_124 θ) ((W * complex_linear_map_of_rational (((N * N' : ℕ) : ℚ) • θ) * W⁻¹).map P.j) := by
    rw [← t0, SemiconjBy, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u), Matrix.map_mul, complex_linear_map_eq_complexification]
    rfl
  have recursive_bound_iff_norm_le : recursive_degree_bound_1 1 (W * complex_linear_map_of_rational (((N * N' : ℕ) : ℚ) • θ) * W⁻¹) := by
    obtain ⟨A, -, e, -⟩ := d.2.2
    have p0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have : ((N * N' : ℕ) : ℚ) • θ = ((N' : ℚ) / p ^ j) • pairing_condition_of_abs_det_le A := by
      rw [e, smul_smul]; congr 1; push_cast; field_simp
    rw [this]
    exact finitary_prime_condition.MatrixAction.separating_level_coordinates_mono_1 ((SeparatingLevelCoordinates.mul (v := exists_homogeneous_polynomial_over_algebra l) w (finitary_prime_condition.MatrixAction.separating_level_coordinates_mono_1 (finitary_prime_condition.MatrixAction.intertwine_matrix_combination (l := l) ((N' : ℚ) / p ^ j) A) (s := 1) (by
      push_cast
      rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 lp), one_pow, div_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _)) one_pos.le one_pos.le).mul w' (by positivity) one_pos.le) (by simp)
  generalize W * complex_linear_map_of_rational (((N * N' : ℕ) : ℚ) • θ) * W⁻¹ = T at sc recursive_bound_iff_norm_le
  replace u : IsUnit (W.map P.j) := u.map P.j.mapMatrix
  have cr : ∀ f : Polynomial ℂ, (∀ a ∈ s, f.eval a = 0) → Polynomial.aeval (T.map P.j) f = 0 := fun f h => u.mul_left_eq_zero.1 (by
    rw [← (semiconj_by_aeval sc f).eq, dg.ext (M := Polynomial.aeval _ f) (N := 0) fun μ v e => ?_, mul_zero]
    obtain rfl | o := eq_or_ne v 0
    · rw [mulVec_zero, mulVec_zero]
    · exact (polynomial_intertwine_of_linear _ f μ v e).trans (by simp [h μ ((s2 μ).2 (mem_spec_iff.2 ⟨v, o, e⟩))]))
  obtain ⟨e, e1, e2, spe_100⟩ := proj _ cr s1
  refine ⟨_, e, ideal_tuple_of_separable_minpoly (minpoly_separable_of_split_annihilator (t := s) Function.injective_id (cr _ fun a m => by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero m (by simp))), e1, spe_100 P.O.toSubring b (fun a m => ⟨exists_monic_of_mem_valuation_subrings _ (determinant_product_equations_of_pos a m),
      (blm_100 a m).imp fun _ h => ⟨exists_monic_of_mem_valuation_subrings _ h.1, h.2⟩⟩) fun r t => (P.int _).2 (recursive_bound_iff_norm_le r t), fun χ => one_smul ℂ (e χ) ▸ spe_100 (Subfield.closure _).toSubring 1
      (fun a m => ⟨Subfield.subset_closure (.inr m), _, Subfield.inv_mem _ (prod_mem fun x k => sub_mem (Subfield.subset_closure (.inr m))
        (Subfield.subset_closure (.inr (Finset.mem_of_mem_erase k)))), (inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun x k =>
          sub_ne_zero.2 (Finset.ne_of_mem_erase k).symm)).symm⟩) (fun r t => Subfield.subset_closure (.inl ⟨_, rfl⟩)) χ, e2, fun A m B h => ?_⟩
  replace m := mem_adjoin_singleton_trans (inv_smul_smul₀ c0 (com_124 θ) ▸ Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ (((N * N' : ℕ) : ℂ) • com_124 θ)) _) m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m ⊢
  obtain ⟨f, rfl⟩ := m
  exact ⟨f, u.mul_right_cancel ((semiconj_by_aeval sc f).eq.symm.trans h.eq)⟩
variable {S : DerivationEmbeddingInvariance} (exists_monic_division_degree_bound : kernel_generator_valuation_condition) (ne : intermediate_field_condition_46) (mul_le_small_rpow : number_field_prime_condition)
include exists_monic_division_degree_bound ne mul_le_small_rpow
theorem rational_function_derivation_identity (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ, ∀ {C : D.LevelIndexedCoordinateFamily} {k y} (R : PrimeAnalyticFamily C k y) (i : ℚ_[l] →+* ℂ) (G : Subgroup (BoundedAnalyticChart k)),
    G ≤ K R (l ^ 2) → G.index ≠ 0 → ∃ g₁ ∈ G, ∃ N ≤ G, ∃ j, (∀ x ∈ N, g₁ * x * g₁⁻¹ ∈ N) ∧ N.index ≤ c * G.index ∧ G ⊓ K R (l ^ j) ≤ N ∧
      ∀ g ∈ N, ∀ τ ∈ K R (l ^ 2), ev R i τ ≤ ev R i (g₁ * g) := by
  obtain ⟨d, q⟩ := exists_polynomial_matrix_complexity_bound (n := D.n) ne 1
  simp only [one_mul, sub_self, add_zero] at q
  refine (exists_monic_division_degree_bound (Fin D.n) l d 1).imp fun c h C k y R i G p reindex_sigma_of_admissible => ?_
  obtain ⟨τ, u, v⟩ := exists_max_on_nonempty_of_bounded (S := K R (l ^ 2)) (ev R i) (fun _ => matrix_complexity_le_dimension _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero reindex_sigma_of_admissible τ
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, iterate_two_pow_le_ack, e0, iterate_ack_le_higher_ack, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => radius_of_mem_prime_power_kernel (p g.2)) inferInstance
    (by simp) fun _ => ⟨bracket_quadratic_form_le, ⟨_, w⟩, definable_formula_exists_arrays⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, iterate_ack_le_higher_ack _ trivial fun u v => (radius_of_mem_prime_power_kernel b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ iterate_two_pow_le_ack)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (uniform_polynomial_relations i mul_le_small_rpow u o).ge).trans (eva_104 ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
variable (differential_span_of_derivation_stability : analytic_matrix_condition_17 → absolute_value_bound_statement) (h_loc_9632 : chart_index_and_discriminant_condition) (adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion) (x : Ext S)
include differential_span_of_derivation_stability h_loc_9632 adjoint_transform_sub_valuation_le x
theorem prime_bound_of_torsion_estimate {D U₀ y k η m} (s : Top.hypersurface_root_condition D U₀) (hy : y ∈ derivation_residue_set U₀) (R : PrimeAnalyticFamily (S.C D) k y) (i : ℚ_[3] →+* ℂ) (hi : (S.C D).GeneratedFunctionAlgebra k y)
    (hh : (S.C D).arithmetic_point_condition k y η) (top : ∀ τ ∈ K R (3 ^ 2), ev R i τ ≤ m) (l : ℕ) [Fact l.Prime] (κ : ℚ_[l] →+* ℂ) :
    ∀ τ ∈ K R (l ^ 2), ev R κ τ ≤ m := fun τ hτ => by
  obtain ⟨r₀, _, r2, exi_138⟩ := x.transcendence_basis_specialization_step.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, transcendence_basis_specialization_step⟩ := x.transcendence_basis_specialization_step.2.1 D (admissible_of_hypersurface_root s) r₀ r2
  obtain ⟨_, g_of_lefschetz_and_symmetric_operators⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, tendsto_inv_pow_at_top_zero, -, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators y k η hi hh
  obtain ⟨_, st⟩ := rational_function_derivation_identity exists_monic_division_degree_bound ne mul_le_small_rpow D l
  obtain ⟨_, pl⟩ := exists_alg_closed_valuation_extension (differential_span_of_derivation_stability x.ar.2.1) h_loc_9632
  have := hi.2.1
  have analytic_at_of_local_condition := (Fact.out : l.Prime).pos
  have o : NumberFieldGenerationBounds (K R (l ^ 2 * (3 ^ 2 * r₀)) ⊓ (BoundedAnalyticChart (IntermediateField.adjoin ℚ {ζ})).subgroupOf (BoundedAnalyticChart k)) := (generation_bounds_of_level_pos R (by positivity)).log_quadratic_bound
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := st R κ _ (inf_le_left.trans (filtration_mono (dvd_mul_right _ _))) (o.exists_common_coordinate_indexing h_loc_9632)
  obtain ⟨k', _, o'⟩ := (o.log_quadratic_bound (generation_bounds_of_level_pos R (pow_pos analytic_at_of_local_condition j))).mono le_one_sub_inv_mul
  obtain ⟨r', r1, u⟩ := exists_positive_chart_radius h_loc_9632 (k ⊔ k')
  replace u := valuation_parameter_of_dvd u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, evr_100, blm_100, def_100, par_102, -⟩ := pl k N g₁ _ a3 (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => bounded_analytic_chart_antitone le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (bounded_analytic_chart_antitone le_sup_right (u q O σ a b c d))
  have projection_eq_of_bracket_eq_zero := lt_prime_of_factorial_dvd w def_100 ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, dot_product_singleton_words⟩ := mul_mem a1 (a2 evr_100)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, transcendence_basis_specialization_step, -⟩ := transcendence_basis_specialization_step p w y γ blm_100 (exi_138 y hi.1 hy) ((mem_level_iff_period_congruence (by omega) mk).1 (filtration_mono ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (par_102 ▸ mem_stabilizer_iff_1.1 dot_product_singleton_words _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (g_of_lefschetz_and_symmetric_operators p w (mt (fun d => (d.mul_right _).mul_left _) def_100) (par_102 ▸ mem_stabilizer_iff_1.1 (g₁ * g).2)) (par_102 ▸ mk)
  have t := adjoint_transform_sub_valuation_le D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk transcendence_basis_specialization_step
  obtain ⟨W, -, tez_100, -, analytic_tensor_entry, -⟩ := t l (by omega)
  obtain ⟨W', -, invariant_period_coefficient, -, exponent_table, -⟩ := t 3 (by omega)
  refine (iterate_two_pow_le_ack g evr_100 τ hτ).trans ?_
  rw [← uniform_polynomial_relations κ mul_le_small_rpow (filtration_mono (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 transcendence_basis_specialization_step.frob.1) one_pos), matrix_power_complexity_eq _ tez_100 analytic_tensor_entry, ← matrix_power_complexity_eq i invariant_period_coefficient exponent_table]
  exact top _ (pow_mem (filtration_mono (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
omit exists_monic_division_degree_bound ne mul_le_small_rpow differential_span_of_derivation_stability h_loc_9632 adjoint_transform_sub_valuation_le x in
theorem sum_height_le (I K a b b' c c' n : ℕ) : ∃ e : ℕ, ∀ X J d s t t' u p N N' B : ℝ, 2 ≤ X → 0 ≤ J → 0 ≤ d → 0 ≤ s + (t + (t' + u)) → 0 ≤ p →
    0 ≤ N → 0 ≤ N' → 0 ≤ B → J ≤ I → d ≤ X ^ 1 → s ≤ X ^ a → t ≤ X ^ b → t' ≤ X ^ b' → u ≤ K → p ≤ (J * d + (s + (t + (t' + u))) + 1 + 2) ^ c →
    N ≤ p ^ c' → N' ≤ p ^ c' → B ≤ (2 * (N * N')) ^ n → p * B ≤ X ^ e :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (pow_bound_of_le (abs_add_abs_le_pow_succ x (abs_add_abs_le_pow_succ x (abs_add_abs_le_pow_succ x (mul_le_pow_add_of_le x (J.trans (nat_cast_le_self_indexed_pow x I)) d) (abs_add_abs_le_pow_succ x s (abs_add_abs_le_pow_succ x t (abs_add_abs_le_pow_succ x t' (u.trans (nat_cast_le_self_indexed_pow x K))))))
      (one_le_two.trans x')) x') c)
    mul_le_pow_add_of_le x p (B.trans (pow_bound_of_le (mul_le_pow_add_of_le x x' (mul_le_pow_add_of_le x (N.trans (pow_bound_of_le p c')) (N'.trans (pow_bound_of_le p c')))) n))⟩
theorem tor (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (log : indexed_polynomial_row.polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (clear_denominators_of_polynomial_relation : integer_kernel_valuation_condition) (mk : number_field_data_nonempty) (eta_100 : polynomial_relation_condition_18) (height_data_reindex : valuation_conditions_comap_iff) (exists_injective_matrix_extension : analytic_matrix_condition_2) (lie_normalizer_reduction_bound : prime_valuation_condition S)
    (gen : product_locus_dimension_bound_1 S) : rational_box_arithmetic_condition S := fun D U₀ s => by
  obtain ⟨r₀, _, r2, exi_138⟩ := x.transcendence_basis_specialization_step.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, transcendence_basis_specialization_step⟩ := x.transcendence_basis_specialization_step.2.1 D (admissible_of_hypersurface_root s) r₀ r2
  obtain ⟨c₀, m768693⟩ := x.ar.2.2.1 D
  obtain ⟨c₁, g_of_lefschetz_and_symmetric_operators⟩ := x.ar.2.2.2.1 D
  obtain ⟨_, id⟩ := clear_denominators_of_polynomial_relation D
  obtain ⟨_, exists_injective_matrix_extension⟩ := exists_injective_matrix_extension D
  obtain ⟨a, st⟩ := rational_function_derivation_identity exists_monic_division_degree_bound ne mul_le_small_rpow D 3
  obtain ⟨b, matrix_map_mul_1⟩ := exists_integral_tuple_nonvanishing x.transcendence_basis_specialization_step.2.2.2.2.2 (admissible_of_hypersurface_root s)
  obtain ⟨cp, pl⟩ := valuation_parameter_of_differential_span (differential_span_of_derivation_stability x.ar.2.1) h_loc_9632
  obtain ⟨i⟩ := (height_data_reindex 3).1
  have finite_type_countable_fibre_relations := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := exists_extension_matrix_data F
  obtain ⟨r', r1, u'⟩ := exists_positive_chart_radius h_loc_9632 F
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  refine (sum_height_le (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀ (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c'
    (D.n ^ 2)).imp fun e h y hy k η hi' hh' p₀ => ?_
  obtain ⟨k₀, _, transfer_of_algebraic_independent_images, hi, hh, scaled_product_le⟩ := m768693 y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have eta_pos := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) transfer_of_algebraic_independent_images
  generalize hX : finrank ℚ k + η + 2 = X at scaled_product_le ⊢
  have deformed_anticommutator : 2 ≤ X := by linarith
  have cubic_parameter_bound : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 eta_pos]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := matrix_map_mul_1 R _ _ hi hh M0 cubic_parameter_bound ((nat_cast_le_self_indexed_pow deformed_anticommutator _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, tendsto_inv_pow_at_top_zero, add_le_mul_add_div, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators y k₀ _ hi hh
  have o : NumberFieldGenerationBounds (K R (3 ^ 2 * r₀) ⊓ (BoundedAnalyticChart F).subgroupOf (BoundedAnalyticChart k₀)) := (generation_bounds_of_level_pos R M0).log_quadratic_bound ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := st R i.j _ (inf_le_left.trans (filtration_mono (dvd_mul_right _ _))) (o.exists_common_coordinate_indexing h_loc_9632)
  have com_109 := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, evr_100, blm_100, def_100, auxiliary_height_bound, par_102, polynomial_matrix_data_1⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.log_quadratic_bound (generation_bounds_of_level_pos R (pow_pos three_pos j))).mono iterate_two_pow_le_ack) (valuation_parameter_of_dvd (h_loc_9632 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      iterate_two_pow_le_ack ⟨⟨filtration_mono (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        filtration_mono (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have projection_eq_of_bracket_eq_zero := lt_prime_of_factorial_dvd w def_100 ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, dot_product_singleton_words⟩ := mul_mem a1 (a2' evr_100)
  replace iterate_ack_le_higher_ack := iterate_ack_le_higher_ack g evr_100
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, transcendence_basis_specialization_step, -, ce, -⟩ := transcendence_basis_specialization_step p w y γ blm_100 (exi_138 y hi.1 hy) ((mem_level_iff_period_congruence (by omega) mk).1 (filtration_mono (dvd_mul_left _ _) m1))
    (by omega) (par_102 ▸ mem_stabilizer_iff_1.1 dot_product_singleton_words _ finite_type_countable_fibre_relations) (g_of_lefschetz_and_symmetric_operators p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) def_100) (par_102 ▸ mem_stabilizer_iff_1.1 σ.2)) (par_102 ▸ mk)
  obtain ⟨θ, e1, e2, spe_100, ⟨n, n1, j', power_growth_estimate_of_le_pow⟩, n', polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := ce x.ar.1
  obtain ⟨pair_eq_code_of_equality, -, g1, g2, ⟨_, -, lift_compatibility_of_intertwining⟩, -⟩ := transcendence_basis_specialization_step.frob
  have finite_of_separating_valuations : exists_positive_trace_ratio δ *ᵥ z = z := mul_vec_mem_of_generators (W := (exists_positive_trace_ratio δ).mulVecLin.eqLocus .id).2 (fun a h => (lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (g2 a h))) transcendence_basis_specialization_step.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (exists_positive_trace_ratio θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (mul_vec_mem_of_mem_adjoin (Rat.castHom ℝ) e1) ((finitary_prime_condition.MatrixAction.map_ad_intertwining (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) finite_of_separating_valuations)).symm
  obtain ⟨sep, -⟩ := id z transcendence_basis_specialization_step.tor.1.1 θ n n' (p ^ j') spe_100.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_loc_23459 D).1 𝔱 δ (Submodule.ext fun b =>
      mem_matrix_centralizer_iff.trans (transcendence_basis_specialization_step.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 lift_compatibility_of_intertwining.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube mixed_sum_le_cube
  obtain ⟨β, 𝒮, h_ne_zero_720, h_le_6287, h_le_977, h_le_4920⟩ := small a2 w.hp.1 (mem_homogeneous_system_1 transcendence_basis_specialization_step.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (exists_positive_trace_ratio θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((finitary_prime_condition.MatrixAction.map_ad_intertwining (Rat.castHom ℝ) spe_100.1).scaled_mul_mem_filtration (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ power_growth_estimate_of_le_pow.2.1.isUnit.map _)))) sep power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube mixed_sum_le_cube
  refine ⟨p, β, 𝒮, w.hp.1, auxiliary_height_bound, h_ne_zero_720, ?_, h_le_977, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at polynomial_matrix_data_1
    refine h X _ _ _ _ _ _ _ _ _ _ deformed_anticommutator (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (add_le_mul_add_div.trans (pow_bound_of_le cubic_parameter_bound c₁))
      (Real.log_le_self (by positivity)) polynomial_matrix_data_1 (by exact_mod_cast n1) (by exact_mod_cast polynomial_bound_by_sixth_power) h_le_6287
    exact_mod_cast le_one_sub_inv_mul.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (congruence_index_ne_zero_and_le R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (h_loc_9632 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := adjoint_transform_sub_valuation_le D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk transcendence_basis_specialization_step
  obtain ⟨W, -, tez_100, -, analytic_tensor_entry, -⟩ := t l lp
  obtain ⟨W', -, invariant_period_coefficient, -, exponent_table, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, v6⟩ := h_le_4920 l P W lp tez_100.1.1 tez_100.2.1 tez_100.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (congruence_index_ne_zero_and_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := mutual_mem_adjoin_of_power eta_100 P log h
  rw [← pow_mul, ← pow_mul] at definable_formula_exists_arrays eva_104
  replace definable_formula_exists_arrays := mem_adjoin_singleton_trans (v6 _ (pow_mem (mul_vec_mem_of_mem_adjoin (Rat.castHom ℂ) e2) _) _ (semiconj_complexify_pow P.j analytic_tensor_entry (m * m'))) definable_formula_exists_arrays
  have homogeneous_relation_matrix := residual_ad_complexity_le eta_100 P (prime_bound_of_torsion_estimate exists_monic_division_degree_bound ne mul_le_small_rpow differential_span_of_derivation_stability h_loc_9632 adjoint_transform_sub_valuation_le x s hy R i.j hi hh iterate_ack_le_higher_ack l P.j)
  rw [← uniform_polynomial_relations i.j mul_le_small_rpow (filtration_mono (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 pair_eq_code_of_equality) (mul_pos o o')), matrix_power_complexity_eq _ invariant_period_coefficient exponent_table, ← matrix_power_complexity_eq P.j tez_100 analytic_tensor_entry] at homogeneous_relation_matrix
  rw [← (lie_normalizer_reduction_bound D y k₀ l P hi).2.2 k transfer_of_algebraic_independent_images inferInstance] at bracket_quadratic_form_le homogeneous_relation_matrix
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := exists_injective_matrix_extension y hi.1
  obtain ⟨hu, exists_subst_hom_preserving_constant, -⟩ := lie_normalizer_reduction_bound D y k l P hi'
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨h_arg_1795, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := spectral_subspace_inclusion hu exists_subst_hom_preserving_constant rfl shifted_commutator_sandwich_eq_zero mul_106 s1 s2 bracket_quadratic_form_le (v1.reindex_bounded_family definable_formula_exists_arrays) fun b q => (homogeneous_relation_matrix b q).trans (spectrum_ncard_le_of_mem_adjoin eva_104)
  exact ⟨ε, ⟨v2, v3, h_arg_1795, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, fun s q => integer_height_one_prime _ (mem_adjoin_singleton_trans definable_formula_exists_arrays (unit_equation_ratio_height_le s q))⟩, le_mul_pow_succ_of_div_le⟩
theorem height_estimate_of_local_bounds (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (log : indexed_polynomial_row.polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (clear_denominators_of_polynomial_relation : integer_kernel_valuation_condition) (mk : number_field_data_nonempty) (w : polynomial_valuation_condition_2) (r : derived_killing_and_compl_center) (fx : differential_locus_condition) (eta_100 : polynomial_relation_condition_18) (pr : polynomial_derivative_condition_5)
    (lc : tagged_matrix_uniform_bound) (pl : valuation_conditions_comap_iff) (exists_injective_matrix_extension : analytic_matrix_condition_2) (re : prime_valuation_condition_2) (sp : number_field_valuation_criterion) (weierstrass_invariants_and_torsion_mem : coefficient_family_field_extension_condition) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (transform_polynomial_pair : galois_level_hom_compatibility) (t1 : polynomial_family_property_1) (en : Top.absolute_value_extension_condition)
    (s0 : fib_100.graded_fraction_analytic_growth_condition) (tendsto_inv_pow_at_top_zero : even_theta_relations_condition S) (rk : indexed_polynomial_row.number_field_valuation_condition_65 S) (eval_sum_smul_basis : E.polynomial_bound_in_finrank_and_height S) (a : prime_valuation_of_polynomial_derivative S) (b : prime_valuation_of_even_theta S) (g : product_locus_dimension_of_prime_valuations S) (f : valuation_condition_of_tower_and_prime S) (c : local_number_field_bounds S)
    (l : arithmetic_core_condition S) (e : theta_system_admissibility_criterion S) : Top.even_theta_relation_condition_3 S :=
  have a := a w pr weierstrass_invariants_and_torsion_mem local_condition_of_not_dvd
  have b := b eta_100 exists_alg_equiv_of_fixed_values transform_polynomial_pair t1 local_condition_of_not_dvd en tendsto_inv_pow_at_top_zero
  have g := g w r fx eta_100 pl exists_injective_matrix_extension re sp weierstrass_invariants_and_torsion_mem s0 x.transcendence_basis_specialization_step.2.2.2.1 rk a b
  have t := tor exists_monic_division_degree_bound ne mul_le_small_rpow differential_span_of_derivation_stability h_loc_9632 adjoint_transform_sub_valuation_le x a2 log h_loc_23459 clear_denominators_of_polynomial_relation mk eta_100 pl exists_injective_matrix_extension b g
  e exists_injective_matrix_extension eval_sum_smul_basis (c pl exists_injective_matrix_extension t) (l pl exists_injective_matrix_extension re sp lc local_condition_of_not_dvd eval_sum_smul_basis a g t (f w pl g t))

end finite_scale_index.BinaryPolynomial_1.PeriodUniformization
