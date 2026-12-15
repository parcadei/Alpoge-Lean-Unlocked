import P.SubmoduleLimitModel_M86064
import P.PadicComplexValuation_M34871
import P.ScaledSpanPowMulMem_M79759
import P.HomogeneousVanishingBound_M15074

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.growth_subalgebra
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.growth_subalgebra AckermannBounds_1 MvPolynomial
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l R : ℕ} {H : WeightedLieBasis n l} (σ : Std H) (s : Sc R H.L)
include σ
theorem finite_standard_matrix_property : (σ.finite_standard_matrix_family (Λ := ⊤)).toFinset.card ≤ n ^ n := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin n => Finset.univ.image H.wt) (fun ω b => ω (H.wt b))
    (fun ω u => by simpa using fun b => (σ.weight_range_and_lattice_congruence (σ.finite_standard_matrix_family.mem_toFinset.1 u)).1 _ ⟨b, rfl⟩) fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b).trans ?_
  simpa using Nat.pow_le_pow_left ((Finset.card_image_le (f := H.wt)).trans_eq (Finset.card_fin n)) n
include s
theorem norm_eigenvalue_le_1 {y : complex_coordinate_condition n ℂ} {t ρ} (h : SubmoduleLimitModel H y t) (r : ∀ i, ‖y i‖ = ρ) (a) : ‖det_eq_vandermonde_sum (H.wt a) t‖ ≤ R ^ 3 * ρ := by
  have γ := (period_coordinate_list.MatrixModules.exists_uniform_factorial_threshold σ).1.toPairedRepresentationBounds
  obtain ⟨g, g1, p, -, p2, projection_eq_of_bracket_eq_zero⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.exists_right_inverse_mem g1
  have h1 := ad_mem_of_support_subset p2
  rw [ad_sub_1, projection_eq_of_bracket_eq_zero] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L ℂ y))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.generated_le_weight_submonoid g1).1 y) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (pow_mem_homogeneous_circuit h1 i a a (by simp [subgroup_coefficient_ring])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  obtain ⟨k, e⟩ := eigenvalue_mem_ball (A := ad H.L ℂ y) (μ := det_eq_vandermonde_sum (H.wt a) t) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by
    rw [charpoly_toLin', Polynomial.IsRoot, Polynomial.eval_eq_sum_range]; exact h2))
  have tendsto_inv_pow_at_top_zero : 0 ≤ ρ := r a ▸ norm_nonneg _
  have nR : (n : ℝ) ≤ R := Nat.cast_le.2 s.1
  have cont_diff_at_smul_fderiv_apply : ∀ (f : Fin n → ℝ) (B : ℝ), 0 ≤ B → (∀ i, f i ≤ B) → ∑ i, f i ≤ R * B := fun f B b c =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => c i).trans (by simpa using mul_le_mul_of_nonneg_right nR b)
  refine (norm_le_of_mem_closedBall e).trans ((Finset.add_sum_erase _ (‖ad H.L ℂ y k ·‖) (Finset.mem_univ k)).le.trans
    ((cont_diff_at_smul_fderiv_apply _ (R * (ρ * R)) (by positivity) fun j => ?_).trans_eq (by ring)))
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (cont_diff_at_smul_fderiv_apply _ _ (by positivity) fun i => ?_)
  rw [Matrix.smul_apply, norm_smul, r, map_apply, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.2 i k j) tendsto_inv_pow_at_top_zero
theorem polynomial_specialization_of_submodule_limit (b : ContainsSpecialLinear_1 R) {Ψ : MvPolynomial (Option (Fin l)) (MvPolynomial (Fin n) ℤ)} (ex : ∀ y : complex_coordinate_condition n ℂ, ∃ t, SubmoduleLimitModel H y t)
    (key : ∀ (y : complex_coordinate_condition n ℂ) t, SubmoduleLimitModel H y t → MvPolynomial.map (eval₂Hom (Int.castRingHom ℂ) y) Ψ = bilinear_indexed_matrix (σ.finite_standard_matrix_family (Λ := ⊤)).toFinset t) :
    ∀ Q ∈ Ψ.coeffs, Q.totalDegree ≤ TupleClosureAxioms R 3 ∧ ∀ m, |Q.coeff m| ≤ TupleClosureAxioms R 3 := fun Q u => by
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
  have h := lower_bound_of_contains_special_linear b
  have c := ((finite_standard_matrix_property σ).trans (scale_bounds_2 b s).2.2.2.2.1).trans (bound_of_large_radius h)
  have w := fun ω (u : ω ∈ (σ.finite_standard_matrix_family (Λ := ⊤)).toFinset) k => (σ.weight_range_and_lattice_congruence (σ.finite_standard_matrix_family.mem_toFinset.1 u)).1 _ (σ.base.1 k)
  generalize (σ.finite_standard_matrix_family (Λ := ⊤)).toFinset = S at *
  have maximal_valuation_difference : (99 : ℝ) ≤ R := by exact_mod_cast h
  have lR : (l : ℝ) ≤ R := Nat.cast_le.2 ((index_le_size σ).trans s.1)
  obtain ⟨p, q⟩ := scaled_span_pow_mul_mem (Q := MvPolynomial.map (Int.castRingHom ℂ) (Ψ.coeff m)) (C := (R ^ 5) ^ S.card) (d := S.card) fun ρ r y e => by
    obtain ⟨t, f⟩ := ex y
    rw [eval_map, ← coe_eval₂Hom, ← coeff_map, key y t f, ← mul_pow]
    by_cases z : m ∈ (bilinear_indexed_matrix S t).support
    swap
    · rw [notMem_support_iff.1 z, norm_zero]; positivity
    refine le_trans (by simp) (coeff_norm_mul_radius_pow_le zero_le_one (fun x a => ?_) z)
    rw [bilinear_indexed_matrix, map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω u => ?_
    rw [map_sub, map_sum, eval_X]
    refine (norm_sub_le _ _).trans ((add_le_add (a _).le ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (R ^ 3 * ρ) fun k _ => ?_))).trans ?_)
    · obtain ⟨i, v⟩ := w ω u k
      simpa [a, ← v] using norm_eigenvalue_le_1 σ s f e i
    have : (1 : ℝ) ≤ R ^ 3 * ρ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) r
    rw [Finset.card_fin, nsmul_eq_mul, show (R : ℝ) ^ 5 * ρ = R * R * (R ^ 3 * ρ) by ring]
    nlinarith [mul_le_mul_of_nonneg_right (show (l : ℝ) + 1 ≤ R * R by nlinarith) (zero_le_one.trans this)]
  rw [totalDegree, support_map_of_injective _ Int.cast_injective] at p
  rw [support_map_of_injective _ Int.cast_injective] at q
  refine ⟨p.trans (c.trans (iterate_le_iterate_of_le (by omega) R)), fun k => (em (k ∈ (Ψ.coeff m).support)).elim (fun z => ?_) fun z => by simp [notMem_support_iff.1 z]⟩
  have := q k z
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at this
  exact le_trans (b := (((R ^ 5) ^ S.card : ℕ) : ℤ)) (by exact_mod_cast this) (Nat.cast_le.2 ((pow_le_span_bounded_monomials (((pow_le_span_bounded_monomials (a := R) (b := 5) le_self_add (by omega)).trans (ackermann_iterate_bound 1)).trans
    le_self_add) (c.trans le_self_add)).trans (map_coeff_fixed 2).le))
theorem exists_finite_rational_representatives (h : 99 ≤ R) : ∃ S : Finset (transform_compatible n ℚ), (∀ δ ∈ S, ∀ i j, is_dependent_over_set (TupleClosureAxioms R 6) (δ i j)) ∧
    ∀ g, Lie.ProductFieldAutomorphism H.L g → ∃ δ ∈ S, ∃ k ∈ G H ⊤ ⊤, g = k * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ := by
  classical
  choose D δ a1 a2 a3 using den σ s s h
  have r : 2 ≤ TupleClosureAxioms R 2 := le_trans (by omega) (le_iterate_bounded_step 2 R)
  have k : ∀ {z}, SeparatingRingProjections R (R ^ 5) z → is_dependent_over_set (TupleClosureAxioms R 2) (z : ℚ) := fun a =>
    exists_int_eq_coordinate (by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 (le_trans a (bound_of_large_radius h (k := 5)))) (one_le_two.trans r)
  refine ⟨Finset.univ.image fun r => of fun i j => (D r : ℚ)⁻¹ * δ r i j, fun _ u i j => ?_, fun g u => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 u
    exact iterate_tuple_closure 4 2 ▸ dependent_mul (K.ValuedSubfields_1.dependent_inv (k (a1 t))) (k (a2 t i j)) r
  obtain ⟨γ, γ', μ⟩ := separated_weights_of_factorial_unit_1 σ s h le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', e⟩ := u.1.exists_right_inv
  obtain ⟨w, d, t, t', q, m⟩ := γ.exists_generic_factorization γ' μ (L.SurjectiveParabolicLieEndomorphism.exi_104 u.2 e) (mul_eq_one_comm.1 e)
  choose r hr using d.1
  obtain ⟨c1, c2⟩ := a3 r ℂ t' (normalized_coordinates_of_weight_reindex σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (generic_fiberwise_relations_symm σ d.2.2 q) γ' fun a => by
    rw [hr, w.symm_apply_apply])
  obtain ⟨x, x1, deformed_anticommutator⟩ := binary_lie_comparison_property.exists_right_inverse_mem γ.toPairedRepresentationBounds m
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ r), x, x1, ?_⟩
  rw [show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (of fun i j => (D r : ℚ)⁻¹ * δ r i j) = t' from Matrix.ext fun i j => by
    simp [integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses, show (δ r i j : ℂ) = D r * t' i j from congrFun₂ c2 i j, c1], ← mul_one (x * t'), ← mul_eq_one_comm.1 e, ← mul_assoc,
    mul_assoc x, mul_eq_one_comm.1 deformed_anticommutator, one_mul]

end PolynomialMethods.growth_subalgebra
