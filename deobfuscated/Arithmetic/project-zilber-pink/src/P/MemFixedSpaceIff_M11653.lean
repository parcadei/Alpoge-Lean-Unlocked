import Mathlib
import P.MapAevalEqZeroOfKerLe_M21020
import P.ConjugateProjectorIntertwining_M42012
import P.IsTranscendenceBasisSumElim_M75183
import P.AevalAdCharpolyCoeff_M12027

set_option autoImplicit false

namespace finite_scale_index.indexed_polynomial_row
open Matrix
variable (S : DerivationEmbeddingInvariance)

theorem bounded_conjugates_of_algebraic {α : ℂ} (h : IsAlgebraic ℚ α) : ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, ‖σ α‖ ≤ C := by
  have hp : minpoly ℚ α ≠ 0 := minpoly.ne_zero h.isIntegral
  obtain ⟨C, hC⟩ := ((Polynomial.rootSet_finite (minpoly ℚ α) ℂ).image (fun z : ℂ => ‖z‖)).bddAbove
  refine ⟨C, fun σ => hC ⟨σ α, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  have e := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom α (minpoly ℚ α)
  rw [minpoly.aeval, map_zero] at e
  exact e

theorem exists_integer_mul_integral_of_algebraic {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  have h' : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  have key : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • z) := by
    first
    | exact h'.exists_integral_multiple
    | exact IsAlgebraic.exists_integral_multiple h'
    | (obtain ⟨d, hd, hi⟩ := h'.exists_integral_multiple; exact ⟨d, hd, hi⟩)
    | (obtain ⟨x, d, hd, hx⟩ := h_arg_12779 h'; exact ⟨d, hd, by rw [zsmul_eq_mul, mul_comm]; exact hx ▸ x.2⟩)
  obtain ⟨d, hd, hi⟩ := key
  exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩

theorem exists_arithmetic_point_generating_algebra (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : finite_scale_index.F.polynomial_elimination_condition_11) (D : IsHypersurfacePresentation) :
    ∃ (y : complex_coordinate_condition D.n ℝ) (k : IntermediateField ℚ ℂ) (η : ℝ), (S.C D).GeneratedFunctionAlgebra k y ∧ (S.C D).arithmetic_point_condition k y η := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have adm : D.SmallRangeSequence ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, finite_scale_index.L.mem_derivation_residue_set_top⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ D.y₀ adm⟩
  have cm : D.complex_matrix_function_condition y := hy.2
  have alg : ∀ i j, IsAlgebraic ℚ ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := fun i j =>
    mem_algebraicClosure_iff.1 (finite_scale_index.fib_100.int_102.theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria (S.C D) (by norm_num) (dvd_refl 3) cm i j)
  have is_algebraic_of_constant_image : IsAlgebraic ℚ ((S.C D).ζ 3) := ((S.C D).base 3 (by norm_num) (dvd_refl 3)).2
  set T : Set ℂ := insert ((S.C D).ζ 3)
    (Set.range fun p : Fin ((S.C D).r 3) × Fin ((S.C D).r 3) => (S.C D).θ 3 y p.1 / (S.C D).θ 3 y p.2) with h_loc_10579
  have hT : ∀ x ∈ T, IsIntegral ℚ x := by
    rintro x (rfl | ⟨p, rfl⟩)
    · exact is_algebraic_of_constant_image.isIntegral
    · exact (alg p.1 p.2).isIntegral
  haveI : Finite T := ((Set.finite_range _).insert _).to_subtype
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin hT
  have mem : ∀ i j, (S.C D).θ 3 y i / (S.C D).θ 3 y j ∈ IntermediateField.adjoin ℚ T := fun i j =>
    IntermediateField.subset_adjoin ℚ T (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have combine_arithmetic_bounds : (S.C D).GeneratedFunctionAlgebra (IntermediateField.adjoin ℚ T) y :=
    ⟨cm.1, fd, IntermediateField.subset_adjoin ℚ T (Set.mem_insert _ _), mem⟩
  refine ⟨y, IntermediateField.adjoin ℚ T, ?_⟩
  by_cases h0 : ∀ i, (S.C D).θ 3 y i = 0
  · refine ⟨0, combine_arithmetic_bounds, le_refl _, 1, one_ne_zero, fun i => ?_⟩
    simp only [h0 i, mul_zero, map_zero, norm_zero, Real.exp_zero]
    exact ⟨zero_mem _, isIntegral_zero, fun _ => zero_le_one⟩
  push_neg at h0
  obtain ⟨j, hj⟩ := h0
  choose d hd hi using fun i => exists_integer_mul_integral_of_algebraic (alg i j)
  set d0 : ℤ := ∏ i, d i with has_matrix_derivative_at_ratio
  have h_ne_zero_694 : d0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have integrable_on_of_compact_support : ∀ i, IsIntegral ℤ ((d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j)) := by
    intro i
    have e : (d0 : ℂ) = ((∏ i' ∈ Finset.univ.erase i, d i' : ℤ) : ℂ) * (d i : ℂ) := by
      rw [← Int.cast_mul, has_matrix_derivative_at_ratio, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [e, mul_assoc]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ∏ i' ∈ Finset.univ.erase i, d i')).mul (hi i)
  choose C hC using fun i => bounded_conjugates_of_algebraic ((integrable_on_of_compact_support i).tower_top (A := ℚ)).isAlgebraic
  refine ⟨Real.log (1 + ∑ i, |C i|), combine_arithmetic_bounds, Real.log_nonneg (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)]),
    (d0 : ℂ) / (S.C D).θ 3 y j, div_ne_zero (Int.cast_ne_zero.2 h_ne_zero_694) hj, fun i => ?_⟩
  have e : (d0 : ℂ) / (S.C D).θ 3 y j * (S.C D).θ 3 y i = (d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := by ring
  rw [e]
  refine ⟨(IntermediateField.adjoin ℚ T).mul_mem (intCast_mem _ _) (mem i j), integrable_on_of_compact_support i, fun σ => ?_⟩
  rw [Real.exp_log (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)])]
  have h1 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i))
  linarith [hC i σ]

def subfield_integrality_condition : Prop := ∀ D : IsHypersurfacePresentation, polynomial_differentiation_condition_1.has_valuation_pullback_bounds D → ∃ b : ℕ, ∀ (x : complex_coordinate_condition D.n ℝ) (δ : transform_compatible D.n ℚ) (N : ℕ), D.Hom D δ → multivariate_polynomial_analytic_hypothesis.polynomial_ideal_point_set_condition N δ →
  x ∈ D.X → (∀ y ∈ D.X, W.aeval_eq_zero_iff_of_prime_relation δ y = y ↔ y = x) →
    ∃ t : complex_coordinate_condition D.n ℤ, E.ComplexVectorPairData D ⊤ t x ∧ |t ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ)

theorem denominator_bot_eq_top (D : IsHypersurfacePresentation) : D.exists_common_valuation_denominator ⊥ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  refine (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun hz => ?_
  rw [(Submodule.mem_bot ℚ).1 hz]
  simp [LinearMap.mem_ker, ad]

theorem analytic_polynomial_of_height_bounds (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : finite_scale_index.F.polynomial_elimination_condition_11) (block_perturbation_estimate : subfield_integrality_condition) : polynomial_hypothesis_of_group_and_derivative S := by
  intro matrix_bound_of_absolute_value D cr
  obtain ⟨c, hc⟩ := matrix_bound_of_absolute_value D cr
  obtain ⟨b, hb⟩ := block_perturbation_estimate D cr
  obtain ⟨y, k, η, combine_arithmetic_bounds, hh⟩ := exists_arithmetic_point_generating_algebra S weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria D
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    ⟨⌈(Module.finrank ℚ k : ℝ) + η + 3⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  refine ⟨(m + b) * c, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) combine_arithmetic_bounds hh ⟨local_approximation_bound.bot_lie_subspace_properties combine_arithmetic_bounds.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [denominator_bot_eq_top]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [denominator_bot_eq_top]; exact finite_scale_index.L.mem_derivation_residue_set_top⟩ (by rw [denominator_bot_eq_top]; exact hp) ht
  obtain ⟨k', -, hfin, h_le_115, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h_le_8419 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h_le_8419 c
  refine ⟨k', h_le_115, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX

section block_perturbation_estimate
variable {D : IsHypersurfacePresentation}

def root_coroot_of_rational_matrix (δ : transform_compatible D.n ℚ) : RootCorootAxioms D.n := LinearMap.ker (δ - 1).mulVecLin

theorem mem_fixed_space_iff_1 {δ : transform_compatible D.n ℚ} {v : complex_coordinate_condition D.n ℚ} : v ∈ root_coroot_of_rational_matrix δ ↔ δ *ᵥ v = v := by
  simp [root_coroot_of_rational_matrix, LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]

theorem mem_residue_set_iff_fixed {δ : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} : y ∈ derivation_residue_set (root_coroot_of_rational_matrix δ) ↔ W.aeval_eq_zero_iff_of_prime_relation δ y = y := by
  constructor
  · intro h
    have hle : derivation_residue_set (root_coroot_of_rational_matrix δ) ≤ LinearMap.eqLocus (multivariate_polynomial_analytic_hypothesis.exists_positive_trace_ratio δ).mulVecLin LinearMap.id := finite_scale_index.L.mul_vec_mem_of_generators.2 fun v wed_100 => by
      show multivariate_polynomial_analytic_hypothesis.exists_positive_trace_ratio δ *ᵥ cartier_operator_of_perfect_field v = cartier_operator_of_perfect_field v
      have e : multivariate_polynomial_analytic_hypothesis.exists_positive_trace_ratio δ *ᵥ cartier_operator_of_perfect_field v = cartier_operator_of_perfect_field (δ *ᵥ v) := by
        funext i
        simp [multivariate_polynomial_analytic_hypothesis.exists_positive_trace_ratio, cartier_operator_of_perfect_field, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [e, mem_fixed_space_iff_1.1 wed_100]
    exact hle h
  · intro h
    refine finite_scale_index.L.mem_real_span_of_rational_duals.2 fun φ => mem_fixed_space_iff_1.2 ?_
    rw [← finite_scale_index.L.linear_map_comp_rat_mul_vec]
    exact congrArg (φ ∘ ·) h

theorem coordinate_map_zero : cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 := funext fun i => by simp [cartier_operator_of_perfect_field]

theorem integral_vector_compatibility (δ : transform_compatible D.n ℚ) (x : complex_coordinate_condition D.n ℝ) (hxp : x ∈ homogeneous_system_of_integral_extension D.L) (hxV : x ∈ derivation_residue_set (root_coroot_of_rational_matrix δ)) (j₀ : ℕ)
    (hei_109 : ∀ j < j₀, ∀ a ∈ root_coroot_of_rational_matrix δ, MvPolynomial.eval a (lie_bracket_polynomial D.L j) = 0) (t : complex_coordinate_condition D.n ℤ)
    (htV : E.ComplexVectorPairData D (root_coroot_of_rational_matrix δ) t x) (hP : MvPolynomial.eval (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) (lie_bracket_polynomial D.L j₀) ≠ 0) : E.ComplexVectorPairData D ⊤ t x := by
  refine ⟨Submodule.mem_top, fun a _ ha => ?_⟩
  have h_loc_19430 : ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 := htV.2 _ htV.1 (finite_scale_index.L.ad_mul_vec_self_1 _)
  have htx : ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ x = 0 := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, h_loc_19430, neg_zero]
  have h_le_6537 : cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ∈ derivation_residue_set (root_coroot_of_rational_matrix δ) := finite_scale_index.local_approximation_bound.mem_real_span_of_rational_duals htV.1
  have h_loc_16179 : ∀ j : ℕ, (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))).charpoly.coeff j = ((ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).charpoly.coeff j : ℝ) := by
    intro j
    have e : ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).map (Rat.castHom ℝ) :=
      (map_ad_ring_hom D.L (Rat.castHom ℝ) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).symm
    rw [e, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hP' : (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).charpoly.coeff j₀ ≠ 0 := by
    rw [← aeval_ad_charpoly_coeff]
    first
    | exact hP
    | simpa [MvPolynomial.coe_aeval_eq_eval] using hP
    | simpa [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval] using hP
  have stable_subspace_of_commuting_span : ∀ a b : ℝ, (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))).charpoly.natTrailingDegree ≤
      (ad D.L ℝ (a • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) + b • x)).charpoly.natTrailingDegree := by
    intro a b
    have h1 : (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))).charpoly.natTrailingDegree ≤ j₀ := by
      apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [h_loc_16179]
      exact_mod_cast hP'
    refine h1.trans (Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun j hj => ?_)
    rw [← aeval_ad_charpoly_coeff]
    exact eval_eq_zero_on_real_span _ _ (fun a' ha' => hei_109 j hj a' ha') _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h_le_6537) (Submodule.smul_mem _ _ hxV))
  refine commuting_adjoint_of_minimal_nullity D.L (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) x htx hxp.1 stable_subspace_of_commuting_span (cartier_operator_of_perfect_field a) ?_
  rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, finite_scale_index.local_approximation_bound.ad_rat_cast_2, ← finite_scale_index.local_approximation_bound.map_mul_vec_eq_mul_vec_map_1, ha, coordinate_map_zero, neg_zero]

noncomputable def hypersurface_index (D : IsHypersurfacePresentation) : ℕ := ∑ j ∈ Finset.range (D.n + 1), (lie_bracket_polynomial D.L j).totalDegree

theorem eval_lie_polynomial_ne_zero (D : IsHypersurfacePresentation) (a : complex_coordinate_condition D.n ℚ) : MvPolynomial.eval a (lie_bracket_polynomial D.L D.n) ≠ 0 := by
  rw [show MvPolynomial.eval a (lie_bracket_polynomial D.L D.n) = MvPolynomial.aeval a (lie_bracket_polynomial D.L D.n) by
    first
    | rfl
    | simp [MvPolynomial.coe_aeval_eq_eval]]
  rw [aeval_ad_charpoly_coeff]
  have hm := Matrix.charpoly_monic (ad D.L ℚ a)
  have hd : (ad D.L ℚ a).charpoly.natDegree = D.n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h1 := hm.coeff_natDegree
  rw [hd] at h1
  rw [h1]
  exact one_ne_zero

theorem exists_bounded_integral_fixed_point_witness (D : IsHypersurfacePresentation) : ∃ c : ℕ, ∀ (x : complex_coordinate_condition D.n ℝ) (δ : transform_compatible D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.aeval_eq_zero_iff_of_prime_relation δ y = y ↔ y = x) → fib_100.finite_index_span_condition (root_coroot_of_rational_matrix δ) B →
      ∃ t : complex_coordinate_condition D.n ℤ, E.ComplexVectorPairData D ⊤ t x ∧ ∀ i, |t i| ≤ (B + hypersurface_index D + 2) ^ c := by
  classical
  obtain ⟨c, hc⟩ := finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation.exists_bounded_coordinate_translates D
  refine ⟨c, fun x δ B hδ hx hfix h_arg_4336 => ?_⟩
  have hxV : x ∈ derivation_residue_set (root_coroot_of_rational_matrix δ) := mem_residue_set_iff_fixed.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ root_coroot_of_rational_matrix δ, MvPolynomial.eval a (lie_bracket_polynomial D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, eval_lie_polynomial_ne_zero D 0⟩
  have degree_budget := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, eval_lie_polynomial_ne_zero D 0⟩
  have hei_109 : ∀ j < Nat.find ex, ∀ a ∈ root_coroot_of_rational_matrix δ, MvPolynomial.eval a (lie_bracket_polynomial D.L j) = 0 := by
    intro j hj a ha
    by_contra eva_108
    exact Nat.find_min ex hj ⟨a, ha, eva_108⟩
  have hsub : D.Sub (root_coroot_of_rational_matrix δ) := fun u hu u' hu' => mem_fixed_space_iff_1.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, mem_fixed_space_iff_1.1 hu, mem_fixed_space_iff_1.1 hu'])
  have h_loc_12790 : D.lie_subspace_compatible (root_coroot_of_rational_matrix δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ derivation_residue_set (root_coroot_of_rational_matrix δ), ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field u ∈ derivation_residue_set (root_coroot_of_rational_matrix δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, wed_100, rfl⟩ := hy
        rw [finite_scale_index.local_approximation_bound.ad_rat_cast_2, ← finite_scale_index.local_approximation_bound.map_mul_vec_eq_mul_vec_map_1]
        exact finite_scale_index.local_approximation_bound.mem_real_span_of_rational_duals (hsub v wed_100 u hu)
      | zero => simp [finite_scale_index.L.ad_zero_2]
      | add y z _ _ hy hz =>
        rw [finite_scale_index.L.ad_add_3, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [finite_scale_index.L.ad_smul_of_comm_ring, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (lie_bracket_polynomial D.L (Nat.find ex)).totalDegree ≤ hypersurface_index D :=
    Finset.single_le_sum (f := fun j => (lie_bracket_polynomial D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', h_arg_12684, h_loc_11712, noe_100⟩ := hc (root_coroot_of_rational_matrix δ) x B (hypersurface_index D) _ h_loc_12790 h_arg_4336 hκ degree_budget
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (mem_residue_set_iff_fixed.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, integral_vector_compatibility δ x' (connectedComponentIn_subset _ _ hx) hxV _ hei_109 t h_arg_12684 h_loc_11712, noe_100⟩
end block_perturbation_estimate

end finite_scale_index.indexed_polynomial_row
