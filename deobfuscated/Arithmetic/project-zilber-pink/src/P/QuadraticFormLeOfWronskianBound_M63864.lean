import P.ValuedFieldTransferCondition_M87165
import P.ExistsBoundedIntegerKernelGenerators_M77670
import P.PolynomialArithmeticOfAuxiliaryConditi_M42248
import P.PolynomialMatrixCriterion_M49751

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArithmeticAlgebra.ideal_tuple_condition
open Matrix Module finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.L ArithmeticMatrix.D
open finite_scale_index.fib_100.coordinate_neighborhood (commute_or_bounded_common_multiple exists_differential_span_certificate_1 PadicComplexRealization IntegralLieBracketBasis)
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR DifferentialHeightData)
open PolynomialMethods (Adj_101)
open PolynomialMatrix_4 (E Le)
open differentiable_function_integral_estimate.S (ad exists_bounded_conjugate_cocharacter chart_linear_comp_eq_transition)
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images

theorem exists_positive_dyadic_parameters (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → DifferentialHeightData c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → DifferentialHeightData (c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1))) R χ := by
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  intro f Q R χ s ⟨tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ e
  have p : ∀ i, 0 < χ i := s.forall.2 twm_100
  refine ⟨exists_endomorphism_of_transcendence_basis fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, tez_100, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ analytic_tensor_entry a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (invariant_period_coefficient (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le shifted_commutator_sandwich_eq_zero) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem transport_compatible_valuations (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : fib_100.analytic_polynomial_principle e) {c : ℝ} (hc : 0 < c) :
    ∀ P P' (η : matrix_transformation_group E.n) y y', η.1 = fib_100.block_diagonal_adjoint e P.1 P'.1 → D.CompatibleValuationFamily P c y → D'.CompatibleValuationFamily P' c y' → 
      E.CompatibleValuationFamily η (c / (1 * ((Fintype.card (Fin D.n ⊕ Fin D'.n) : ℝ) ^ 2 + 1))) (fib_100.thi_100 e y y') := by
  have k := exists_positive_dyadic_parameters (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, fib_100.thi_100 e χ χ', k e _ _ _ e.surjective
    ((funext projection_eq_sub_sum : fib_100.thi_100 e χ χ' ∘ e = _).symm ▸ ((mul_vec_eq_zero_of_det_ne_zero _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩
  obtain ⟨u, u', rfl⟩ := exists_frame_coordinates e u
  obtain ⟨v, v', rfl⟩ := exists_frame_coordinates e v
  have t : ∀ (A : transform_compatible D.n ℝ) B, (fib_100.block_diagonal_adjoint e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, block_diagonal_adjoint_apply]
  rw [(funext projection_eq_sub_sum : fib_100.thi_100 e u u' ∘ e = _), (funext projection_eq_sub_sum : fib_100.thi_100 e v v' ∘ e = _), fromBlocks_mulVec, smooth_bilinear_compact_bound, q,
    fib_100.int_102.map_block_diagonal_adjoint _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, smooth_bilinear_compact_bound, bilinear_form_eq_trace, h.1, block_diagonal_mul_vec_1,
    fib_100.int_102.block_diagonal_adjoint_mul, t]
  ring
theorem exists_period_height_data (a : EmbeddingWeightHypotheses) {g : ℕ} {D : IsHypersurfacePresentation} {b : Fin D.n → upper_half_plane_relation g ℤ} {π} (h : PadicComplexRealization D b π) {c₁ : ℝ} (p₁ : 0 < c₁) :
    ∃ P : matrix_transformation_group D.n, (∀ k i, ∃ p q, |P⁻¹.1 k i| = |b i p q|) ∧ ∀ τ ∈ exi_130 g,
      DifferentialHeightData c₁ (SiegelGeometry.finite_type_of_open_fiber_point τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) →
        D.CompatibleValuationFamily P (c₁ ^ 2 / ((2 * g + 2) * ((Fintype.card (power_series_order_ideal g × power_series_order_ideal g) : ℝ) ^ 2 + 1))) (π τ) := by
  have k₂ := exists_positive_dyadic_parameters (Fin D.n) (power_series_order_ideal g × power_series_order_ideal g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := exists_integral_symplectic_presentation h.toIntegralLieBracketBasis
  refine ⟨P, fun k i => ?_, fun τ t w => ⟨h.bij.1 t, ?_⟩⟩
  · obtain ⟨⟨p, q⟩, rfl⟩ := s k
    have u : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map (Int.cast : ℤ → ℝ) = 1 :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    have := congrFun₂ (e (P⁻¹.1.map Int.cast *ᵥ Pi.single i 1)) p q
    rw [mulVec_mulVec, u, one_mulVec, commute_or_bounded_common_multiple, Fintype.linearCombination_apply_single, one_smul, of_apply, mulVec_single_one] at this
    change _ = ((P⁻¹.1 (f (p, q)) i : ℤ) : ℝ) at this
    refine ⟨p, q.swap, Int.cast_injective (α := ℝ) ?_⟩
    rw [Int.cast_abs, Int.cast_abs, ← this]
    rcases q with q | q <;> simp [J, mul_apply, one_apply]
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.type_a_root_relations _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.coefficient_norm_1 g).1 τ t).1)
  have j' : ∀ X : upper_half_plane_relation g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [smooth_bilinear_compact_bound, bilinear_form_eq_trace, trace_pairing_of_idempotents h.toIntegralLieBracketBasis, trace_pairing_of_idempotents h.toIntegralLieBracketBasis, h.exists_integral_commutator_expansion, h.exists_integral_commutator_expansion, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from exists_bounded_integer_kernel_generators (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, transpose_eq_symplectic_mul (h.integral_matrix_over_ring _), J_transpose, SiegelGeometry.finite_type_of_open_fiber_point, h.complex_of_rooted_direction_system τ t]
  rw [h.complex_of_rooted_direction_system τ t] at j
  generalize commute_or_bounded_common_multiple ℝ b (π τ) = Y at *
  generalize commute_or_bounded_common_multiple ℝ b (_ *ᵥ u) = A
  generalize commute_or_bounded_common_multiple ℝ b (_ *ᵥ v) = B
  have shifted_commutator_sandwich_eq_zero := congrArg (fun X => (A * (X * B)).trace) j
  have mul_106 := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at shifted_commutator_sandwich_eq_zero mul_106 ⊢
  linear_combination (-(g : ℝ) - 1) * (shifted_commutator_sandwich_eq_zero + mul_106)

theorem orbit_approximation_of_entry_bound {n x : ℕ} (P : matrix_transformation_group n) (h : ∀ i j, |P⁻¹.1 i j| ≤ (x + 1 : ℕ)) : Adj_101 (n.factorial * (x + 1) ^ n + (x + 1)) P := fun i j => by
  have e : P⁻¹.1.adjugate = P⁻¹.1.det • P.1 := by
    rw [← Matrix.one_mul P⁻¹.1.adjugate, ← P.mul_inv, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have d : |P⁻¹.1.det| = 1 := Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 P⁻¹.isUnit)
  have k := det_le (A := P⁻¹.1.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := ((x + 1 : ℕ) : ℤ)) fun a b => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · simp
    · simp; positivity
    · exact h a b
  rw [← adjugate_apply, e, Matrix.smul_apply, smul_eq_mul, AbsoluteValue.abs_apply, abs_mul, d, one_mul, Fintype.card_fin, nsmul_eq_mul] at k
  exact ⟨k.trans (by exact_mod_cast Nat.le_add_right _ _), (h i j).trans (by exact_mod_cast Nat.le_add_left _ _)⟩
theorem quadratic_form_le_of_wronskian_bound {n x y : ℕ} {P : matrix_transformation_group n} (h : Adj_101 x P) (l : x ≤ y) : Adj_101 y P := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem abs_block_diagonal_entry_le {D D' E : IsHypersurfacePresentation} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {x : ℕ} {A : transform_compatible D.n ℤ} {B : transform_compatible D'.n ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ x) (i j) : |fib_100.block_diagonal_adjoint e A B i j| ≤ x := by
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [fib_100.int_102.block_diagonal_adjoint_apply]
  rcases i with i | i <;> rcases j with j | j
  exacts [h i j, Int.natCast_nonneg x, Int.natCast_nonneg x, h' i j]

theorem polynomial_bound_of_arithmetic_valuation (a : EmbeddingWeightHypotheses) (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) : polynomial_specialization_condition_6 := by
  rintro g r ⟨D, LieDirectSumDecomposition, E', _, π, e, s, p⟩ R hg ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ x m ⟨P, u, v⟩
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  dsimp only at *
  have hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R := s1.1
  have local_pair_relation : 65536 ≤ R := hR
  obtain ⟨c₁, c1, c0, k₁⟩ := SiegelGeometry.polynomial_matrix_criterion_2 g (1 / SiegelGeometry.N.dist_le_of_rare_residue_error g) (by unfold SiegelGeometry.N.dist_le_of_rare_residue_error; positivity) (E 1 R) (hR.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hg)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (differentiable_function_integral_estimate.S.reduced_period_matrix_mono hR hg))
  rw [PolynomialMatrix_4.exp_iterate_add] at c1
  obtain ⟨P₁, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_period_height_data a h c0
  have t := (weighted_product_pos_and_bound g).2 _ m.2.1
  have A : ∀ {y}, y ≤ R → Le 0 (E 3 R) y := fun l => .measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 3 l)
  have n1 : Le 0 (E 3 R) 1 := .exists_exponential_counting_parameters
  have power_growth_estimate_of_le_pow : Le 0 (E 3 R) 2 := .exists_exponential_counting_parameters
  have up : ∀ {k y}, Le k (E 3 R) y → k ≤ 99 → y ≤ E 9 R := fun l o => PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 hR (l.mono o))
  have g1 : Adj_101 (E 9 R) P₁ := quadratic_form_le_of_wronskian_bound (orbit_approximation_of_entry_bound (x := R) P₁ fun k i => by
    obtain ⟨p, q, o⟩ := bracket_quadratic_form_le k i
    obtain ⟨Q, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := determinant_product_equations_of_pos i p q
    rw [fib_100.coordinate_neighborhood.linear_combination_single_one] at parameter_product_le_1
    have := (arithmetic_valuation_condition_holds R (algebraMap ℚ ℂ (b i p q)) ⟨Q, def_101, ist_100, matrix_criterion_of_valuation_reduction, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
      ((congrArg _ parameter_product_le_1).trans (map_zero _))⟩).1
    rw [map_intCast, Complex.norm_intCast] at this
    rw [o]; exact_mod_cast this) (up (ad (exists_bounded_conjugate_cocharacter (A s2.2.1.1).norm_group_error_le (chart_linear_comp_eq_transition (ad (A le_rfl) n1) (A s2.2.1.1))) (ad (A le_rfl) n1)) (by norm_num))
  have g2 := quadratic_form_le_of_wronskian_bound u (PolynomialMatrix_4.le_expansion 9 R)
  have cg : Le 2 (E 3 R) (Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) := (exists_bounded_conjugate_cocharacter (ad (A hg) (A hg)) (ad (A hg) (A hg))).hei_100 (by simp)
  have ce : Le 1 (E 3 R) (Fintype.card (Fin LieDirectSumDecomposition.n ⊕ Fin D.n)) := (ad (A s2.2.1.1) (A s1.2.1.1)).hei_100 (by simp)
  have nu := up (exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter (chart_linear_comp_eq_transition (Le.measure_singleton_eq_zero (j := 0) le_rfl) power_growth_estimate_of_le_pow) (exists_bounded_conjugate_cocharacter (ad (exists_bounded_conjugate_cocharacter power_growth_estimate_of_le_pow (A hg)) power_growth_estimate_of_le_pow) (ad (chart_linear_comp_eq_transition cg power_growth_estimate_of_le_pow) n1))) (ad (chart_linear_comp_eq_transition ce power_growth_estimate_of_le_pow) n1)) (by norm_num)
  have exi_119 := PolynomialMatrix_4.le_expansion 3 R
  have k := fun c c0 => transport_compatible_valuations a.G.f.type_a_root_relations p (c := c) c0 P₁ P ⟨fib_100.block_diagonal_adjoint e P₁.1 P.1, fib_100.block_diagonal_adjoint e P₁⁻¹.1 P⁻¹.1,
    by rw [fib_100.int_102.block_diagonal_adjoint_mul, P₁.mul_inv, P.mul_inv, fib_100.int_102.block_diagonal_adjoint_one], by rw [fib_100.int_102.block_diagonal_adjoint_mul, P₁.inv_mul, P.inv_mul, fib_100.int_102.block_diagonal_adjoint_one]⟩ (π (is_admissible_matrix.local_component_lifting x.1)) x.2 rfl
  replace definable_formula_exists_arrays := definable_formula_exists_arrays _ t.1 (k₁ _ t).1
  have polynomial_continuity_2 := PolynomialMatrix_4.le_expansion 9 R
  generalize E 3 R = Q at *
  generalize E 9 R = Q' at *
  generalize Fintype.card (power_series_order_ideal g × power_series_order_ideal g) = y at *
  generalize Fintype.card (Fin LieDirectSumDecomposition.n ⊕ Fin D.n) = z at *
  have entry_condition : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have has_maximal_galois_displacement : (0 : ℝ) < Q' := Nat.cast_pos.2 (by omega)
  have c2 : (0 : ℝ) < 1 / (Q ^ 2 * ((2 * g + 2) * (y ^ 2 + 1))) := by positivity
  refine ⟨_, fun i j => ⟨abs_block_diagonal_entry_le e (fun i j => (g1 i j).1) (fun i j => (g2 i j).1) i j, abs_block_diagonal_entry_le e (fun i j => (g1 i j).2) (fun i j => (g2 i j).2) i j⟩,
    valuation_family_coefficient_transfer a (by positivity) ?_ (k _ c2 (valuation_family_coefficient_transfer a c2 ?_ definable_formula_exists_arrays) (valuation_family_coefficient_transfer a c2 ?_ v))⟩
  · rw [one_mul, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast nu)
  · rw [← div_div, one_div, ← inv_pow]
    gcongr
    exact inv_le_of_inv_le₀ c0 c1
  · refine one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) ?_
    exact_mod_cast exi_119.trans ((Nat.le_self_pow two_ne_zero Q).trans (Nat.le_mul_of_pos_right _ (by positivity)))
end ArithmeticAlgebra.ideal_tuple_condition
