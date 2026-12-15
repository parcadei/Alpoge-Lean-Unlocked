import P.TrdegOfIndependentCoordinatePolynomial_M14075
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric PolynomialMethods.H PolynomialMethods.H.G
open PolynomialMethods.K (Sc ScaleDominates o097893)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses GeneratedSublattice arithmetic_zero_iff_eq chain_succ_iff arithmetic_hypotheses_one_iff)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open finite_scale_index.N (ProductFieldAutomorphism)
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates)
variable {s : Sc} {D : IsHypersurfacePresentation}
theorem regular_function_field_estimate {c : ℕ} (h : reduction_witness_predicate D c) : ∀ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) (a : HasComplexityBound g), a.projective_chart_valuation_estimate → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact eqv_mono (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.ana_103 j).comp ha.2.1 ha.2.2) t b)
theorem finite_matrix_condition_of_bound {c : ℕ} (u : reduction_witness_predicate D c) : finite_index_family D c := fun g R k a ha => by
  have h := regular_function_field_estimate u
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, h_loc_14464, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => arithmetic_zero_iff_eq.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := chain_succ_iff.1 hb
      have r := h1.1
      have abv_100 : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ abv_100 j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) abv_100, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact equiv_trans_1 (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : ArithmeticHypotheses SplitLieQuotient (L.length * (k + 1) + 1) a (a.aeval_preserves_congruence L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact arithmetic_hypotheses_one_iff.2 (split_quotient_of_eq_on_ball ha rfl rfl fun t _ => (one_act_coordinates _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (h_loc_14464 δ List.mem_cons_self)).trans (arithmetic_hypotheses_map (ih fun x hx => h_loc_14464 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (arithmetic_hypotheses_one_iff.2 (split_quotient_of_eq_on_ball (b := a.aeval_preserves_congruence (δ.1 * L.prod.1)) (chart_estimate_action (chart_estimate_action ha _) _) rfl rfl fun t ht =>
          (mul_act_coordinates _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.generic_point_degree_comparison (by gcongr) (split_quotient_of_eq_on_ball (chart_estimate_action ha _) rfl rfl fun _ _ => rfl)
end finite_scale_index.lie_matrix_subgroup.Int_100

namespace finite_scale_index.lie_matrix_subgroup.Ab
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100.InvariantSubmodule Filter PolynomialMethods.H.G
open PolynomialMethods.K (Sc ScaleDominates o097893)
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat)
open SiegelGeometry (real_matrix_of_int)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono normalized_inverse_data_mul_2 normalized_inverse_add normalized_inverse_neg normalized_inverse_transpose normalized_inverse_cast_iff exists_pow_bound abs_trace_le_card_mul_1 transpose_eq_of_positive_semidefinite trace_transpose_mul_pos_1 trace_pairing_symmetric block_diagonal_adjoint exists_trace_commutator_bound relative_derivation_mul_left
  relative_derivation_mul_right)
variable {s : Sc} {D : IsHypersurfacePresentation}
theorem determinant_product_equations_of_matrix (adjoint_conjugate_bracket_coordinates : Z s D) : determinant_product_equations s 15 (presentation_matrix D) := by
  have := adjoint_conjugate_bracket_coordinates.o153732
  let W := (scaled_mul_mem_filtration D.L ℤ).det • (scaled_mul_mem_filtration D.L ℤ).adjugate
  have he := ((((uniform_transform_bound_at_index.exists_complex_lattice_realization (s := s) (w := fun (p : transform_compatible D.n ℝ × transform_compatible D.n ℝ) B => has_normalized_inverse_data B p.1 ∧ has_normalized_inverse_data B p.2) fun _ _ => And.left).matrix_evaluations_eq_on_domain
    (.const (C := etale_solution_span_pow W) adjoint_conjugate_bracket_coordinates.w)).matrix_evaluations_eq_on_domain (uniform_transform_bound_at_index.exists_complex_lattice_realization fun _ _ => And.right).trdeg_of_independent_coordinate_polynomials).matrix_evaluations_eq_on_domain (.const adjoint_conjugate_bracket_coordinates.exists_bounded_integer_kernel_generators.1)).up 3
  unfold uniform_transform_bound_at_index PolynomialMethods.H.uniform_transform_bound_3 at he
  have := ScaleDominates.arithmetic_function_family_of_intertwining (s := s) (j := 3)
  generalize s.arithmetic_function_family_of_intertwining 3 = e at *
  obtain ⟨c, _, hc⟩ := exists_factorial_unit_bound s ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n)))
    (D.n * D.n * ((D.n * D.n).factorial * (D.n + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((scaled_mul_mem_filtration D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem))
  have hlo_145 : etale_solution_span_pow W * scaled_mul_mem_filtration D.L ℝ = ((scaled_mul_mem_filtration D.L ℤ).det : ℝ) ^ 2 • 1 := (homogeneous_eval_mul W (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← solution_span_one]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have eval_eq_zero_of_aeval_eq_zero_of_indep : ∀ a b, ((a * W * bᵀ * scaled_mul_mem_filtration D.L ℤ).trace : ℤ) = block_diagonal_adjoint (etale_solution_span_pow W) (scaled_mul_mem_filtration D.L ℝ) (etale_solution_span_pow a) (etale_solution_span_pow b) := fun a b => by
    rw [← trace_real_matrix_of_int]
    change (etale_solution_span_pow _).trace = _
    rw [homogeneous_eval_mul, homogeneous_eval_mul, homogeneous_eval_mul]
    rfl
  refine ⟨c, ⟨o097893 s _ _⟩, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := local_approximation_bound.matrix_pos_def_of_mem o.1
  have bracket_quadratic_form_le := gram_form_eq_quadratic_of_sum hlo_145 o.1
  have c0 : Commute (ad D.L ℝ y) (etale_solution_span_pow v) := sub_eq_zero.1 ((domain_scale_zero_iff_ad_stable p o y).2 o.2.2)
  have c1 : affine_map_intertwines D.L y * etale_solution_span_pow v = etale_solution_span_pow v * affine_map_intertwines D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (transform_compatible D.n ℝ) := LinearMap.mulRight ℝ (etale_solution_span_pow v) - LinearMap.mulLeft ℝ (etale_solution_span_pow v)
  have hφ : ∀ z, φ (etale_solution_span_pow z) = etale_solution_span_pow (z * v - v * z) := fun z => by rw [etale_solution_span_sub, homogeneous_eval_mul, homogeneous_eval_mul]; rfl
  let local_subgroup_bound : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * scaled_mul_mem_filtration D.L ℤ).trace
  let h_loc_4988 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * scaled_mul_mem_filtration D.L ℤ).trace
  have := SiegelGeometry.weighted_degree_sequence_condition.symplectic_phase_eq _ (block_diagonal_adjoint (etale_solution_span_pow W) (scaled_mul_mem_filtration D.L ℝ)) (LinearMap.mulRight ℝ (affine_map_intertwines D.L y) ∘ₗ LinearMap.mulLeft ℝ (affine_map_intertwines D.L y)) φ n
    (fun i => etale_solution_span_pow (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix local_subgroup_bound) ((Int.castRingHom ℝ).mapMatrix h_loc_4988)
    (fun u w => (bracket_quadratic_form_le u w).trans ((congrArg _ (trace_pairing_symmetric (transpose_eq_of_positive_semidefinite hH.inv.posSemidef) (auxiliary_polynomial_substitution_1 o.1) _ _)).trans (bracket_quadratic_form_le w u).symm))
    (fun u hu => (mul_pos δ0 (trace_transpose_mul_pos_1 hH.inv hH hu)).trans_eq (bracket_quadratic_form_le u u).symm)
    (LinearMap.ext fun z => by
      change affine_map_intertwines D.L y * (z * etale_solution_span_pow v - etale_solution_span_pow v * z) * affine_map_intertwines D.L y =
        affine_map_intertwines D.L y * z * affine_map_intertwines D.L y * etale_solution_span_pow v - etale_solution_span_pow v * (affine_map_intertwines D.L y * z * affine_map_intertwines D.L y)
      linear_combination (norm := noncomm_ring) -(affine_map_intertwines D.L y * z * c1) - c1 * z * affine_map_intertwines D.L y)
    (fun u => (bracket_quadratic_form_le _ _).trans_le ((mul_le_mul_of_nonneg_left ((exists_trace_commutator_bound hH (ad_sq_sub_two_i_smul_ad_eq_zero p) (transpose_mul_form_eq_form_mul p o) (exists_coordinate_slice_degree_lt_three p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (bracket_quadratic_form_le u u).symm)))) li
    (fun i => lattice_eq_real_span x ▸ sandwich_mem_real_span o.1 st (mem_generated_submodule ⟨i, rfl⟩)) (fun i j => ⟨eval_eq_zero_of_aeval_eq_zero_of_indep _ _, by rw [hφ, hφ]; exact eval_eq_zero_of_aeval_eq_zero_of_indep _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (map_span_mem_of_generators φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix local_subgroup_bound).adjugate * (Int.castRingHom ℝ).mapMatrix h_loc_4988).trace =
      ((local_subgroup_bound.adjugate * h_loc_4988).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(local_subgroup_bound.adjugate * h_loc_4988).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have evr_100 : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix local_subgroup_bound i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := abs_trace_le_card_mul_1 (he (etale_solution_span_pow (x i), etale_solution_span_pow (x j)) B hB ⟨normalized_inverse_cast_iff.2 (hx i), normalized_inverse_cast_iff.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (eval_eq_zero_of_aeval_eq_zero_of_indep (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) evr_100
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : transform_compatible m ℤ}, Isr_100 l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (relative_derivation_mul_left _ fun i j =>
      t (relative_derivation_mul_right (relative_derivation_mul_right (relative_derivation_mul_right (relative_derivation_commutator (hl i)) W) (x j * v - v * x j)ᵀ) (scaled_mul_mem_filtration D.L ℤ))))
end finite_scale_index.lie_matrix_subgroup.Ab
