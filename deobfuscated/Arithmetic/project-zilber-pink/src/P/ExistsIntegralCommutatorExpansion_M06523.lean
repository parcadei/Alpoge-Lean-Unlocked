import P.ZeroFreePolydiscIffRingBifiltration_M62294
import P.MatrixBoundsOfEntrywiseApprox_M70457
import P.LocalBoundMatrixImage_M96196
import P.ExistsKernelVectorOrBoundedMultiplier_M24816

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis.Int_101 Submodule
open analytic_matrix_data.MatrixNorms (ind_102 base_point_mem_1 completion_limit_of_lie_relations has_deriv_at_linear_exp_action)
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness SubspaceDivisorData)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix quotient_mk_eq_of_eventually_eq)
open NormedSpace (exp)
open scoped N.monodromy_comparison_condition
variable {n W : ℕ} {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℝ} {T T' : ℝ}
theorem bilinear_span_mem {R M N P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P) {s : Set M} {t : Set N} {V : Submodule R P} (h : ∀ a ∈ s, ∀ b ∈ t, f a b ∈ V) :
    ∀ a ∈ span R s, ∀ b ∈ span R t, f a b ∈ V := fun _ p b q =>
  (span_le (p := V.comap (f.flip b))).2 (fun a p => (span_le (p := V.comap (f a))).2 (h a p) q) p
def exists_integral_commutator_expansion (D : IsHypersurfacePresentation) (R : Type) [CommRing R] : complex_coordinate_condition D.n R →ₗ[R] complex_coordinate_condition D.n R →ₗ[R] complex_coordinate_condition D.n R := toLin'.toLinearMap ∘ₗ matrix_to_derivation_polynomial D.L R
def EvenHeightInequalities (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℝ) (T : ℝ) : Set (complex_coordinate_condition D.n ℝ) := {v | v ∈ to_laurent_series D.n ∧ 𝐐[D, x] v v ≤ T}
def AffineRelationSystem (n W : ℕ) (D : IsHypersurfacePresentation) : Prop := D.n ≤ n ∧ valuative_differential_condition D ∧ |(scaled_mul_mem_filtration D.L ℤ).det| ≤ W ∧ 2 ≤ W
theorem even_height_inequalities_mono (l : T ≤ T') : EvenHeightInequalities D x T ⊆ EvenHeightInequalities D x T' := fun _ a => ⟨a.1, a.2.trans l⟩
theorem AffineRelationSystem.mono (o : AffineRelationSystem n W D) {W' : ℕ} (l : W ≤ W') : AffineRelationSystem n W' D := ⟨o.1, o.2.1, o.2.2.1.trans (Nat.cast_le.2 l), o.2.2.2.trans l⟩
theorem AffineRelationSystem.exists_rescaled_parameter_bounds (o : AffineRelationSystem n W D) : (2 : ℝ) ≤ W := by exact_mod_cast o.2.2.2
theorem is_term_fintype_sum {a b : complex_coordinate_condition D.n ℝ} (q : ⁅a, b⁆ = 0) : ⁅b, a⁆ = 0 := by rw [← lie_skew, q, neg_zero]
theorem quadratic_form_of_zero_bracket {u v : complex_coordinate_condition D.n ℝ} (e : ⁅x, v⁆ = 0) : 𝐐[D, x] u v = -valuation_specialization_of_integral_generator D u v := by
  rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, (auxiliary_minor_bound D).exists_rational_intertwiner_of_weight_vanishing, e, lie_zero, smul_zero, add_zero]
theorem wronskian_bounds_of_group_data (l : D.n ≤ n) (t : 2 ≤ T) (m : x ∈ D.X) (h : x ∈ span ℝ (EvenHeightInequalities D x T)) {Z : ℕ} (z : T ^ n ≤ Z) : WronskianValuationBounds D Z x :=
  ⟨m, fun a a0 => not_lt.1 fun s => by
  have C := matrix_reduction_of_auxiliary_bounds m
  have a1 : projective_line_zero_count a ≠ 0 := fun e => a0 (projective_map_injective (e.trans (map_zero (int_coordinate_cast _)).symm))
  have e0 := C.quadratic_form_pos a1
  replace s : T ^ n * 𝐐[D, x] (projective_line_zero_count a) (projective_line_zero_count a) < 1 := (mul_le_mul_of_nonneg_right z e0.le).trans_lt (quotient_mk_eq_of_eventually_eq x _ _ ▸ s)
  let V := fun k : ℕ => span ℝ (EvenHeightInequalities D x (T ^ k * 𝐐[D, x] (projective_line_zero_count a) (projective_line_zero_count a)))
  have local_congruence_of_intertwining : Monotone V := fun i j l => span_mono (even_height_inequalities_mono (mul_le_mul_of_nonneg_right (pow_le_restrict_scalars t l) e0.le))
  have a2 : projective_line_zero_count a ∈ V 0 := subset_span ⟨integer_point_mem_laurent_series a, by simp⟩
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ : ∃ k < n, V (k + 1) ≤ V k := by
    by_contra! c
    have : ∀ k ≤ n, k < Module.finrank ℝ (V k) := fun k l => by
      induction k with
      | zero => exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, a2⟩, fun e => a1 (congrArg Subtype.val e)⟩
      | succ k i => exact Nat.lt_of_le_of_lt (i (by omega)) (finrank_lt_finrank_of_lt (lt_of_le_not_ge (local_congruence_of_intertwining k.le_succ) (c k l)))
    have := (this n le_rfl).trans_le (finrank_le _)
    rw [Module.finrank_fin_fun] at this
    omega
  have st : ∀ u ∈ V k, ⁅x, u⁆ ∈ V k := bilinear_span_mem (exists_integral_commutator_expansion D ℝ) (fun b p u q => mul_106 (subset_span ⟨laurent_bracket_mem p.1 q.1, (C.power_series_lift_of_generators b u).trans (by
    rw [pow_succ', mul_assoc]; exact mul_le_mul p.2 q.2 (C.dot_mul_vec_nonneg_of_mem _) (by linarith))⟩)) x h
  have com_109 := bilinear_span_mem (valuation_specialization_of_integral_generator D) (V := ⊥) (s := EvenHeightInequalities D x (T ^ k * 𝐐[D, x] (projective_line_zero_count a) (projective_line_zero_count a))) (t := EvenHeightInequalities D x (T ^ k * 𝐐[D, x] (projective_line_zero_count a) (projective_line_zero_count a))) fun u p v q => by_contra fun z => by
    have := (mul_le_mul_of_nonneg_right (pow_le_restrict_scalars t shifted_commutator_sandwich_eq_zero.le) e0.le).trans_lt s
    exact ((card_self_prod_le (exists_integer_valuation_specialization p.1 q.1) z).trans (C.triple_iterate_le_of_ack_bound u v)).not_gt (mul_lt_one_of_nonneg_of_lt_one_left (C.dot_mul_vec_nonneg_of_mem _) (p.2.trans_lt this)
      (q.2.trans this.le))
  have a3 := local_congruence_of_intertwining k.zero_le a2
  exact e0.ne' (neg_eq_zero.2 (com_109 _ a3 _ ((auxiliary_minor_bound D).exists_rational_intertwiner_of_weight_vanishing x _ ▸ add_mem a3 (smul_mem _ _ (st _ (st _ a3))))))⟩
theorem scaled_ball_mean_le_integral (l : D.n ≤ n) (t : 2 ≤ W) (m : x ∈ D.X) (h : ⊤ ≤ span ℝ (EvenHeightInequalities D x W)) : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ (W ^ (n * n + n) : ℕ) := by
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_linearIndependent ℝ (EvenHeightInequalities D x W)
  let e := (Module.Basis.mk mul_vec_eq_zero_of_det_ne_zero (by rw [Subtype.range_coe, s2]; exact h)).indexEquiv (Pi.basisFun ℝ (Fin D.n))
  choose a p using fun i => (s1 (e.symm i).2).1
  have q : (of a).map (Int.cast : ℤ → ℝ) = of fun i => (e.symm i).1 := Matrix.ext fun i j => (Rat.cast_intCast _).symm.trans (congrFun (p i) j)
  have u := card_self_prod_le ⟨_, (Int.cast_det (of a)).symm⟩ ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1
    (q ▸ mul_vec_eq_zero_of_det_ne_zero.comp _ e.symm.injective))).ne_zero
  have b := abs_det_le_pow_of_entry_bound l (T := W) (by exact_mod_cast t) (A := (of a).map (Int.cast : ℤ → ℝ) * (scaled_mul_mem_filtration D.L ℝ * ((of a).map (Int.cast : ℤ → ℝ))ᵀ))
    fun i j => abs_le_of_sq_le_sq' (by
      rw [q, sq (W : ℝ)]
      exact ((matrix_reduction_of_auxiliary_bounds m).triple_iterate_le_of_ack_bound _ _).trans (mul_le_mul (s1 (e.symm i).2).2 (s1 (e.symm j).2).2 ((matrix_reduction_of_auxiliary_bounds m).dot_mul_vec_nonneg_of_mem _) W.cast_nonneg)) W.cast_nonneg |> abs_le.2
  rw [det_mul, det_mul, det_transpose, mul_left_comm, ← sq, abs_mul, ← det_transform_identity, abs_sq] at b
  exact_mod_cast (show ((|(scaled_mul_mem_filtration D.L ℤ).det| : ℤ) : ℝ) ≤ _ from (Int.cast_abs.le.trans (le_mul_of_one_le_right (abs_nonneg _) u)).trans b)
theorem exists_subst_hom_preserving_constant (w : adjoint_differential_measure_condition) (n : ℕ) : ∃ c, ∀ D W x, AffineRelationSystem n W D → WronskianValuationBounds D W x → ∃ P, matrix_action_bound D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := exists_matrix_action_bound w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.exists_rescaled_parameter_bounds
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (pow_le_restrict_scalars this (Nat.le_succ _)))
theorem span_height_vectors_eq_top {P : matrix_transformation_group D.n} (s : matrix_action_bound D x P T) : ⊤ ≤ span ℝ (EvenHeightInequalities D x T) :=
  (exists_common_pullback_ring P).span_eq.ge.trans (span_mono (Set.range_subset_iff.2 fun i => ⟨coordinate_mem_field_1 i, s.2.2 i⟩))
theorem diagonal_exponent_le_add_one (t : (2 : ℝ) ≤ W) (c : ℕ) : (W : ℝ) ≤ (W ^ (c + 1)) ^ 1 := by rw [pow_one]; exact le_self_pow₀ (by linarith) c.succ_ne_zero
theorem germ_expression_bound_of_commuting_span (w : adjoint_differential_measure_condition) (z : power_series_evaluation_valuation_condition) (n : ℕ) : ∃ c, ∀ D W x (S : Set _), AffineRelationSystem n W D → x ∈ D.X → S ⊆ EvenHeightInequalities D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → GermExpressionBound D (W ^ c) x := by
  obtain ⟨c, w⟩ := exists_subst_hom_preserving_constant w n
  obtain ⟨c1, map_zeta_ratio_inv_action⟩ := local_bound_matrix_image z n 1
  obtain ⟨c2, determinant_product_equations_of_fintype⟩ := local_bound_matrix_image z n c1
  refine ⟨(n + 1) * ((c + 1) * c2 + 1), fun D W x S o m s k h => ?_⟩
  have C := matrix_reduction_of_auxiliary_bounds m
  have tez_100 := Nat.le_self_pow n.succ_ne_zero W
  have exists_rational_intertwiner_of_weight_vanishing : WronskianValuationBounds D (W ^ (n + 1)) x := wronskian_bounds_of_group_data o.1 o.exists_rescaled_parameter_bounds m (span_mono s h) (by exact_mod_cast pow_le_restrict_scalars o.exists_rescaled_parameter_bounds n.le_succ)
  replace o := o.mono tez_100
  replace s := s.trans (even_height_inequalities_mono (Nat.cast_le.2 tez_100))
  rw [pow_mul]
  generalize W ^ (n + 1) = W at o s exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨P, B⟩ := w D W x o exists_rational_intertwiner_of_weight_vanishing
  have t := B.2.1
  obtain ⟨u, shifted_commutator_sandwich_eq_zero⟩ := map_zeta_ratio_inv_action D x P _ S (fun a => N.A.ad a.1) o.1 B fun a i => ⟨laurent_bracket_mem (s a.2).1 (coordinate_mem_field_1 i), (C.power_series_lift_of_generators _ _).trans
    (zero_free_polydisc_mul t ((s a.2).2.trans (diagonal_exponent_le_add_one o.exists_rescaled_parameter_bounds c)) (B.tendsto_of_flat_valuation_transfer i) (C.dot_mul_vec_nonneg_of_mem _))⟩
  obtain ⟨v, mul_106⟩ := determinant_product_equations_of_fintype D x P _ _ (fun j => N.A.ad (u j)) o.1 B fun j i => ⟨laurent_bracket_mem (shifted_commutator_sandwich_eq_zero.1 j).1 (coordinate_mem_field_1 i), (C.power_series_lift_of_generators _ _).trans
    (zero_free_polydisc_mul t (shifted_commutator_sandwich_eq_zero.1 j).2.1 (B.tendsto_of_flat_valuation_transfer i) (C.dot_mul_vec_nonneg_of_mem _))⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (complex_coordinate_condition D.n ℝ), ∀ a, a ∈ V ↔ ∀ j, N.A.ad (u j) a = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (u j)), fun u => by simp only [mem_iInf, LinearMap.mem_ker]⟩
  have a0 : ∀ {a : complex_coordinate_condition D.n ℝ} {s : Set (complex_coordinate_condition D.n ℝ)}, (∀ b ∈ s, ⁅b, a⁆ = 0) → ∀ b ∈ span ℝ s, ⁅a, b⁆ = 0 := fun {a _} q =>
    (span_le (p := LinearMap.ker (N.A.ad a))).2 fun b r => is_term_fintype_sum (q b r)
  have a1 : ∀ a ∈ V, ∀ b : complex_coordinate_condition D.n ℝ, (∀ s ∈ S, ⁅s, b⁆ = 0) → ⁅a, b⁆ = 0 := fun a p b q =>
    a0 (Set.forall_mem_range.2 ((hV a).1 p)) b (shifted_commutator_sandwich_eq_zero.2.1 b fun s => q s s.2)
  have affine_relation_system_and : ∀ a ∈ V, ⁅x, a⁆ = 0 := fun a p => is_term_fintype_sum (a1 a p x fun s q => a0 (fun b r => k b r s q) x h)
  have a2 : ∀ a ∈ N.monodromy_comparison_condition.exists_subst_hom_preserving_constant V, ∀ b ∈ N.monodromy_comparison_condition.exists_subst_hom_preserving_constant V, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((real_ad_rat a b).symm.trans (a1 _ p _ fun s r => is_term_fintype_sum (a1 _ q s fun s' r' => k s' r' s r))) i)
  have a3 : D.SmallRangeSequence (N.monodromy_comparison_condition.exists_subst_hom_preserving_constant V) x := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := mul_106.1 j
    rw [← r] at q ⊢
    exact rational_cast_mem_real_span ((hV _).2 q)) (mul_106.2.1 x fun j => a0 (fun b r => (shifted_commutator_sandwich_eq_zero.1 j).2.2 ⟨b, r⟩) x h)⟩
  obtain ⟨N, n0, n1, q⟩ := mul_106.2.2 fun a p b => C.scalar_eq_zero_of_zero_map (by rw [quadratic_form_of_zero_bracket (affine_relation_system_and a ((hV a).2 p)), b, neg_zero])
  refine ⟨wronskian_valuation_bounds_mono exists_rational_intertwiner_of_weight_vanishing (Nat.le_self_pow (Nat.succ_ne_zero _) _), ?_, N, by
    exact_mod_cast n1.trans ((pow_mul _ _ _).ge.trans (pow_le_restrict_scalars o.exists_rescaled_parameter_bounds (Nat.le_succ _))), _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0,
    fun a => (q a).imp fun b r => ⟨(hV _).2 r.1, fun u p => ?_⟩⟩
  · rw [IsHypersurfacePresentation.sd, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := ad_sq_eq_neg m a.2
    rw [show ad D.L ℝ x *ᵥ u = 0 from affine_relation_system_and u (mul_vec_mem_of_generators.2 (fun _ p => (sInf_le a3.2 : D.subobject_of_weighted_submodule x ≤ _) p) a.1), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  have := r.2 _ ((hV _).1 p)
  rw [show (N : ℝ) • projective_line_zero_count a - projective_line_zero_count b = cartier_operator_of_perfect_field ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) from funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]] at this
  exact Rat.cast_eq_zero.1 ((local_approximation_bound.real_cast_bilinear_form _ _).symm.trans this)
theorem quadratic_form_le_of_orthogonal_sub (m : x ∈ D.X) {u v : complex_coordinate_condition D.n ℝ} (h : 𝐐[D, x] (u - v) v = 0) : 𝐐[D, x] v v ≤ 𝐐[D, x] u u := by
  have := (matrix_reduction_of_auxiliary_bounds m).dot_mul_vec_nonneg_of_mem (u - v)
  simp only [map_sub, LinearMap.sub_apply, (matrix_reduction_of_auxiliary_bounds m).approximate_quadratic_form_comm v u] at h this
  linarith
theorem exists_commuting_fixed_spanning_set (w : adjoint_differential_measure_condition) (z : power_series_evaluation_valuation_condition) (n : ℕ) : ∃ c, ∀ D W x l, AffineRelationSystem n W D → GermExpressionBound D W x → D.OrderedFamilyIso D l → rational_matrix_bound_2 W l → aeval_eq_zero_iff_of_prime_relation l x = x →
    ∃ S ⊆ EvenHeightInequalities D x (W ^ c), (∀ a ∈ S, aeval_eq_zero_iff_of_prime_relation l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := exists_subst_hom_preserving_constant w n
  obtain ⟨c1, map_zeta_ratio_inv_action⟩ := local_bound_matrix_image z n 3
  obtain ⟨c2, determinant_product_equations_of_fintype⟩ := local_bound_matrix_image z n (c1 + 4)
  refine ⟨(c + 1) * c2, fun D W x l o ⟨exists_rational_intertwiner_of_weight_vanishing, s0, N, n1, U, u1, mem_subfield_of_algebraic_sequence, n0, triple_sub_one_mul_eq_zero⟩ i ⟨q, q0, bracket_quadratic_form_le, exi_145⟩ e => ?_⟩
  obtain ⟨P, B⟩ := w D W x o exists_rational_intertwiner_of_weight_vanishing
  have t := B.2.1
  have C := matrix_reduction_of_auxiliary_bounds exists_rational_intertwiner_of_weight_vanishing.1
  have affine_relation_system_and : ∀ a ∈ derivation_residue_set U, ⁅x, a⁆ = 0 := fun a p => (finrank_eq_zero.1 ((finrank_residue_inf_plane (lie_compatible_of_small_range (small_range_sequence_of_det exists_rational_intertwiner_of_weight_vanishing.1))).trans (congrArg (2 * ·) s0))).le
    ⟨ad_mem_of_rational_generators (fun a p b q => rational_cast_mem_real_span (mem_subfield_of_algebraic_sequence a p b q)) x u1.2.2 a p, a, rfl⟩
  choose b evr_100 blm_100 using fun i => triple_sub_one_mul_eq_zero (P.1ᵀ i)
  replace blm_100 : ∀ i, ∀ a ∈ derivation_residue_set U, valuation_specialization_of_integral_generator D ((N : ℝ) • exists_common_pullback_ring P i - projective_line_zero_count (b i)) a = 0 := fun i a p => by
    rw [pullback_eq_cast_transpose_row, show (N : ℝ) • projective_line_zero_count _ - projective_line_zero_count (b i) = cartier_operator_of_perfect_field ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P.1ᵀ i) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b i)) from funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]]
    exact real_pairing_zero_of_rat_pairing_zero (blm_100 i) a p
  have def_100 : ∀ i j, ⁅projective_line_zero_count (b i), exists_common_pullback_ring P j⁆ ∈ to_laurent_series D.n ∧ 𝐐[D, x] ⁅projective_line_zero_count (b i), exists_common_pullback_ring P j⁆ ⁅projective_line_zero_count (b i), exists_common_pullback_ring P j⁆ ≤ (W ^ (c + 1)) ^ (3 + 1) := fun i j =>
    ⟨laurent_bracket_mem (integer_point_mem_laurent_series _) (coordinate_mem_field_1 j), (C.power_series_lift_of_generators _ _).trans (zero_free_polydisc_mul t ((quadratic_form_le_of_orthogonal_sub exists_rational_intertwiner_of_weight_vanishing.1 ((quadratic_form_of_zero_bracket (affine_relation_system_and _ (rational_cast_mem_real_span (evr_100 i)))).trans (neg_eq_zero.2
      (blm_100 i _ (rational_cast_mem_real_span (evr_100 i)))))).trans ((approximate_quadratic_form_smul_diag _ _).trans_le (zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t N.cast_nonneg ((Nat.cast_le.2 n1).trans (diagonal_exponent_le_add_one o.exists_rescaled_parameter_bounds c)))
      (B.tendsto_of_flat_valuation_transfer i) (C.dot_mul_vec_nonneg_of_mem _)))) (B.tendsto_of_flat_valuation_transfer j) (C.dot_mul_vec_nonneg_of_mem _))⟩
  have hx : (N : ℝ) • x = ∑ i, (exists_common_pullback_ring P).repr x i • projective_line_zero_count (b i) := sub_eq_zero.1 (pairing_radical_eq_zero (lie_compatible_of_small_range u1) _ (sub_mem (smul_mem _ _ u1.2.2)
    (sum_mem fun i _ => smul_mem _ _ (rational_cast_mem_real_span (evr_100 i)))) fun a p => by
      nth_rw 1 [← (exists_common_pullback_ring P).sum_repr x]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (blm_100 i a p))
  obtain ⟨u, shifted_commutator_sandwich_eq_zero⟩ := map_zeta_ratio_inv_action D x P _ _ (fun i => finite_scale_index.N.A.ad (projective_line_zero_count (b i))) o.1 B def_100
  obtain ⟨v, v1, v2, -⟩ := determinant_product_equations_of_fintype D x P _ _ (fun j : Option (Fin D.n ⊕ Fin D.n) => j.elim ((q : ℝ) • ((bifiltration_and_deriv_compatibility_of_over l).mulVecLin - LinearMap.id))
    fun j => finite_scale_index.N.A.ad (j.elim u fun i => projective_line_zero_count (b i))) o.1 B (by
    rintro (_ | j | j) k
    · show (q : ℝ) • (bifiltration_and_deriv_compatibility_of_over l *ᵥ exists_common_pullback_ring P k - exists_common_pullback_ring P k) ∈ _ ∧ 𝐐[D, x] ((q : ℝ) • (bifiltration_and_deriv_compatibility_of_over l *ᵥ exists_common_pullback_ring P k - exists_common_pullback_ring P k)) ((q : ℝ) • _) ≤ _
      have := quadratic_form_map_mul_vec (finite_family_of_ordered_iso_1 i).1 x (exists_common_pullback_ring P k) (exists_common_pullback_ring P k)
      have a := zero_free_polydisc_add t (B.tendsto_of_flat_valuation_transfer k) (B.tendsto_of_flat_valuation_transfer k)
      rw [show bifiltration_and_deriv_compatibility_of_over l *ᵥ x = x from e] at this
      exact ⟨smul_sub (q : ℝ) _ (exists_common_pullback_ring P k) ▸ sub_mem (smul_mul_vec_mem_laurent_space exi_145 (coordinate_mem_field_1 k)) (smul_mem_laurent_space ⟨q, rfl⟩ (coordinate_mem_field_1 k)), (approximate_quadratic_form_smul_diag _ _).trans_le
        ((zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t q.cast_nonneg ((Nat.cast_le.2 bracket_quadratic_form_le).trans (diagonal_exponent_le_add_one o.exists_rescaled_parameter_bounds c))) ((C.quadratic_sub_le _ _).trans
          (by linarith [zero_free_polydisc_add t a a] : _ ≤ ((W : ℝ) ^ (c + 1)) ^ (1 + 1 + 1))) (C.dot_mul_vec_nonneg_of_mem _)).trans (pow_le_restrict_scalars t (by omega)))⟩
    exacts [⟨laurent_bracket_mem (shifted_commutator_sandwich_eq_zero.1 j).1 (coordinate_mem_field_1 k), ((C.power_series_lift_of_generators _ _).trans (zero_free_polydisc_mul t (shifted_commutator_sandwich_eq_zero.1 j).2.1 (B.tendsto_of_flat_valuation_transfer k) (C.dot_mul_vec_nonneg_of_mem _))).trans (pow_le_restrict_scalars t (by omega))⟩,
      ⟨(def_100 j k).1, (def_100 j k).2.trans (pow_le_restrict_scalars t (by omega))⟩])
  refine ⟨_, Set.range_subset_iff.2 fun j => ⟨(v1 j).1, pow_mul (W : ℝ) _ _ ▸ (v1 j).2.1⟩, Set.forall_mem_range.2 fun j => ⟨sub_eq_zero.1
    ((smul_eq_zero_iff_right (Nat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ((v1 j).2.2 none)), Set.forall_mem_range.2 fun k =>
    (span_le (p := LinearMap.ker (finite_scale_index.N.A.ad (v j)))).2 (Set.range_subset_iff.2 fun i => is_term_fintype_sum ((v1 j).2.2 (some (.inl i))))
      (shifted_commutator_sandwich_eq_zero.2.1 _ fun i => (v1 k).2.2 (some (.inr i)))⟩, v2 x ?_⟩
  rintro (_ | j | j)
  · exact smul_eq_zero_of_right (q : ℝ) (sub_eq_zero.2 e)
  · refine (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n0.ne' : (N : ℝ) ≠ 0)).1 ((lie_smul _ (u j) x).symm.trans ?_)
    rw [hx, lie_sum]
    exact Finset.sum_eq_zero fun i _ => (lie_smul _ _ _).trans (smul_eq_zero_of_right _ (is_term_fintype_sum ((shifted_commutator_sandwich_eq_zero.1 j).2.2 i)))
  exact is_term_fintype_sum (affine_relation_system_and _ (rational_cast_mem_real_span (evr_100 j)))

end finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
