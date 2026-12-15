import P.TendstoOfFlatValuationTransfer_M73261
import P.FactorialMulEntryIntegral_M85756
import P.ExistsIntermediateFieldWithIndepGenera_M74516
import P.HomogeneousEvalNormalize_M99616

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.ValuedLinearMap
open finite_scale_index Matrix finite_scale_index.L Function LocalPolynomialHeights
open W (valuative_differential_condition)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le FilteredRationalSection Sig_100 zilber_pink_height_conjecture)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients norm_leading_coeff_mul_le)
section
variable {S j n : ℕ} (b : ContainsSpecialLinear_1 S) {K : Type} [Field K] {x y : K} {H D : IsHypersurfacePresentation}
include b
theorem optional_place_transition : AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[4] (A j S) ≤ A (j + 1) S := (AckermannBounds_1.special_linear_small_rank (NumberFieldPolynomials_5.exi_138 b)).trans_eq NumberFieldPolynomials_5.iterate_bound_succ.symm
theorem siegel_arithmetic_action_mul (h : is_dependent_over_set (A j S) x) (k : is_dependent_over_set (A j S) y) : is_dependent_over_set (A (j + 1) S) (x * y) := is_dependent_over_set_mono (AckermannBounds_1.dependent_mul h k (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by norm_num))) (optional_place_transition b)
theorem split_lie_quotient_add_1 (h : is_dependent_over_set (A j S) x) (k : is_dependent_over_set (A j S) y) : is_dependent_over_set (A (j + 1) S) (x + y) := is_dependent_over_set_mono (AckermannBounds_1.dependent_add_1 h k (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by norm_num))) (optional_place_transition b)
theorem dependent_sub (h : is_dependent_over_set (A j S) x) (k : is_dependent_over_set (A j S) y) : is_dependent_over_set (A (j + 2) S) (x - y) := by
  have o : 1 ≤ A j S := NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by norm_num)
  have := split_lie_quotient_add_1 b (is_dependent_over_set_mono h (stage_bound_mono_1 j.le_succ S)) (siegel_arithmetic_action_mul b (AckermannBounds_1.exists_int_eq_coordinate (c := -1) (by rw [abs_neg, abs_one]; exact_mod_cast o) o) k)
  rwa [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
theorem exists_common_scale (l : n ≤ S) {f : Fin n → K} (h : ∀ i, is_dependent_over_set (A j S) (f i)) : is_dependent_over_set (A (j + 1) S) (∑ i, f i) :=
  is_dependent_over_set_mono (AckermannBounds_1.dependent_sum_of_card_le_1 ((Finset.card_fin n).trans_le (NumberFieldPolynomials_5.polynomial_sum_range_bound l)) fun i _ => h i) (optional_place_transition b)
theorem iterated_ideal_bounds_mul {σ τ : Type} {P : Matrix σ (Fin n) ℚ} {Q : Matrix (Fin n) τ ℚ} (l : n ≤ S) (h : IteratedIdealBounds (A j S) P) (k : IteratedIdealBounds (A j S) Q) :
    IteratedIdealBounds (A (j + 2) S) (P * Q) := fun i t => exists_common_scale b l fun a => siegel_arithmetic_action_mul b (h i a) (k a t)
theorem dependent_mul_vec {n' : ℕ} {P : Matrix (Fin n') (Fin n) ℚ} {v : complex_coordinate_condition n ℝ} (l : n ≤ S) (h : IteratedIdealBounds S P) (s : ∀ i, is_dependent_over_set (A j S) (v i)) (i) :
    is_dependent_over_set (A (j + 2) S) ((exists_positive_trace_ratio P *ᵥ v) i) := exists_common_scale b l fun a => siegel_arithmetic_action_mul b (is_dependent_over_set_mono (K.ValuedSubfields_1.dependent_map (Rat.castHom ℝ) (h i a)) (le_expanded_bound_of_level_le j S)) (s a)
theorem iterated_ideal_bounds_of_projective (s : projective_point_field_condition D.L S) : IteratedIdealBounds (A 3 S) (scaled_mul_mem_filtration D.L ℚ) := fun i k => by
  have o : 1 ≤ S := le_trans (by norm_num) b
  show is_dependent_over_set _ (((D.L.c i * D.L.c k).trace : ℤ) : ℚ)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  exact exists_common_scale b s.1 fun a => exists_common_scale b s.1 fun t => siegel_arithmetic_action_mul (j := 0) b (AckermannBounds_1.exists_int_eq_coordinate (s.2 ..) o) (AckermannBounds_1.exists_int_eq_coordinate (s.2 ..) o)
theorem rational_matrix_bound_of_similitude {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {q : ℚ} (residue_fiber_transform : projective_point_field_condition H.L S) (h_loc_14320 : projective_point_field_condition D.L S) (s : valuative_differential_condition H) (h : IteratedIdealBounds (A 3 S) φ)
    (k : φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ) (q0 : 0 ≤ q) {Z : ℕ} (l : A 8 S ≤ Z) :
    ∃ a : ℕ, (Z.factorial : ℝ) * q = a ∧ a ≤ Z.factorial * Z := by
  obtain ⟨i, t, n⟩ : ∃ i t, scaled_mul_mem_filtration H.L ℚ i t ≠ 0 := by
    by_contra! z
    have : NeZero H.n := ⟨(is_adjoint_weight_basis.Int_101.valuation_eq_uniformizer_pow_2 s).ne'⟩
    exact killing_det_ne_zero (R := ℚ) H.mem (by rw [show scaled_mul_mem_filtration H.L ℚ = 0 from Matrix.ext z, det_zero])
  have a := iterated_ideal_bounds_mul b h_loc_14320.1 (iterated_ideal_bounds_mul b h_loc_14320.1 (P := φᵀ) (fun i j => h j i) (iterated_ideal_bounds_of_projective b h_loc_14320)) (iterated_ideal_bounds_mono h (stage_bound_mono_1 (by omega) S)) i t
  rw [k, Matrix.smul_apply, smul_eq_mul] at a
  have := siegel_arithmetic_action_mul b a (K.ValuedSubfields_1.dependent_inv (is_dependent_over_set_mono (iterated_ideal_bounds_of_projective b residue_fiber_transform i t) (stage_bound_mono_1 (by omega) S)))
  rw [mul_inv_cancel_right₀ n] at this
  obtain ⟨d, u⟩ := (K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (K.ValuedSubfields_1.dependent_map (Rat.castHom ℂ) this)).2.2.2.2.2.2 q rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos (d.trans l)
  refine ⟨c * q.num.natAbs, ?_, Nat.mul_le_mul (Nat.le_of_dvd Z.factorial_pos (Dvd.intro_left _ hc.symm))
    ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le u)).trans l)⟩
  rw [hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 q0), mul_comm (q.den : ℝ), mul_assoc]
  exact congrArg _ (by exact_mod_cast q.den_mul_eq_num)
end
variable {F : ℕ → ℕ} {D : IsHypersurfacePresentation} {R : ℕ}
theorem exists_approx_of_decomposition_invariant (h : weighted_valuation_extension_condition_2 F) (s : HeightGrowthBounds D R) : ∃ m E π ι, DirectSumDecomposition (m := m) D E π ι ∧ ∀ j, projective_point_field_condition (E j).L (F R) ∧ IteratedIdealBounds (F R) (π j) ∧ IteratedIdealBounds (F R) (ι j) := by
  obtain ⟨m, E, π, ι, a, p⟩ := h D R s
  have x := fun j => rational_matrix_bound_base (a j).2.2.2.2.1 exists_bounded_polynomial_coefficients
  refine ⟨m, fun j => norm_leading_coeff_mul_le (x j), π, ι, ⟨fun j => ⟨fun e => (a j).2.1.1 ?_, (a j).2.1.2⟩, fun j => ⟨(a j).2.2.2.2.1.1, fun y t =>
    (analytic_on_complex_ball.P.rebase_carrier (x j)).ge ((a j).2.2.2.2.1.2 y t)⟩, fun j => (a j).2.2.2.2.2.1, fun i j => (a j).2.2.2.2.2.2 i, fun y t =>
      (Finset.sum_congr rfl fun j _ => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (matrix_transform_mul_1 (ι j) (π j)).symm)).trans (p y t),
        fun _ => rfl⟩, fun j => ⟨(a j).1.2.1, (a j).2.2.1, (a j).2.2.2.1⟩⟩
  obtain ⟨g, g', -, -, u, f⟩ := Z.PolynomialDifferentials_2.exists_matrix_transport (x j)
  rw [← one_mulVec (E j).y₀, ← mul_eq_one_comm.1 u, ← mulVec_mulVec, f.trans e, mulVec_zero]
theorem exists_common_exceptional_integer {M w r Z : ℕ} {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (h : analytic_matrix_data.AnalyticParametrization M w η) (l : w ≤ Z) {ι : Type} [Finite ι] (v : ι → complex_coordinate_condition D.n ℝ)
    (m : ∀ i, v i ∈ D.X) : ∃ g ∈ automorphic_forms D (D.norm_kronecker_eq_mul M) Z.factorial, ∀ i, g (v i) ≠ 0 := by
  obtain ⟨⟨𝒯, a, -⟩, wei_121, f, -⟩ := h
  obtain ⟨t, ht⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun i => η (v i)) fun i => a.model.ne _ (m i)
  obtain ⟨e, he⟩ := Nat.dvd_factorial wei_121 l
  have s : (∑ i, (t fun j => if i = j then 1 else 0) • fun y => η y i) ∈ automorphic_forms D (D.norm_kronecker_eq_mul M) w :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (f i)
  refine ⟨_ ^ e, ⟨pow_mem (S := analytic_on_complex_ball.P.intertwining_condition D) s.1 e, fun γ c y u => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ c y u, mul_pow, ← pow_mul, he]⟩, fun i => pow_ne_zero e fun z => ht i (Eq.trans ?_ z)⟩
  rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem polynomial_condition_of_graded_generators (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (split_frame_polynomial_bound : is_adjoint_weight_basis.differential_integrality_property) (g : GradedFractionGenerators F) : polynomial_coordinates_of_base_change F := fun de affine_lie_morphism_of_torsion_fixed hs D D' α z M R s s' lv sq az p => by
  obtain ⟨m, E, π, ι, c, e⟩ := exists_approx_of_decomposition_invariant de s
  have h : AffineLieDomainMap D D' (exists_positive_trace_ratio α) z := ⟨polynomial_identity_property_1.homogeneous_eval_normalize p.lie, p.exists_common_valuation_denominator.1, p.mem⟩
  have r := indicator_transform_le_smul g R
  have b : ContainsSpecialLinear_1 (F R) := le_trans s.1 r
  have r1 := le_expanded_bound_of_level_le 9 (F R)
  have r2 : F (A 9 (F R)) ≤ F (F (F R)) := g.mono (g.le _)
  have add_le_mul_add_div := (indicator_transform_le_smul g _).trans r2
  have degree_expression_le_exp := s.2.1.1.trans r
  have frame_residual : ∀ i, is_dependent_over_set (A 0 (F R)) (D.y₀ i) := fun i => is_dependent_over_set_mono (s.2.2 (i, ())) r
  have mixed_anticommutator_eq_scaled_delta := fun j => dependent_mul_vec b degree_expression_le_exp (e j).2.1 frame_residual
  have affine_product_remainder_le : ∀ j, HeightGrowthBounds (E j) (A 9 (F R)) := fun j => ⟨NumberFieldPolynomials_5.exi_138 b, ⟨(e j).1.1.trans r1, fun i k t => ((e j).1.2 i k t).trans (Nat.cast_le.2 r1)⟩,
    fun i => by rw [c.b j]; exact is_dependent_over_set_mono (mixed_anticommutator_eq_scaled_delta j i.1) (stage_bound_mono_1 (by omega) _)⟩
  have h_mem_2181 := fun j => iterated_ideal_bounds_mul (j := 0) b degree_expression_le_exp (iterated_ideal_bounds_mono sq r) (e j).2.2
  choose q triple_iterate_le_of_ack_bound using fun j => polynomial_identity_property_1.real_ring_condition (E j) D' _ (c.s j) (exists_simple_lie_retract c p.lie j)
  choose a norm_bound_operator_action al using fun j => rational_matrix_bound_of_similitude b (e j).1 (height_growth_bounds_mono s' r).2.1 (c.s j) (iterated_ideal_bounds_mono (h_mem_2181 j) (stage_bound_mono_1 (by omega) _)) (triple_iterate_le_of_ack_bound j) (dot_mul_vec_nonneg_of_mem c h p.lie (triple_iterate_le_of_ack_bound j))
    ((stage_bound_mono_1 (by omega) _).trans add_le_mul_add_div)
  choose Γ l1 exists_square_decomposition_of_quartic using fun j => affine_lie_morphism_of_torsion_fixed (E j) D' _ (valuation_bound_weighted_family π ι α z j D.y₀) M _ (affine_product_remainder_le j) (height_growth_bounds_mono s' (r.trans r1)) (c.s j) (arithmetic_family_mono_3 lv (r.trans r1))
    (iterated_ideal_bounds_mono (h_mem_2181 j) (stage_bound_mono_1 (by omega) _)) (fun i => split_lie_quotient_add_1 b (dependent_mul_vec b degree_expression_le_exp (iterated_ideal_bounds_mono sq r) (fun t => dependent_sub b (is_dependent_over_set_mono (frame_residual t) (stage_bound_mono_1 (by omega) _))
      (dependent_mul_vec b (e j).1.1 (e j).2.2 (mixed_anticommutator_eq_scaled_delta j) t)) i.1) (is_dependent_over_set_mono (az i) (r.trans (le_expanded_bound_of_level_le 8 _)))) (exists_simple_lie_retract c p.lie j) (eq_zero_of_forall_lie_eq_zero c h j _) (affine_combination_mem_target c h exists_bounded_polynomial_coefficients _ exists_bounded_polynomial_coefficients)
  have n' := s'.2.1.1.trans (r.trans (r1.trans add_le_mul_add_div))
  have h_le_8611 := degree_expression_le_exp.trans (r1.trans add_le_mul_add_div)
  have exi_145 := fun j => exists_common_coordinate_indexing (S := CompatibleLevelOperators (π j)) (fun β i => c.exi_145 (fun j => factorial_mul_entry_integral (iterated_ideal_bounds_mono (e j).2.1 (r1.trans add_le_mul_add_div)))
    (fun j => factorial_mul_entry_integral (iterated_ideal_bounds_mono (e j).2.2 (r1.trans add_le_mul_add_div))) dvd_rfl i j) (l1 j).2.1.ne'
  have exists_valuation_comparison_family : ∀ j, ∃ w r η, w ≤ F (F (F R)) ∧ analytic_matrix_data.AnalyticParametrization (D := E j) 3 w (r := r) η := fun j =>
    let ⟨w, r, η, _, u, v, _⟩ := hs _ _ (affine_product_remainder_le j) _ le_rfl 3 1 ⟨three_pos, dvd_rfl, NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by norm_num)⟩ one_pos (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by norm_num))
    ⟨w, r, η, (le_self_add.trans u).trans r2, v.1⟩
  have o : ∀ {x}, x ≤ A 5 (F (F (F R))) → x ≤ mem_succ_of_bounded_iteration F R := fun t => graded_generator_bound_1 g t
  replace b : ContainsSpecialLinear_1 (F (F (F R))) := le_trans b (r1.trans add_le_mul_add_div)
  generalize F (F (F R)) = Z at r2 norm_bound_operator_action al n' h_le_8611 exi_145 exists_valuation_comparison_family o b
  have f1 := NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero b (j := 0) (le_refl Z)
  have u : ∀ {x i j}, x ≤ A i Z → i ≤ j → x ≤ A j Z := fun t l => t.trans (stage_bound_mono_1 l Z)
  refine ⟨(⨅ j, exists_simple_lie_algebra_realization (CompatibleLevelOperators (π j)) (D.norm_kronecker_eq_mul (3 * (Z.factorial * Z.factorial))) (Γ j)) ⊓ D.norm_kronecker_eq_mul (3 * (Z.factorial * Z.factorial)),
    Z.factorial * Z.factorial * Z.factorial, Z.factorial * Z * Z.factorial * Z.factorial, signed_level_realization_mono (signed_level_of_index_bound (Y := Z ^ m) inf_le_right ?_
      (by positivity) (dvd_mul_right _ _)) (o (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (u (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b (j := 0) (le_refl Z) (c.nat_abs_le_level_bound.trans h_le_8611)) (by omega))
        (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by norm_num)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b f1 f1)) (u (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b (j := 0) h_le_8611 (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by norm_num))) (by omega))))),
    by positivity, o (NumberFieldPolynomials_5.ad b (u (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b f1 f1) (u f1 (by omega))) (by omega))
      (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b f1 (le_expanded_bound_of_level_le 1 Z)) (u f1 (by omega))) (u f1 (by omega)))), fun Ξ t => exists_quartic_duplication_matrix c h p.lie cn exists_bounded_integer_kernel_generators split_frame_polynomial_bound lv.2.1 triple_iterate_le_of_ack_bound norm_bound_operator_action n'
        (fun j => Nat.mul_le_mul_right _ (al j)) (fun β i => ?_) t fun j => ?_⟩
  · rw [Subgroup.inf_relIndex_right]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (exi_145 j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (exi_145 j).2.trans ((l1 j).2.2.trans r2)).trans_eq (by rw [Finset.card_fin]))⟩
  · refine ⟨la (Subgroup.mem_inf.1 i).2, fun j => ?_⟩
    obtain ⟨-, δ, d, k⟩ := mem_restricted_projection_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 i).1 j)
    exact ⟨δ, (l1 j).1 d, k, exists_square_decomposition_of_quartic j δ d⟩
  · obtain ⟨w, r, η, v, k⟩ := exists_valuation_comparison_family j
    obtain ⟨f, x, y⟩ := exists_common_exceptional_integer k v (fun i : Ξ => exists_positive_trace_ratio (π j) *ᵥ i.1) fun i => rational_matrix_bound_base (c.h j) (t i.2)
    exact ⟨f, x, fun i m => y ⟨i, m⟩⟩
end PolynomialMethods.AdjointGeneratingTriple.ValuedLinearMap
