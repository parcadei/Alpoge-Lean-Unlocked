import P.NatFunctionGrowthCondition_M40368
import P.TendstoOfFlatValuationTransfer_M46635
import P.ExistsKernelVectorOrBoundedMultiplier_M64595
import P.AnalyticPolynomialCompatibility_M55580
import P.ThetaRelationTransfer_M28108
import P.AdjointConjugateBracketCoordinates_M62222
import P.MatrixFieldConditionHolds_M57956

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticMatrix.MatrixOrder_1
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.lie_matrix_subgroup finite_scale_index.lie_matrix_subgroup.Ab finite_scale_index.fib_100.InvariantSubmodule
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono normalized_inverse_data_mul_2 normalized_inverse_sub normalized_inverse_transpose exists_pow_bound trace_transpose_mul_pos_1 block_diagonal_adjoint)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
variable {n : ℕ}
theorem exists_equations_for_rank_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (κ : Type) [Fintype κ] (q : Fintype.card κ ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 2 valuation_filtration_piece, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  have hc := PolynomialMethods.H.map_pow_and_aeval_of_map_mul_right (K := (Fintype.card κ).factorial) le_rfl (Fintype.card κ)
  refine ⟨(Fintype.card κ).factorial + Fintype.card κ, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, map_ring_bifiltration_exp_mul_exp⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, base_change_morphism, h_loc_3617⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact base_change_morphism (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (h_loc_3617 (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert map_ring_bifiltration_exp_mul_exp.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem exists_scale_for_lower_bound_or_sum_decay {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (W K : transform_compatible n ℤ) (q : n ≤ valuation_filtration_piece) (hC : ∀ p : Fin n × Fin n, max ‖W p.1 p.2‖ ‖K p.1 p.2‖ ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece,
    ∀ (τ : Type) (x : τ → transform_compatible n ℤ) (B : ℝ), 2 ≤ B → (∀ i, has_normalized_inverse_data B (x i)) →
    (∀ u : transform_compatible n ℚ, (∀ i, Commute (pairing_condition_of_abs_det_le (x i)) u) → (∀ z, (∀ i, Commute (pairing_condition_of_abs_det_le (x i)) z) → (u * (pairing_condition_of_abs_det_le W * zᵀ * pairing_condition_of_abs_det_le K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : transform_compatible n ℤ), (∀ z, (∀ i, Commute (pairing_condition_of_abs_det_le (x i)) (pairing_condition_of_abs_det_le z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, Isr_100 l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  have q0 : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  replace q := (Fintype.card_fin n).trans_le q
  obtain ⟨c, bracket_quadratic_form_le, hc⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 3) (exists_equations_for_rank_bound (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination (j := 1)) (Fin n × Fin n) (by
    rw [Fintype.card_prod]
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination))
  obtain ⟨c₁, definable_formula_exists_arrays, H⟩ := PolynomialMethods.H.determinant_equations_of_extension (MatrixSubmoduleGeometry.Z.matrix_field_condition_holds_1 (Fin n) valuation_filtration_piece definable_vector_combination q)
  obtain ⟨a, eva_104, ha⟩ : ∃ a ≤ PolynomialMethods.A 2 valuation_filtration_piece, ∀ B : ℝ, 2 ≤ B → 2 * Fintype.card (Fin n) * B ^ 1 ≤ B ^ a := ⟨2 * Fintype.card (Fin n) + 1, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    PolynomialMethods.H.map_pow_and_aeval_of_map_mul_right (by push_cast; exact le_rfl) _⟩
  obtain ⟨k, definable_exists_finite_coefficient_data, hk⟩ : ∃ k ≤ PolynomialMethods.A 5 valuation_filtration_piece, ∀ B : ℝ, 2 ≤ B → Fintype.card (Fin n) * Fintype.card (Fin n) * valuation_filtration_piece * valuation_filtration_piece * B ^ ((a + 2) * c₁) ≤ B ^ k :=
    ⟨Fintype.card (Fin n) * Fintype.card (Fin n) * valuation_filtration_piece * valuation_filtration_piece + (a + 2) * c₁, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    PolynomialMethods.H.map_pow_and_aeval_of_map_mul_right (by push_cast; exact le_rfl) _⟩
  refine ⟨(k + a + 1) * c, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun τ x B hB hx nd => ?_⟩
  have evr_100 := one_le_two.trans hB
  let S : Set (transform_compatible n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, has_normalized_inverse_data (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : has_normalized_inverse_data 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact normalized_inverse_mono (normalized_inverse_sub (normalized_inverse_data_mul_2 this (hx i)) (normalized_inverse_data_mul_2 (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : transform_compatible n ℚ, (∀ s ∈ S, (u * pairing_condition_of_abs_det_le s).trace = 0) ↔ ∀ i, Commute (pairing_condition_of_abs_det_le (x i)) u := fun u => by
    have e : ∀ i a b, (u * pairing_condition_of_abs_det_le (single a b 1 * x i - x i * single a b 1)).trace = (pairing_condition_of_abs_det_le (x i) * u - u * pairing_condition_of_abs_det_le (x i)) b a := fun i a b => by
      rw [← commute_of_fixed_weight, pairing_condition_of_abs_det_le, Matrix.map_sub _ Int.cast_sub, ← pairing_condition_of_abs_det_le, ← pairing_condition_of_abs_det_le, coordinate_map_mul_vec, coordinate_map_mul_vec, show pairing_condition_of_abs_det_le (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have cont_diff_at_smul_fderiv_apply := (H (Submodule.span ℚ (pairing_condition_of_abs_det_le '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, dot_product_singleton_words⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (pairing_condition_of_abs_det_le (x i)) (pairing_condition_of_abs_det_le z)) ∧ has_normalized_inverse_data ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ evr_100 (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ evr_100 (by omega))
    · exact (normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (fun i j => (le_max_left _ _).trans (hC (i, j))) (normalized_inverse_transpose (normalized_inverse_mono h (MatrixSubmoduleGeometry.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ evr_100 (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * pairing_condition_of_abs_det_le s).trace = 0 := fun s m => (trace_mul_eq_dot_product _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : transform_compatible n ℚ, (of (Function.curry u) * (pairing_condition_of_abs_det_le W * zᵀ * pairing_condition_of_abs_det_le K)).trace = ((pairing_condition_of_abs_det_le K * of (Function.curry u) * pairing_condition_of_abs_det_le W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (MatrixSubmoduleGeometry.Z.trace_mul_eq_zero_of_mem_span ?_ (cont_diff_at_smul_fderiv_apply fun y hy => MatrixSubmoduleGeometry.Z.trace_mul_eq_zero_of_mem_span (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => dot_product_singleton_words l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← trace_mul_eq_dot_product]
  · exact commute_of_fixed_weight w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _
theorem exists_bounded_arithmetic_constant (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) {D : IsHypersurfacePresentation} {R : ℕ} (z : PolynomialMethods.H.ReductionBounds D R) : ∃ c ≤ PolynomialMethods.A 15 R, ArithmeticAlgebra.R.finite_index_family_12 D c := by
  obtain ⟨c, q, hc⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 15) (exists_scale_for_lower_bound_or_sum_decay (PolynomialMethods.NumberFieldPolynomials_5.exi_138 z.exi_138 (j := 6)) (scaled_mul_mem_filtration D.L ℤ).adjugate (scaled_mul_mem_filtration D.L ℤ) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound z.sz.1) fun p =>
    max_le (le_trans (show |(((scaled_mul_mem_filtration D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| ≤ |(((scaled_mul_mem_filtration D.L ℤ).det * (scaled_mul_mem_filtration D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| by
      rw [Int.cast_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by
        exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem))))) ((PolynomialMethods.H.G.adjoint_conjugate_bracket_coordinates z).w _ _))
      ((PolynomialMethods.H.G.adjoint_conjugate_bracket_coordinates z).2.1 _ _))
  refine ⟨c, q, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := lie_compatible_of_range o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ derivation_residue_set (directional_valuation_bounds x) ⊓ D.pp y ≤ derivation_residue_set V ∧ ∀ U', D.Sub U' → derivation_residue_set (directional_valuation_bounds x) ⊓ D.pp y ≤ derivation_residue_set U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ derivation_residue_set (directional_valuation_bounds x) ⊓ D.pp y ≤ derivation_residue_set U'}, sub_closed_under_infimum fun _ => And.left, fun x a => mem_residue_set_sinf.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.ultrafilter_bounded V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ derivation_residue_set V, a ∈ auxiliary_quartic_bounds x := fun a m => mem_derivation_residue_iff.1 (derivation_residue_set_le_iff.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨mem_derivation_residue_iff.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (count_le_succ_height_mul_pi D V y t.1).1
  obtain ⟨p, hp⟩ := exists_homogeneous_metric_data_1 d
  have δ0 : ((scaled_mul_mem_filtration D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem)
  have hlo_145 : ∀ u z : transform_compatible D.n ℝ, (u * (etale_solution_span_pow (scaled_mul_mem_filtration D.L ℤ).adjugate * zᵀ * etale_solution_span_pow (scaled_mul_mem_filtration D.L ℤ))).trace =
      (scaled_mul_mem_filtration D.L ℤ).det * block_diagonal_adjoint (scaled_mul_mem_filtration D.L ℝ)⁻¹ (scaled_mul_mem_filtration D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (etale_solution_span_pow (scaled_mul_mem_filtration D.L ℤ).adjugate) det_is_unit_1, show etale_solution_span_pow _ * scaled_mul_mem_filtration D.L ℝ = _ from (homogeneous_eval_mul _ (scaled_mul_mem_filtration D.L ℤ)).symm,
      adjugate_mul, show etale_solution_span_pow (_ • 1) = _ • etale_solution_span_pow 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, solution_span_one, SiegelGeometry.weighted_degree_sequence_condition.G.block_diagonal_adjoint_apply_1]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have assemble_modular_levels : exists_positive_trace_ratio (adjoint_rationality_of_fixed_field D (pairing_condition_of_abs_det_le p * (scaled_mul_mem_filtration D.L ℚ)⁻¹) (pairing_condition_of_abs_det_le v)) = adjoint_rationality_of_fixed_field D (etale_solution_span_pow p * (scaled_mul_mem_filtration D.L ℝ)⁻¹) (etale_solution_span_pow v) := by
    rw [inv_eq_left_inv (show exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ)⁻¹ * scaled_mul_mem_filtration D.L ℝ = 1 by
      rw [show scaled_mul_mem_filtration D.L ℝ = exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) from (representation_cast_eq (scaled_mul_mem_filtration D.L ℤ)).symm, ← matrix_transform_mul_1, triple_iterate_le_of_ack_bound, trace_ratio_one]), ← representation_cast_eq, ← representation_cast_eq, ← matrix_transform_mul_1]
    exact map_adjoint_coordinates (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, dot_product_singleton_words⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := intertwiner_mul_self (local_approximation_bound.mem_homogeneous_system o.1).1
    have f := gram_form_eq_quadratic_of_sum (δ := 1) ((nonsing_inv_mul _ det_is_unit_1).trans (one_smul _ _).symm) o.1 (exists_positive_trace_ratio u) (exists_positive_trace_ratio u)
    have q := commute_conjugate k (fun i => sandwich_mem_real_span o.1 st (mem_generated_submodule ⟨i, rfl⟩)) (commutes_of_sequence_commutes a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (trace_transpose_mul_pos_1 (local_approximation_bound.matrix_pos_def_of_mem o.1).inv (local_approximation_bound.matrix_pos_def_of_mem o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((hlo_145 _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (commute_map_rational_linear q ψ))))
    rw [← transpose_map, ← map_rational_matrix_mul, ← map_mul_rational_matrix_1, ← map_rational_matrix_mul, representation_cast_eq, representation_cast_eq]
    exact map_sum ψ _ _
  generalize hC : adjoint_rationality_of_fixed_field D (pairing_condition_of_abs_det_le p * (scaled_mul_mem_filtration D.L ℚ)⁻¹) (pairing_condition_of_abs_det_le v) = C at assemble_modular_levels
  obtain ⟨r, w, e⟩ := coordinate_neighborhood.exists_primitive_residue_multiple fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (localized_indicator_weight_sub_eq hp t.1 (assemble_modular_levels.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have weighted_idempotent_presentation : pairing_condition_of_abs_det_le (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, weighted_idempotent_presentation.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((dot_product_singleton_words l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => relative_derivation_commutator (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← trace_real_matrix_of_int, show SiegelGeometry.real_matrix_of_int _ = _ from homogeneous_eval_mul _ _, homogeneous_eval_mul, homogeneous_eval_mul, show etale_solution_span_pow zᵀ = (etale_solution_span_pow z)ᵀ from rfl, hlo_145, ← representation_cast_eq (of _), weighted_idempotent_presentation,
    show exists_positive_trace_ratio (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • exists_positive_trace_ratio C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, assemble_modular_levels,
    ske_100 hp fun a m => h5 a m _ (representation_cast_eq z ▸ commutes_of_sequence_commutes q), smul_zero, mul_zero, Int.cast_zero]
end ArithmeticMatrix.MatrixOrder_1
namespace finite_scale_index.lie_matrix_subgroup.LocalArithmetic
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.lie_matrix_subgroup.Ab
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat derivation_residue_set_mono_1)
open finite_scale_index.fib_100 (transcendental_div_of_algebraic_independent)
open finite_scale_index.fib_100.bounded_integral_flat_relation (mem_centralizer_bot_iff adjoint_int_cast)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono bounded_one)
open ArithmeticMatrix (hypersurface_transform_relation)
def hypersurface_chart (D : IsHypersurfacePresentation) := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : commuting_primes_common_multiple_bound => h D
def presentation_norm_1 (D : IsHypersurfacePresentation) := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : F.CanonicalHeights_1 ∧ polynomial_relation_condition_16 ∧ ArithmeticMatrix.finite_place_condition_10 => level_hom_comparison h.1 h.2.1 h.2.2 D
def presentation_radius (D : IsHypersurfacePresentation) := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : F.polynomial_continuity_condition_17 ∧ F.lie_normalizer_reduction_2 ∧ minimal_prime_count_and_generator_bounds => homogeneous_metric_of_coordinates h.1 h.2.1 h.2.2 D
variable {D : IsHypersurfacePresentation} {c c₁ c₂ : ℕ}
theorem absolute_value_bound_of_combined_constants (lv : F.CanonicalHeights_1) (frobenius_semilinear_generation : PolynomialMethods.H.polynomial_relation_witness_predicate D c₁) (cg : ArithmeticAlgebra.R.finite_index_family_12 D c₂) : presentation_norm_1 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  refine fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh h_loc_730 hn hp st exists_uniform_adjoint_residual_bound eval_eq_zero_of_aeval_eq_zero_of_indep ne => ?_
  obtain ⟨b, n, w, -, hw, -, sp⟩ := frobenius_semilinear_generation H σ σ' A y B hB hy sh h_loc_730
  obtain ⟨sub, e⟩ := is_transcendence_basis_sum_elim hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (translated_subobject_le hB _)) (fun i => normalized_inverse_mono (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (siegel_lattice_integrality lv F hs exists_uniform_adjoint_residual_bound st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => exists_field_containing_roots (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (mem_generated_submodule (sub ⟨i, rfl⟩))⟩)) eval_eq_zero_of_aeval_eq_zero_of_indep ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem composite_complexity_bound (lv : F.CanonicalHeights_1) (eq : analytic_differential_hypothesis_2) (un : siegel_family_polynomial_condition) (rr : presentation_norm_1 D c) : hypersurface_chart D c := by
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh not_countable_image_ball => ⟨fun h_loc_730 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := conjugate_mem_matrix_span (ρ := ρ) gen
    have exists_subst_hom_preserving_constant : Stab (DomainScaleBound b b) (integral_transformation_set ρ A) := map_span_mem_of_generators _ _ (matrix_submodule_induction
      (by rw [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => conjugate_mem_real_lattice_span lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := (rr G _ ρ 𝒯 F s hs _ _ (exists_field_endomorphism_of_stable_prime ρ A) 1 B U N v (s true - s false) hB (normalized_inverse_mono bounded_one (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_loc_730 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => domain_scale_sub_add _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (exists_subst_hom_preserving_constant y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (mem_generated_submodule mem_indicator_witnesses)
        rwa [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, ← ad_sub_1, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, ad_mul_vec_self_1, sub_zero] at k)).symm).resolve_left not_countable_image_ball
    exact ⟨w, m, m0, m1, dot_product_singleton_words, fun l q hl => ad_cube_apply_eq_ad_apply l q (commutator_is_relative_derivation_1 hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : PositiveTraceInvolution (ρ false) (ρ false) (exists_indicator_witnesses (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => indicator_witness_conjugation (top γ)
    have exists_alg_equiv_of_fixed_values : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have is_semisimple_ad_of_commuting : Stab (DomainScaleBound (s false) (s false)) (exists_indicator_witnesses (ρ false) (ρ false) A (ρ false T).1.1) := map_span_mem_of_generators _ _ fun z hz => by
      obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := F.split
      rw [← domain_scale_sub_add _ _ Z Z]
      refine add_mem (determinant_product_equations_of_fintype _ st s hs _ (mem_generated_submodule hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := adjoint_action_conjugation lv (ρ false (γ * T * γ⁻¹)) Z
      rw [map_zeta_ratio_inv_action] at this
      simp only [exists_alg_equiv_of_fixed_values]
      rw [domain_scale_eq_ad_sub, congrArg (· * etale_solution_span_pow _) this, mul_assoc, res_100, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - arithmeticAction_1 (ρ false T).1 (s false)) hB hT sh sh hn hp is_semisimple_ad_of_commuting st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left not_countable_image_ball).imp fun w ⟨m, m0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ =>
        ⟨m, m0, m1, dot_product_singleton_words, fun l q hl => ad_cube_apply_eq_ad_apply l q ?_⟩
    · have m' : Commute (etale_solution_span_pow (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ exists_field_of_contains_special_linear z from h _ (mem_generated_submodule mem_indicator_witnesses))
      have := (h _ (is_semisimple_ad_of_commuting _ (mem_generated_submodule mem_indicator_witnesses))).mul_left m'
      rw [domain_scale_eq_ad_sub, sub_mul, mul_assoc (ad D.L ℝ _), m768693, mul_one, ← adjoint_action_conjugation lv, ← ad_sub_1] at this
      exact this
    · rw [mulVec_sub, ad_mul_vec_self_1, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (local_approximation_bound.aeval_mem_valuation_subring_2 (algebraic_adjoin_of_dimension_gap lv _) hn.1)).1 k
      have exists_uniform_valuation_bound_of_is_algebraic : ∀ k : ℕ, s false = arithmeticAction_1 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (local_approximation_bound.one_matrix_action _).symm
        | succ k ih => rw [pow_succ, local_approximation_bound.matrix_mul_action_eq_comp_apply, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (exists_uniform_valuation_bound_of_is_algebraic k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [exists_alg_equiv_of_fixed_values] using hl γ
theorem absolute_value_bound_of_matrix_norm (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (eval_eq_zero_of_mapped_theta_vanishing : PolynomialMethods.H.G.presentation_norm D c) : presentation_radius D (2 * c) := by
  refine fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, mul_106, ne, shifted_commutator_sandwich_eq_zero, scaled_product_le_scaled_sq, exists_spanning_field_generators, z⟩ ha' hd hN hn => ?_
  have ana_103 : ∀ {U y}, D.lie_subspace_compatible U y → D.SmallRangeSequence (transcendental_div_of_algebraic_independent D U U) y := fun o => ⟨o.1, self_product_subspace, mem_derivation_residue_iff_ad_stable.2 o.2.2⟩
  have pf := ((lie_normalizer_reduction_1 D V _).2 mul_106).2.1
  have m1 : V ≤ D.subobject_of_weighted_submodule (s false) := mul_106.2 _ (small_range_sequence_of_det hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    mem_derivation_residue_iff_ad_stable.2 ((domain_scale_zero_iff_ad_stable p (lie_compatible_of_small_range ha.1) _).1 (z a m))).trans (paired_bounds_of_parity_reduction ha.1 ha.2))
  have o' := lie_compatible_of_small_range ha'.1
  have m0 := (((polynomial_continuity_2 D U' _ o').2.1 _ (lie_compatible_of_small_range (ana_103 o')) fun _ m => ⟨m.1, derivation_residue_set_mono_1 (fun a q => mem_centralizer_bot_iff.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (paired_bounds_of_parity_reduction ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (ana_103 hn).2.2 (ana_103 o').2.2⟩
  have dot_product_singleton_words : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have ad_cube_apply_eq_ad_apply : D.subobject_of_weighted_submodule (τ false) ≤ transcendental_div_of_algebraic_independent D W W := sInf_le (ana_103 (exists_spanning_field_generators τ hτ)).2
  obtain ⟨M, n1, power_growth_estimate_of_le_pow⟩ := eval_eq_zero_of_mapped_theta_vanishing U' V _ N' hn mul_106.1 dot_product_singleton_words (fun z q => ad_mem_of_subspace_descent pf le_rfl fun a h => invariant_domain_sequence_criterion mul_106 (exists_spanning_field_generators s hs) shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq
    (ad_mem_of_subspace_descent pf shifted_commutator_sandwich_eq_zero (fun a h => ad_cube_apply_eq_ad_apply (ha'.2 z q a (dot_product_singleton_words h))) a h)) pf hd
  refine ⟨V, M, ne, mul_106, m1, power_growth_estimate_of_le_pow, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end finite_scale_index.lie_matrix_subgroup.LocalArithmetic
namespace finite_scale_index.lie_matrix_subgroup.LocalArithmetic
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric finite_scale_index.lie_matrix_subgroup.Int_100
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100 exists_uniform_exponential_scale)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition.G (fraction_field_image_mono_2 two_le_exp_of_two_le)
open ArithmeticMatrix (hypersurface_transform_relation)
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
def presentation_level_bound (D : IsHypersurfacePresentation) (c₀ : ℕ) := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : F.polynomial_continuity_condition_17 ∧ F.lie_normalizer_reduction_2 ∧ minimal_prime_count_and_generator_bounds ∧ analytic_differential_hypothesis_2 ∧ even_theta_parameter_criterion ∧ prime_power_residue_ring ∧ polynomial_relation_condition_16 ∧ commuting_primes_common_multiple_bound ∧ uniform_transform_bound_3 =>
  tendsto_of_flat_valuation_transfer h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 D c₀
variable {D : IsHypersurfacePresentation} {c₀ c₁ c₂ c₃ c₄ h_loc_8047 c1 c2 : ℕ}
theorem real_embedding_parameter_bound (pro_100 : even_theta_parameter_criterion) (valuation_aeval_eq_one_map : PolynomialMethods.H.finite_index_type D c₁) (prime_condition_of_height_bounds : hypersurface_chart D c₂) (fin : hypersurface_complexity_bound D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : presentation_radius D c₄) (adjoin_image_eq_top_of_base_change : PolynomialMethods.H.finite_index_family_15 D c₀ h_loc_8047) : presentation_level_bound D c₀ (c₃ + (h_loc_8047 + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp cont_diff_at_smul_fderiv_apply => ?_
  have G := P.g_of_lefschetz_and_symmetric_operators pro_100
  have hY := P.two
  have ms := point_section_mem_span (R := R) P.local_orbit_comparison.1 hs
  have not_countable_image_ball : ¬ ValuationPullbackBounds (exists_prime_support_log_norm_le R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := adjoin_image_eq_top_of_base_change g R Γ _ A a Y G hb
    refine cont_diff_at_smul_fderiv_apply (projective_point_field_condition_mono_1 ?_ (en _ _ (hY.trans (translated_subobject_le hY h_loc_8047)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_loc_8047.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := two_le_exp_of_two_le hY
  have l1 := translated_subobject_le e0 c₁
  have exists_square_decomposition_of_quartic := l1.trans (translated_subobject_le (e0.trans l1) c₁)
  have exi_119 := exists_square_decomposition_of_quartic.trans (translated_subobject_le (e0.trans exists_square_decomposition_of_quartic) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((valuation_aeval_eq_one_map y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have norm_sq_mul_pow_le_sum_of_squares := fun j (γ : D.norm_kronecker_eq_mul 3) q n => ((sz _ (m0 j) _ (matrix_action_mem_of_maps_le γ (m0 j)) q _ exists_square_decomposition_of_quartic n).2 _ γ.2 rfl).imp (representation_row_bound · (up exists_square_decomposition_of_quartic))
    (representation_row_bound · (up exists_square_decomposition_of_quartic))
  have s0 : HomogeneousMonomialCircuit (commute_or_bounded_common_multiple R Γ false) A _ := fun γ m => norm_sq_mul_pow_le_sum_of_squares false _ (P.eq γ m false) (hb.trans exists_square_decomposition_of_quartic)
  obtain ⟨r1, r2⟩ := prime_condition_of_height_bounds Γ _ _ A _ G.pro_100 G.gen (e0.trans exi_119) _ ms U N v (L.lie_compatible_of_small_range ha.1) hp s0 not_countable_image_ball
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_loc_8047 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b combine_algebra_blocks q ne => ?_, fun T q ne => ?_⟩
  · have s1 : HomogeneousMonomialCircuit (commute_or_bounded_common_multiple R Γ true) A _ := fun γ m => norm_sq_mul_pow_le_sum_of_squares true _ (P.eq γ m true) ((sz _ (combine_algebra_blocks.2 true) _ (m0 true) (is_symm_smul_single_zero (q true)) _ l1
      ((sz _ (m0 false) _ (combine_algebra_blocks.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := r1 s1 ⟨b, combine_algebra_blocks⟩ ne
    refine uniform_polynomial_criterion_mono_1 w (fun l p k => action_trivial_of_fixes_torsion (G := Γ) com_109 _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection l p) fun u z v' => fraction_field_image_mono_2 (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.pro_100.four true) (G.pro_100.four false) hY (e0.trans exi_119) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans exi_119)) s1 s0 shifted_commutator_sandwich_eq_zero mul_106)
    obtain rfl : pow_100 l u = v' := by simpa using a 1
    exact a
  · have derivation_pairing := (norm_sq_mul_pow_le_sum_of_squares false _ q (hb.trans exists_square_decomposition_of_quartic)).1
    obtain ⟨u, m, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := r2 T derivation_pairing ne
    exact uniform_polynomial_criterion_mono_1 w (fun l p k => action_trivial_of_fixes_torsion (G := Γ) com_109 _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection l p) fun u z => fraction_field_image_mono_2 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.pro_100.four false) (G.pro_100.four false) hY (e0.trans exi_119) derivation_pairing s0 s0 shifted_commutator_sandwich_eq_zero mul_106)
theorem bounded_index_family_of_presentation_level_bound (lv : F.CanonicalHeights_1) (h1 : hypersurface_polynomial_family D c₀ c1) (h2 : presentation_level_bound D c₀ c2) (d : Type) [Fintype d] : ArithmeticAlgebra.R.bounded_index_family D c₀ d ((c1 + 2) * c2 + 5) := by
  refine fun g R e _ X h S Γ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 => ?_
  obtain ⟨r, y, n, β, eve_101, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7
  refine ⟨r, y, n, β, eve_101, T, hP, fun s hs U N v K κ evr_100 blm_100 => or_iff_not_imp_left.2 fun eval2_smul_of_is_homogeneous => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have polynomial_condition_6 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ polynomial_condition_6 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ polynomial_condition_6 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.aeval_preserves_congruence fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (arithmetic_image_analytic_locus α evr_100)
    (Ab.homogeneous_metric_conjugate (algebraic_adjoin_of_dimension_gap α) blm_100) fun k => eval2_smul_of_is_homogeneous (projective_point_field_condition_mono_1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (inverse_action_action α.1 (R.pt false s.2.1) ▸ projective_field_condition_action α⁻¹ k))
  have antilinear_part_eq : ∀ i z, arithmeticAction_1 (α * (κ i)⁻¹).1 (arithmeticAction_1 (κ i).1 z) = arithmeticAction_1 α.1 z := fun i z => (matrix_mul_action_eq_comp_apply _ _ _).trans (congrArg _ (inverse_action_action _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, uniform_polynomial_criterion ((X ^ c1 + K) ^ c2) fun l => (∃ b, TwoPointTestFunction D (fun u => R.pt false (β i u).1) b ∧
      TwoPointTestFunction D (fun u => R.pt true (β i u).1) (arithmeticAction_1 (κ i).1 b)) → R.pt true s.2.1 ≠ arithmeticAction_1 (κ i).1 (R.pt false s.2.1) →
      TorsionActionCompatibility {w | hypersurface_transform_relation D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', IsFractionFieldImage K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (pow_100 l w) v' (κ i) (T i) γ true := fun i => by
    refine uniform_polynomial_criterion.projective_point_condition_mono p0 fun ⟨b, l1, exists_square_decomposition_of_quartic⟩ => uniform_polynomial_criterion.projective_point_condition_mono p0 fun ne => uniform_polynomial_criterion.mono le_rfl (fun l => torsion_action_compatibility_conjugate α fun w k v' => ?_)
      ((H i).1 (arithmeticAction_1 α.1 b) ?_ ?_ fun z => ne ?_)
    · refine fraction_field_image_mono_2 (fun γ q => ?_) cc (k (pow_100 l (α * (κ i)⁻¹).1.1 * v' * pow_100 l (α * (κ i)⁻¹).1⁻¹.1))
      have := conjugate_power_bound l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have matrix_reduction_of_auxiliary_bounds : ∀ γ : D.norm_kronecker_eq_mul 3, Continuous (arithmeticAction_1 γ.1) := fun γ => (L.exists_congruent_lift_of_small_coordinates ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => arithmeticAction_1 (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.exists_integral_commutator_expansion i).2 (t * I) (by simpa [matrix_point_compatibility] using ht), rfl⟩), fun _ => matrix_action_mem_of_maps_le α l1.1⟩
      cases j
      · exact ((matrix_reduction_of_auxiliary_bounds α).tendsto _).comp l1.2
      · have := ((matrix_reduction_of_auxiliary_bounds (α * (κ i)⁻¹)).tendsto _).comp exists_square_decomposition_of_quartic.2
        rw [antilinear_part_eq] at this
        exact this
    · rintro (_ | _)
      · exact arithmetic_action_preserves_equiv_1 α ((hE i false).2 b l1)
      · have := arithmetic_action_preserves_equiv_1 (α * (κ i)⁻¹) ((hE i true).2 _ exists_square_decomposition_of_quartic)
        rw [antilinear_part_eq] at this
        exact this
    · exact (inverse_action_action (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (antilinear_part_eq i _).symm)).trans (inverse_action_action _ _))
  have A2 : ∀ i, uniform_polynomial_criterion ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → TorsionActionCompatibility {w | hypersurface_transform_relation D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', IsFractionFieldImage K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (pow_100 l w) v' (κ i) (T i) γ false := fun i => by
    refine uniform_polynomial_criterion.projective_point_condition_mono p0 fun ne => uniform_polynomial_criterion.mono le_rfl (fun l => torsion_action_compatibility_conjugate α fun w k _ => fraction_field_image_mono_2 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (conjugate_action_intertwines α _ _)).mpr (arithmetic_action_preserves_equiv_1 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := conjugate_power_bound l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← reduce_matrix_mul_1 l α.1.1, ← reduce_matrix_mul_1 l (α.1.1 * w)] at this
    exact this
  refine uniform_polynomial_criterion_mono_1 ?_ (fun l p k => ?_) (uniform_polynomial_criterion_restrict (n + n) (exists_uniform_exponential_scale _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ polynomial_condition_6 three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have spe_100 := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) polynomial_condition_6))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := projection_of_general_position (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => torsion_action_imp fun a => torsion_action_imp ((k.2 i).1 a), fun i => torsion_action_imp (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩
theorem height_bound_of_nondegenerate_trace (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (differential_extension_condition_holds : holds_after_finite_extension.differential_extension_condition_2) (bp : SiegelGeometry.weighted_degree_sequence_condition.two_point_test_equivalence_bound) (two : SiegelGeometry.weighted_degree_sequence_condition.polynomial_elimination_condition_3) (ind : SiegelGeometry.weighted_degree_sequence_condition.analytic_differentiability_condition_3)
    (pro_100 : even_theta_parameter_criterion) (g1 : PolynomialMethods.H.extend_with_witnesses) : ArithmeticAlgebra.R.nat_function_growth_condition_3 := fun D R c₀ d _ z analytic_at_of_local_condition => by
  have definable_vector_combination := z.exi_138
  obtain ⟨⟨_, l1, eq⟩, ⟨_, exists_square_decomposition_of_quartic, frobenius_semilinear_generation⟩, ⟨_, exi_119, gp⟩, -, -, ⟨_, height_succ_le_pow_two, ch⟩, _, base_le_threshold, adjoin_image_eq_top_of_base_change⟩ := g1 D R c₀ z analytic_at_of_local_condition
  obtain ⟨_, exists_affine_fourth_power_repr, cg⟩ := ArithmeticMatrix.MatrixOrder_1.exists_bounded_arithmetic_constant count_le_succ_height_mul_pi z
  obtain ⟨_, h_loc_10482, bp⟩ := PolynomialMethods.H.determinant_equations_of_extension (bp R definable_vector_combination)
  obtain ⟨_, polynomial_matrix_data_5, two⟩ := PolynomialMethods.H.determinant_equations_of_extension (two R definable_vector_combination)
  obtain ⟨_, lie_compatible_arithmetic_action, us⟩ := z.us
  have h_loc_22444 := PolynomialMethods.NumberFieldPolynomials_5.abs_det_le_of_expression_bound definable_vector_combination z.sz
  have h_le_3310 := z.sz.1
  refine ⟨_, ?_, bounded_index_family_of_presentation_level_bound lv (differential_extension_of_residue_data differential_extension_condition_holds ind bp (polynomial_bound_of_filtration_integrability two) ch (polynomial_property_of_finite_data us) (scaled_polynomial_bound_of_finite_data us) (exists_uniform_polynomial_exponent_1 _ _ _))
    (real_embedding_parameter_bound pro_100 eq (composite_complexity_bound lv valuation_aeval_eq_one_map finite_matrix_of_differential_bound (absolute_value_bound_of_combined_constants lv frobenius_semilinear_generation cg)) (exists_uniform_group_bound frobenius_semilinear_generation gp) (absolute_value_bound_of_matrix_norm polynomial_continuity_2 lie_normalizer_reduction_1 (CoefficientSpace.matrix_norm_bound_of_determinant D)) adjoin_image_eq_top_of_base_change) d⟩
  clear eq frobenius_semilinear_generation gp cg ch adjoin_image_eq_top_of_base_change bp two us
  exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
end finite_scale_index.lie_matrix_subgroup.LocalArithmetic
