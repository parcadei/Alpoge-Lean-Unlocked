import P.GradedFractionGenerators_M58596
import P.LieNormBound_M15518
import P.HypersurfaceAnalyticMatrixCondition_M88707
import P.PairingRadicalEqZero_M95035
import P.NormalizerReductionOfContinuity_M06093

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.MatrixNorm_1
open Matrix finite_scale_index.L
variable {D : IsHypersurfacePresentation} {x y z : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {a : complex_coordinate_condition D.n ℚ}
theorem killing_pairing_vanishes_on_residues (d : D.aev_100 U = U) : ∀ a ∈ derivation_residue_set U, ∀ z ∈ derivation_residue_set (D.exists_common_valuation_denominator U), killing_pairing_ne_zero D a z = 0 := fun a m z c => by
  refine (toBilin'_apply' _ _ _).symm.trans ((mul_vec_mem_of_generators (W := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℝ) a))).2 (fun w k =>
    (toBilin'_apply' _ _ _).trans ((scaled_pairing_comm _ _).trans (real_pairing_zero_of_rat_pairing_zero (fun x hx => ?_) a m))) c)
  have : D.aev_100 U ≤ LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℚ) w) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, u', -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [← neg_eq_zero, ← ad_skew_adjoint, mem_matrix_centralizer_iff.1 k u hu, zero_dotProduct])
  exact (toBilin'_apply' _ _ _).symm.trans (this (d.ge hx))
theorem ad_kernel_is_subalgebra (a : complex_coordinate_condition D.n ℚ) : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun x m x' m' => by
  rw [LinearMap.mem_ker, mulVecLin_apply] at m m' ⊢
  rw [exists_section_derivative_matrix, m, m', ad_zero_2, zero_mulVec, mulVec_zero, add_zero]
theorem mem_ad_kernel_of_centralizes (h : centralizes_rational_vector D y a) : y ∈ derivation_residue_set (LinearMap.ker (ad D.L ℚ a).mulVecLin) := mem_real_span_of_rational_duals.2 fun φ => by
  rw [LinearMap.mem_ker, mulVecLin_apply, ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, show ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0 from h, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem mem_centralizer_of_le_ad_kernel (h : U ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin) : a ∈ D.exists_common_valuation_denominator U := mem_matrix_centralizer_iff.2 fun x m => by
  rw [ad_mul_vec_eq_neg_swap, show ad D.L ℚ a *ᵥ x = 0 from h m, neg_zero]
theorem centralizer_eq_zero_of_nonneg_killing (h : y ∈ D.X) (e : ad D.L ℝ y *ᵥ z = 0) (p : 0 ≤ killing_pairing_ne_zero D z z) : z = 0 := by_contra fun d => by
  have := quadratic_form_neg h d
  rw [e, mulVec_zero, smul_zero, add_zero] at this
  exact this.not_ge p
theorem perfect_field_map_eq_zero_imp (h : cartier_operator_of_perfect_field a = 0) : a = 0 := funext fun i => Rat.cast_eq_zero.1 (congrFun h i)
theorem normalizer_eq_top_iff_1 (h : y ∈ D.X) : D.lie_subspace_compatible ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
theorem weighted_monomial_mem : tagged_matrix_inverse_separation_condition := fun D => by
  have count_le_succ_height_mul_pi := lie_trace_nondegeneracy_of_extension lie_norm_bound lie_matrix_norm_bound hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2
  have lie_normalizer_reduction_1 := normalizer_reduction_of_continuity lie_norm_bound lie_matrix_norm_bound count_le_succ_height_mul_pi (polynomial_continuity_of_lie_extension lie_norm_bound lie_matrix_norm_bound hypersurface_analytic_matrix_condition)
  refine ⟨?_, fun y h => ⟨fun a => ⟨fun k => mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span k) y (small_range_sequence_of_det h).2.2, fun k =>
    mem_centralizer_of_le_ad_kernel (sInf_le ⟨ad_kernel_is_subalgebra a, mem_ad_kernel_of_centralizes k⟩)⟩, fun _ => centralizer_eq_zero_of_nonneg_killing h, fun _ => killing_pairing_vanishes_on_residues⟩⟩
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨U, -, t0, wei_121⟩ := (lie_normalizer_reduction_1 D ⊤ D.y₀).1 (normalizer_eq_top_iff_1 frame_residual)
  have w : ∀ y ∈ D.X, y ∈ D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ := fun y m => wei_121 ▸ ⟨m, mem_derivation_residue_set_top⟩
  obtain ⟨tt, matrix_relation_complexity_bound, -⟩ := (lie_normalizer_reduction_1 D U _).2 t0
  have galois_valuation_estimate : ∀ y V, D.lie_subspace_compatible V y → (∀ x ∈ D.X, x - y ∈ derivation_residue_set V) → D.pp y ≤ derivation_residue_set V := fun y V v k b p => by
    obtain ⟨x, -, a, e⟩ := exists_nearby_lie_point lie_norm_bound lie_matrix_norm_bound hypersurface_analytic_matrix_condition v.1 Filter.univ_mem p
    exact (e _ (lie_sub_of_sub v.2.1) (ad_mem_of_mem_derivation_residue v.2.2)).1 (k x a)
  have monomial_unit : ∀ y ∈ D.X, ∀ v, ad D.L ℝ y *ᵥ v ∈ derivation_residue_set U := fun y m v => galois_valuation_estimate y U (tt y (w y m)).1 (fun x a => by
    simpa using sub_mem (w x a).2 (w y m).2) ⟨v, rfl⟩
  have self_adjoint_projection_unit : ∀ y ∈ D.X, y ∈ derivation_residue_set U := fun y m => by
    obtain ⟨a, ha, c⟩ := (count_le_succ_height_mul_pi D U y (tt y (w y m)).1).2.2.1
    have z : ad D.L ℝ (y - a) * ad D.L ℝ y = 0 := exists_endomorphism_of_transcendence_basis fun u v => by
      rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mem_centralizer_iff_ad_mul_vec_eq_zero.1 c _ (monomial_unit y m v), neg_zero, zero_mulVec]
    have e := ad_mul_vec_self_1 (L := D.L) (y - a)
    rw [ad_sub_1, sub_mulVec, mem_centralizer_iff_ad_mul_vec_eq_zero.1 c a ha, sub_zero] at e
    rwa [sub_eq_zero.1 (centralizer_eq_zero_of_nonneg_killing m e (by
      rw [killing_pairing_ne_zero, sub_dotProduct, show a ⬝ᵥ _ = 0 from killing_pairing_vanishes_on_residues matrix_relation_complexity_bound a ha _ c, scaled_pairing_comm, dot_killing_mul_vec_eq_trace_2, z, trace_zero, sub_zero]))]
  have h_loc_11205 : ∀ a, a ∈ D.exists_common_valuation_denominator U ↔ ∀ x ∈ D.X, centralizes_rational_vector D x a := fun a => ⟨fun k x m => mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span k) x (self_adjoint_projection_unit x m), fun k =>
    mem_centralizer_of_le_ad_kernel (t0.2 _ (ad_kernel_is_subalgebra a) (inf_le_right.trans (galois_valuation_estimate _ _ (lie_compatible_of_small_range ⟨frame_residual, ad_kernel_is_subalgebra a, mem_ad_kernel_of_centralizes (k _ frame_residual)⟩) fun x b =>
      sub_mem (mem_ad_kernel_of_centralizes (k x b)) (mem_ad_kernel_of_centralizes (k _ frame_residual)))))⟩
  refine ⟨U, ⟨Submodule.disjoint_def.2 fun a m k => perfect_field_map_eq_zero_imp (pairing_radical_eq_zero t0.1 _ (rational_cast_mem_real_span m) fun x b =>
    (scaled_pairing_comm _ _).trans (killing_pairing_vanishes_on_residues matrix_relation_complexity_bound x b _ (rational_cast_mem_real_span k))), codisjoint_iff_le_sup.2 fun z _ => ?_⟩, h_loc_11205, fun y m =>
      ⟨tt y (w y m), self_adjoint_projection_unit y m, fun V v => ((lie_normalizer_reduction_1 D V y).2 v).2.2 U _ t0.1 fun x a => w x a.1⟩⟩
  obtain ⟨b, m, k⟩ := exists_orthogonal_projection_1 (L := D.L) U (fun w a k => perfect_field_map_eq_zero_imp (pairing_radical_eq_zero t0.1 _ (rational_cast_mem_real_span a) (real_pairing_zero_of_rat_pairing_zero k))) z
  refine Submodule.mem_sup.2 ⟨b, m, z - b, (h_loc_11205 _).2 fun x a => pairing_radical_eq_zero (normalizer_eq_top_iff_1 a) _ mem_derivation_residue_set_top fun v _ => ?_, add_sub_cancel _ _⟩
  rw [ad_skew_adjoint, real_pairing_zero_of_rat_pairing_zero k _ (monomial_unit x a v), neg_zero]

end finite_scale_index.fib_100.MatrixNorm_1
