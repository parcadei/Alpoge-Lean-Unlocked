import P.CommonFormallyEtaleHypersurfaceChart_M43593
import P.ProjectionEqOfBracketEqZero_M34072
import P.ExistsUniformTraceBound_M25189

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Top.PolynomialMatrix_9
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.BoundedIntegralSolution finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)

theorem bounded_subalgebra_transfer (pow_100 : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (E : IsHypersurfacePresentation) (N₀ : ℕ) : ∃ k : ℕ, ∀ y (A B G H : RootCorootAxioms E.n) X,
    (∀ U ∈ [A, B, G, H], E.lie_subspace_compatible U y ∧ ∃ N ≤ X + N₀, E.subalgebra_compatibility U N) → E.lie_subspace_compatible ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ k, E.subalgebra_compatibility ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, hc, R⟩ := pow_100 E
  obtain ⟨a, ha⟩ := cont_diff_at_smul_fderiv_apply E
  choose C1 h1 using fun P : matrix_transformation_group E.n => InvariantSubmodule.exists_quadratic_lattice_bound separating_coordinates_smul P hc
  obtain ⟨k, hk⟩ := exists_simple_lie_algebra_realization (((C (PP.sup C1) * (.X + C N₀) ^ 2 + 2) ^ a + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun y A B G H X h o => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have l := Finset.le_sup (f := C1) hP
  have s : ∀ U ∈ [A, B, G, H], finite_index_span_condition (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (PP.sup C1 * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (h1 P _ _ N r (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).1 (local_approximation_bound.matrix_condition_map g d)).1 (by gcongr)
  have exists_uniform_adjoint_residual_bound : ∀ x, (inv_height_bound_iff_mul_mem γ⁻¹).mulVecLin ((inv_height_bound_iff_mul_mem γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (lift_mul_inv_and_inv_mul (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (ana_100 (ana_100 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective exists_uniform_adjoint_residual_bound)] at s'
  obtain ⟨N, nb, exi_145⟩ := (ha _ _ s').1 _ (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).1
  have := local_approximation_bound.matrix_condition_map (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 exi_145
  rw [← Submodule.map_comp, show (inv_height_bound_iff_mul_mem γ⁻¹).mulVecLin ∘ₗ (inv_height_bound_iff_mul_mem γ).mulVecLin = LinearMap.id from LinearMap.ext exists_uniform_adjoint_residual_bound,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩

variable {D D' : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {V : RootCorootAxioms D'.n} {y : complex_coordinate_condition D.n ℝ} {y' : complex_coordinate_condition D'.n ℝ} {W : Submodule ℚ (complex_coordinate_condition D.n ℚ × complex_coordinate_condition D'.n ℚ)} {N : ℕ}
theorem lie_compatible_iff_le_normalizer : D.lie_subspace_compatible U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [lie_subspace_compatible, mem_real_span_of_rational_duals, linear_map_ad_mul_vec]
def weighted_derivative_sequence (W : Submodule ℚ (complex_coordinate_condition D.n ℚ × complex_coordinate_condition D'.n ℚ)) : RootCorootAxioms (map_polynomial_coefficients_2 D D').n := W.map (append_linear_map ℚ)
theorem cancel_mapped_family : Function.Injective (append_linear_map ℚ (n := D.n) (n' := D'.n)) := fun _ _ e => Prod.ext_iff.2 ((pair_eq_pair_iff_1 _ _ _ _).1 e)
theorem weighted_derivative_sup (W' : Submodule ℚ (complex_coordinate_condition D.n ℚ × complex_coordinate_condition D'.n ℚ)) : weighted_derivative_sequence W ⊔ weighted_derivative_sequence W' = weighted_derivative_sequence (W ⊔ W') := (Submodule.map_sup W W' (append_linear_map ℚ)).symm
theorem weighted_sequence_inf (W' : Submodule ℚ (complex_coordinate_condition D.n ℚ × complex_coordinate_condition D'.n ℚ)) : weighted_derivative_sequence W ⊓ weighted_derivative_sequence W' = weighted_derivative_sequence (W ⊓ W') := (Submodule.map_inf (append_linear_map ℚ) cancel_mapped_family).symm
theorem lie_subspace_compatible_of_invariant (h : y ∈ D.X) (h' : y' ∈ D'.X) (s : ∀ p ∈ W, ∀ q ∈ W, (ad D.L ℚ p.1 *ᵥ q.1, ad D'.L ℚ p.2 *ᵥ q.2) ∈ W)
    (t : ∀ q ∈ W, ∀ φ : ℝ →ₗ[ℚ] ℚ, (ad D.L ℚ (φ ∘ y) *ᵥ q.1, ad D'.L ℚ (φ ∘ y') *ᵥ q.2) ∈ W) :
    (map_polynomial_coefficients_2 D D').lie_subspace_compatible (weighted_derivative_sequence W) (bound_succ_of_transfer y y') := by
  have e : ∀ a b (q : complex_coordinate_condition D.n ℚ × complex_coordinate_condition D'.n ℚ), append_linear_map ℚ (ad D.L ℚ a *ᵥ q.1, ad D'.L ℚ b *ᵥ q.2) =
      ad (local_property_of_uniform_presentations D.L D'.L) ℚ (bound_succ_of_transfer a b) *ᵥ bound_succ_of_transfer q.1 q.2 := fun a b q => by rw [ad_paired_coordinates, block_mul_vec_pair]; rfl
  refine lie_compatible_iff_le_normalizer.2 ⟨(mem_product_domain_iff y y').2 ⟨h, h'⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨_, s p hp q hq, e _ _ q⟩
  · rintro _ ⟨q, hq, rfl⟩ φ
    exact ⟨_, t q hq φ, (e _ _ q).trans (congrArg (fun u => ad (local_property_of_uniform_presentations D.L D'.L) ℚ u *ᵥ bound_succ_of_transfer q.1 q.2) (map_transfer_eq_transfer_map y y' φ).symm)⟩
theorem lie_compatible_prod (h : D.lie_subspace_compatible U y) (h' : D'.lie_subspace_compatible V y') : (map_polynomial_coefficients_2 D D').lie_subspace_compatible (weighted_derivative_sequence (U.prod V)) (bound_succ_of_transfer y y') :=
  lie_subspace_compatible_of_invariant h.1 h'.1 (fun _ a _ b => ⟨h.2.1 _ a.1 _ b.1, h'.2.1 _ a.2 _ b.2⟩)
    fun _ a φ => ⟨(lie_compatible_iff_le_normalizer.1 h).2.2 _ a.1 φ, (lie_compatible_iff_le_normalizer.1 h').2.2 _ a.2 φ⟩
theorem transfer_product_coordinates (a : complex_coordinate_condition D.n ℤ) (a' : complex_coordinate_condition D'.n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (bound_succ_of_transfer a a') = bound_succ_of_transfer (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') := map_transfer_eq_transfer_map a a' Int.cast
theorem pairing_eq_dot_product (a b : complex_coordinate_condition D.n ℤ) (a' b' : complex_coordinate_condition D'.n ℤ) (x x') :
    ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (bound_succ_of_transfer a a') - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (bound_succ_of_transfer b b')) ⬝ᵥ scaled_mul_mem_filtration (local_property_of_uniform_presentations D.L D'.L) ℚ *ᵥ bound_succ_of_transfer x x' =
      ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x + ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b') ⬝ᵥ scaled_mul_mem_filtration D'.L ℚ *ᵥ x' := by
  simp only [transfer_product_coordinates, form_direct_sum, block_mul_vec_pair, sub_dotProduct, smul_dotProduct, dot_product_append, smul_eq_mul]
  ring
theorem denominator_eq_one_of_valuation (h : (map_polynomial_coefficients_2 D D').subalgebra_compatibility (weighted_derivative_sequence (U.prod V)) N) : D.subalgebra_compatibility U N := ⟨h.1, fun a => by
  obtain ⟨b, ⟨p, m, e⟩, o⟩ := h.2 (bound_succ_of_transfer a 0)
  obtain ⟨b, b', rfl⟩ := exists_split_fin_vector (n := D.n) (n' := D'.n) b
  refine ⟨b, ((pair_eq_pair_iff_1 _ _ _ _).1 (e.trans (transfer_product_coordinates b b'))).1 ▸ m.1, fun x hx => ?_⟩
  have := (pairing_eq_dot_product a b 0 b' x 0).symm.trans (o _ ⟨(x, 0), ⟨hx, zero_mem _⟩, rfl⟩)
  rwa [mulVec_zero, dotProduct_zero, add_zero] at this⟩
theorem den_mul_entry_dvd (h : D'.subalgebra_compatibility V N) : (map_polynomial_coefficients_2 D D').subalgebra_compatibility (weighted_derivative_sequence ((⊥ : RootCorootAxioms D.n).prod V)) N := ⟨h.1, fun a => by
  obtain ⟨a, a', rfl⟩ := exists_split_fin_vector (n := D.n) (n' := D'.n) a
  obtain ⟨b, m, o⟩ := h.2 a'
  refine ⟨bound_succ_of_transfer 0 b, ⟨(prime_dvd_of_deriv_eq_zero_of_residue_eq_zero 0, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b), ⟨funext fun _ => Int.cast_zero, m⟩, (transfer_product_coordinates 0 b).symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (pairing_eq_dot_product a 0 a' b p.1 p.2).trans (by rw [o _ hp.2, show p.1 = 0 from hp.1, mulVec_zero, dotProduct_zero, add_zero])⟩
theorem common_denominator_subobject : D.Sub (D.exists_common_valuation_denominator U) := fun a ha b hb => mem_matrix_centralizer_iff.2 fun x hx => by
  rw [exists_section_derivative_matrix, mem_matrix_centralizer_iff.1 ha x hx, mem_matrix_centralizer_iff.1 hb x hx, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]
theorem mem_residue_of_adjoint_vanishing (h : ∀ x ∈ U, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0) : y ∈ derivation_residue_set (D.exists_common_valuation_denominator U) := mem_real_span_of_rational_duals.2 fun φ => mem_matrix_centralizer_iff.2 fun x hx => by
  rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, h x hx, neg_eq_zero]
  exact funext fun _ => φ.map_zero

theorem absolute_value_extension_of_valuation_reduction (pow_100 : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) : absolute_value_extension_condition_4 := fun D D' α z affine_lie_morphism_of_torsion_fixed => by
  have exists_integral_commutator_expansion : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, affine_lie_morphism_of_torsion_fixed.lie, mulVec_mulVec]
  have complex_phase_1 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.subobject_of_weighted_submodule z := mem_real_span_of_rational_duals.1 (mem_residue_set_sinf.2 fun _ => And.right)
  have norm_bound_operator_action : ∀ t ∈ D'.subobject_of_weighted_submodule z, ∀ t' ∈ D'.subobject_of_weighted_submodule z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.subobject_of_weighted_submodule z ≤ D'.exists_common_valuation_denominator (LinearMap.range α.mulVecLin) := sInf_le ⟨common_denominator_subobject, mem_residue_of_adjoint_vanishing (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← lifted_matrix_mul_vec, mulVec_mulVec, affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.subobject_of_weighted_submodule z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => mem_matrix_centralizer_iff.1 (l a) _ ⟨x, rfl⟩
  generalize D'.subobject_of_weighted_submodule z = T at complex_phase_1 norm_bound_operator_action cm
  have blm_100 : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, cm x t' b, norm_bound_operator_action t a t' b, ad_mul_vec_eq_neg_swap t, cm x' t a, exists_integral_commutator_expansion, neg_zero, add_zero,
      add_zero, add_zero]
  have normalized_coordinate_ratio : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (exists_positive_trace_ratio α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← linear_map_comp_rat_mul_vec]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have h_loc_19056 : ∀ y ∈ D.X, D.SmallRangeSequence (D.exists_common_valuation_denominator K) y := fun y h => ⟨h, common_denominator_subobject, mem_residue_of_adjoint_vanishing fun x hx => affine_lie_morphism_of_torsion_fixed.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (map_polynomial_coefficients_2 D D').lie_subspace_compatible (weighted_derivative_sequence α.mulVecLin.graph) (bound_succ_of_transfer y (exists_positive_trace_ratio α *ᵥ y + z)) ∧
      (map_polynomial_coefficients_2 D D').lie_subspace_compatible (weighted_derivative_sequence ((⊥ : RootCorootAxioms D.n).prod T)) (bound_succ_of_transfer y (exists_positive_trace_ratio α *ᵥ y + z)) ∧
      (map_polynomial_coefficients_2 D D').lie_subspace_compatible (weighted_derivative_sequence ((D.exists_common_valuation_denominator K).prod (⊥ : RootCorootAxioms D'.n))) (bound_succ_of_transfer y (exists_positive_trace_ratio α *ᵥ y + z)) := fun y h => by
    have h' := affine_lie_morphism_of_torsion_fixed.mem y h
    refine ⟨lie_subspace_compatible_of_invariant h h' (fun p a q b => ?_) fun q b φ => ?_, lie_compatible_prod (local_approximation_bound.bot_lie_subspace_properties h) (lie_compatible_iff_le_normalizer.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), lie_compatible_prod (lie_compatible_of_small_range (h_loc_19056 y h)) (local_approximation_bound.bot_lie_subspace_properties h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (exists_integral_commutator_expansion _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, normalized_coordinate_ratio]; simpa only [add_zero, mulVecLin_apply] using blm_100 (φ ∘ y) q.1 _ (complex_phase_1 φ) 0 T.zero_mem
    · rw [norm_bound_operator_action t a t' b]; exact zero_mem _
    · rw [normalized_coordinate_ratio, ad_add_3, add_mulVec, cm _ t a, norm_bound_operator_action _ (complex_phase_1 φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := no _ (mem_connectedComponentIn D.mem)
  obtain ⟨exists_symplectic_action_with_shift, d1⟩ := (count_le_succ_height_mul_pi _ _ _ n1).1
  obtain ⟨N2, d2⟩ := (count_le_succ_height_mul_pi _ _ _ power_growth_estimate_of_le_pow).1
  obtain ⟨integral_block_form, d3⟩ := (count_le_succ_height_mul_pi _ _ _ polynomial_bound_by_sixth_power).1
  obtain ⟨k, hk⟩ := bounded_subalgebra_transfer pow_100 separating_coordinates_smul lv lie_compatible_arithmetic_action (map_polynomial_coefficients_2 D D') (exists_symplectic_action_with_shift + N2 + integral_block_form)
  refine ⟨k, fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := no y h
  let U := D.exists_common_valuation_denominator K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact blm_100 x x' _ (neg_mem b) _ (neg_mem b')⟩
  have h_loc_2993 : D.SmallRangeSequence U y := ⟨h, fun x hx x' hx' => ⟨common_denominator_subobject x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    mem_real_span_of_rational_duals.2 fun φ => ⟨mem_real_span_of_rational_duals.1 (h_loc_19056 y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (normalized_coordinate_ratio φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (mem_real_span_of_rational_duals.1 a1.2.2 φ)) (Submodule.mem_sup_right (complex_phase_1 φ))⟩⟩
  have e : (weighted_derivative_sequence α.mulVecLin.graph ⊔ weighted_derivative_sequence ((⊥ : RootCorootAxioms D.n).prod V) ⊔ weighted_derivative_sequence ((⊥ : RootCorootAxioms D.n).prod T)) ⊓ weighted_derivative_sequence ((D.exists_common_valuation_denominator K).prod ⊥) =
      weighted_derivative_sequence (U.prod ⊥) := by
    rw [weighted_derivative_sup, weighted_derivative_sup, weighted_sequence_inf]
    refine congrArg weighted_derivative_sequence (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := lie_compatible_prod (lie_compatible_of_small_range h_loc_2993) (local_approximation_bound.bot_lie_subspace_properties a1.1)
  rw [← e] at o
  obtain ⟨N, nb, exi_145⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, exists_symplectic_action_with_shift, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨lie_compatible_prod (local_approximation_bound.bot_lie_subspace_properties h) (lie_compatible_of_small_range a1), N', by omega, den_mul_entry_dvd d⟩, List.forall_mem_cons.2 ⟨⟨power_growth_estimate_of_le_pow, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨polynomial_bound_by_sixth_power, integral_block_form, by omega, d3⟩⟩⟩⟩) o
  rw [e] at exi_145
  refine ⟨N, ⟨U, h_loc_2993, fun x hx x' hx' => ?_, denominator_eq_one_of_valuation exi_145⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.subobject_of_weighted_submodule (exists_positive_trace_ratio α *ᵥ y + z) ≤ (D.subobject_of_weighted_submodule y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (small_range_sequence_of_det h).2.1 m hm m' hm', (blm_100 m m' t ht t' ht').symm⟩,
    mem_real_span_of_rational_duals.2 fun φ => normalized_coordinate_ratio φ y ▸ Submodule.add_mem_sup ⟨_, mem_real_span_of_rational_duals.1 (small_range_sequence_of_det h).2.2 φ, rfl⟩ (complex_phase_1 φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (common_denominator_subobject x hx.1 x' hx'.1) ((sInf_le (h_loc_19056 y h).2 : D.subobject_of_weighted_submodule y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine local_approximation_bound.eq_zero_of_residue_pairings (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩ trivial fun v _ => ?_
  rw [dot_killing_mul_vec_eq_trace_2]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap w, neg_eq_zero]
  refine mem_matrix_centralizer_iff.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap w, mulVec_neg, exists_integral_commutator_expansion, f, cm _ t ht, neg_zero, mulVec_zero]

end finite_scale_index.Top.PolynomialMatrix_9
