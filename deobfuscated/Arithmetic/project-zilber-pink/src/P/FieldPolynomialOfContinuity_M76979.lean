import P.ValuationPowDegreeLeOfTotalDegreeLe_M26734
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalProductBound_M37438
import P.WeightedBasisOfAdicCompleteness_M53486
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p N M : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : transform_compatible n A} {Z : complex_coordinate_condition n A} {φ : A →+* A}
namespace PairedRepresentationBounds
variable (E : PairedRepresentationBounds H μ A)
include E
end PairedRepresentationBounds
theorem ring_condition_of_prime_ideal_1 (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) : matrix_ideal_stability := finite_scale_index.RankedValueSpace.weighted_basis_bound_spec.up ( weighted_basis_of_adic_completeness fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.pair_double a, fun k _ h => ⟨ring_bifiltration_of_mul_right h (is_regular_det_of_prime_regular P.1 a.up), (exists_leibniz_correction · h)⟩, ?_⟩
  rintro m ψ _ group_eq _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, spe_100, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, def_101⟩, ⟨a2, ist_100⟩, ⟨a3, matrix_criterion_of_valuation_reduction⟩, le_one_sub_inv_mul, parameter_product_le_1⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := bilinear_left_cancel P.1 e
  have o : ∀ M : transform_compatible n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : BasePointFreeForms m A →+* A) = M := fun M => rfl
  have finite_prime_condition_of_max_valuation_diff := map_of_intertwining a.adjoint_commutator_estimate MvPowerSeries.C (RingHom.ext w.2.2.2)
  have integral_polynomial_hypothesis_of_aux_conditions := congrArg (·.map ψ) e2
  have eval_zero_combination_eq_sq := congrArg (·.map MvPowerSeries.constantCoeff) spe_100
  simp only [com_120, Matrix.map_mul, map_canonical_polynomial, o, ist_100, parameter_product_le_1, mul_one] at spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq
  refine ⟨⟨⟨⟨_, siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (eval_fixed_of_mem (map_aeval_matrix a3 ψ)) (map_aeval_matrix b _)) a1, rfl⟩, _, siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (map_aeval_matrix b' MvPowerSeries.C) a2) (eval_fixed_of_mem le_one_sub_inv_mul), ?_⟩,
    by simpa using valuation_eq_one_of_mul_eq_one (padic_subfield_at_zero (p := p) le_one_sub_inv_mul) (padic_subfield_map a.up _), ?_⟩, ?_, eval_zero_combination_eq_sq, by rw [Matrix.map_mul, parameter_product_le_1, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← spe_100, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries le_one_sub_inv_mul)]
  · rw [com_120, ← mul_assoc, spe_100, mul_assoc, e1, ← mul_assoc, finite_prime_condition_of_max_valuation_diff, Matrix.map_mul, ← mul_assoc _ (bounded_bilinear_relation_complexity p H μ _) (_ * α), mul_assoc (β'.map ψ),
      integral_polynomial_hypothesis_of_aux_conditions, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← matrix_criterion_of_valuation_reduction]
      exact Matrix.ext fun i j => DFunLike.congr_fun (constant_coeff_comp_frobenius zero_free_polydisc_iff_ring_bifiltration hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_canonical_polynomial, map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix a3 ψ)), this, inv_one, one_mul, o, def_101, mul_one])
theorem field_polynomial_of_continuity : matrix_ideal_lifting := finite_scale_index.RankedValueSpace.weighted_basis_bound_spec.up ( weighted_basis_of_adic_completeness fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, shifted_commutator_sandwich_eq_zero, mul_106, g1, g2, c⟩ := E.affine_relation_bifiltration_transfer P φ a.wn.1 u
  obtain ⟨k', g', k1', ad_inclusion_eq, backward_orbit_level_compatibility, h_loc_24544, c'⟩ := E.affine_relation_bifiltration_transfer P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', backward_orbit_level_compatibility, rfl⟩, padic_subfield_mul_transform k1' a.up (eval_fixed_of_mem shifted_commutator_sandwich_eq_zero),
    coeff_mul_sub_extremes_mem (continuous_at_period_matrix c (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero)) (coeff_mul_sub_extremes_mem a.adjoint_commutator_estimate c')⟩
  have e0 : coordinate_bounds_double_dim φ (bounded_bilinear_relation_complexity p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * coordinate_bounds_double_dim φ G Γ N := by
    rw [coordinate_bounds_double_dim, coordinate_bounds_double_dim, mul_assoc, twisted_product_intertwines c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, wit_100 H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.scaled_matrix_defect_mem P.1 b.up (E.eventually_plane_integral_estimate P backward_orbit_level_compatibility g2 h_loc_24544 b.adjoint_commutator_estimate (analytic_at_det_of_entries g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.con_101 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.con_101 P.1 backward_orbit_level_compatibility h_loc_24544
  have e := congrArg (· *ᵥ E.h) b.adjoint_commutator_estimate
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.map_paired_representation φ E, map_mul_vec_comp_eq_comp_mul_vec, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => dist_le_of_rare_residue_error l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, wit_100 H μ Λ X ∧ twisted_matrix_product φ (bounded_bilinear_relation_complexity p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [twisted_matrix_product, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y⟩ := E.con_101 P.1 (map_aeval_matrix backward_orbit_level_compatibility (φ ^ j)) (induced_homology_map h_loc_24544 _)
      refine ⟨_, valuation_tuple_equivalent.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) mixed_anticommutator_eq_scaled_delta ((p : B) ^ d)) (E.subspace_condition_mul_vec (map_aeval_matrix backward_orbit_level_compatibility (φ ^ j)) (induced_homology_map h_loc_24544 _) x), ?_⟩
      rw [twisted_matrix_product_succ, ← mulVec_mulVec, e, Matrix.map_mul, map_canonical_polynomial, y _ _ (valuation_tuple_equivalent.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := valuation_tuple_equivalent.exi_106 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := valuation_tuple_equivalent.smul x' (p : B)
  rw [mulVec_mulVec, twisted_product_intertwines b.adjoint_commutator_estimate, ← coordinate_bounds_double_dim] at e
  have U := (valuation_eq_one_of_mul_eq_one (padic_subfield_at_zero (E.extension_condition_of_polynomial_subspace x'')) (E.pair_double b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.exp_mul_vec_eq_add x'', E.extension_apply_lower x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.ad_smul_of_comm_ring, smul_mul_assoc, E.adjoint_eq_canonical_transform] at U
  refine E.left P.1 (exists_section_derivative_matrix P) (map_aeval_matrix k1' (φ ^ N)) (induced_homology_map ad_inclusion_eq _) x' ?_
  rw [← e0, ← mul_assoc]
  refine exists_leibniz_correction (fun i j h => ?_) mul_106
  have := congrFun₂ (smul_cancel_of_regular (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, le_one_sub_inv_mul⟩ := abs_le.1 (E.w j)
  rw [canonical_transform, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * coordinate_bounds_double_dim φ _ Δ N : transform_compatible n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.exists_rescaled_parameter_bounds
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2)
end finite_scale_index.RankedValueSpace.BoundedLieFiltration
