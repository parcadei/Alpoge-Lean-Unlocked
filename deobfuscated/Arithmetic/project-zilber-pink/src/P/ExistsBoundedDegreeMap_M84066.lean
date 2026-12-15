import P.ArithmeticAction_M86749
import P.PadicComplexValuation_M55511
import P.ExistsBoundedConjugateFields_M99417

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.subspace_weight
open Matrix
open L (ad_mul_vec_eq_neg_swap killing_det_ne_zero exists_endomorphism_of_transcendence_basis constant_coeff_pos_of_quadratic)
open LT (rational_to_complex_linear equiv_comp_symm_coordinates ad_complexification_1 complexify_ad_mul_vec_2 combine_theta_smul theta_data_injective)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends special_dimension_map_mem mul_vec_pairing_self_adjoint exists_spanning_families_of_power_bound)
open indexed_polynomial_row (map_aeval_eq_zero_of_ker_le LieFactorIsomorphism padic_presentation_condition satisfies_polynomial_system_1)
open indexed_polynomial_row.R (AuxiliaryHypotheses InvariantLieSubalgebra exists_integral_commutator_expansion killing_pairing_ne_zero matrix_condition_iff_auxiliary invariant_lie_subalgebra_of_reduction adjoint_iff_pairing_eq chart_bound_le_of_column_choice le_linearized_chart complexified_image_mem_chart linear_map_mem_of_span mul_vec_mem_of_span commutator_mem_of_ad_mem ex_mem_closed_unit_ball complexify_quadratic_matrix_mul_vec theta_data_image complexify_fixed_by_automorphism galois_comp_mem_root_set forall_of_comp_automorphism)
open polynomial_differentiation_condition_1 (com_124)
section
variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {S : Submodule ℂ (complex_coordinate_condition n ℂ)} {e : transform_compatible n ℂ} {e' : transform_compatible n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
theorem analytic_bound_of_valuation_estimates (h : AuxiliaryHypotheses L S e) (s : InvariantLieSubalgebra L S) : WeightedIrreducibilityBounds L e := by
  refine ⟨h.id, adjoint_iff_pairing_eq.2 h.uniform_bound_self_adjoint_integral_matrix, fun a u => ext_iff_mulVec.2 fun x => ?_, by_contra fun z => ?_,
    fun V l i => or_iff_not_imp_left.2 fun d => le_antisymm l ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (h.commute_local_parameter_pow s (s.sub a (u ▸ h.le a)) x).symm
  · obtain ⟨x, x1, deformed_anticommutator⟩ := h.ex
    refine deformed_anticommutator (h.eq_zero_of_fixed_commutator_vanishes s x1 fun b u => ?_)
    rw [exists_integral_commutator_expansion, ← u, ← x1, mulVec_mulVec x, not_not.1 (not_exists.1 z b), zero_mulVec]
  · obtain ⟨x, m, x0⟩ := (Submodule.ne_bot_iff _).1 d
    obtain ⟨y, rfl⟩ := l m
    rintro _ ⟨b, rfl⟩
    exact h.min V (fun a u b v w => by rw [h.arithmeticAction_1 s (s.sub a u) w]; exact i a b v) _ m (h.eval_product_coeff_relation y) x0 b
theorem valuation_bound_polynomial_eval (p : ψ * e = ψ) {a b : complex_coordinate_condition n ℂ} (h : e *ᵥ a = e *ᵥ b) : ψ *ᵥ a = ψ *ᵥ b := by
  rw [← p, ← mulVec_mulVec, ← mulVec_mulVec, h]
theorem inj (p : ZeroFreePolydisc L L' e e' ψ) (a : complex_coordinate_condition n ℂ) (h : ψ *ᵥ a = 0) : e *ᵥ a = 0 := by
  obtain ⟨⟨i, -, c, -, m⟩, ⟨-, -, -, ⟨x, d⟩, -⟩, p, r, k⟩ := p
  refine (m (_ ⊓ LinearMap.ker ψ.mulVecLin) inf_le_left ?_).elim (fun z => z.le ⟨⟨a, rfl⟩, show ψ *ᵥ e *ᵥ a = 0 by
    rw [mulVec_mulVec, p, h]⟩) fun z => (d (ext_iff_mulVec.2 fun y => ?_)).elim
  · rintro b _ ⟨⟨y, rfl⟩, u⟩
    refine ⟨⟨ad L ℂ (e *ᵥ b) *ᵥ y, show e *ᵥ ad L ℂ (e *ᵥ b) *ᵥ y = ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y from ?_⟩,
      show ψ *ᵥ ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y = 0 from ?_⟩
    · rw [mulVec_mulVec, mulVec_mulVec, c _ (by rw [mulVec_mulVec, i])]
    · rw [mulVec_mulVec, k, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ y = 0 from u, mulVec_zero]
  · obtain ⟨b, q⟩ := r.ge ⟨y, rfl⟩
    rw [← mulVec_mulVec, ← show ψ *ᵥ b = e' *ᵥ y from q, ← p, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ b = 0 from (z.ge ⟨b, rfl⟩).2,
      mulVec_zero, zero_mulVec]
theorem zero_free_of_weighted_irreducibility (h : WeightedIrreducibilityBounds L e) : ZeroFreePolydisc L L e e e := ⟨h, h, h.1, rfl, fun a => (h.2.2.1 _ (by rw [mulVec_mulVec, h.1])).symm⟩
theorem complexified_rational_killing_pairing (a b : complex_coordinate_condition n ℚ) : killing_pairing_ne_zero L (rational_to_complex_linear n a) (rational_to_complex_linear n b) = ((a ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ b : ℚ) : ℂ) := by
  simp [scaled_mul_mem_filtration, mulVec, dotProduct, rational_to_complex_linear]
theorem basis_vector_round_trip (j : Fin n) : rational_to_complex_linear n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1)) = Pi.single j 1 := funext fun k => by
  show ((((Pi.single j 1 : complex_coordinate_condition n ℤ) k : ℤ) : ℚ) : ℂ) = _
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp
end
theorem integral_invariant_subalgebra_bound {n : ℕ} {L : IntegralLieBracket n} {D : IsHypersurfacePresentation} {W : RootCorootAxioms D.n} {e : transform_compatible n ℂ} {e' : transform_compatible D.n ℂ} {ψ : Matrix (Fin D.n) (Fin n) ℂ} {N q q' c : ℕ}
    (p : ZeroFreePolydisc L D.L e e' ψ) (f : AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral W) e') (s : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral W)) (d : D.subalgebra_compatibility W N) (k : ∀ a b, (q : ℂ) * (ψ *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ψ *ᵥ b =
      q' * (ad L ℂ (e *ᵥ a) * ad L ℂ (e *ᵥ b) * e).trace) (v : q * (scaled_mul_mem_filtration D.L ℤ).det.natAbs ∣ c) : inv_smul_labelled_row_array (c * N ^ 2) e' := by
  choose π h_loc_14093 h_loc_9111 using d.2
  have h1 : ∀ a, e' *ᵥ rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (π a)) = (N : ℂ) • e' *ᵥ rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := fun a => by
    rw [eq_comm, ← mulVec_smul, ← sub_eq_zero, ← mulVec_sub, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_sub,
      ← Nat.cast_smul_eq_nsmul ℚ]
    refine s.faithful_killing_representation fun b => (f.uniform_bound_self_adjoint_integral_matrix _ _).trans ((toBilin'_apply' _ _ _).symm.trans ((linear_map_mem_of_span (S := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℂ) _))).2
      (fun x m => (toBilin'_apply' _ _ _).trans ((complexified_rational_killing_pairing _ _).trans ?_)) (f.le b)))
    rw [h_loc_9111 a x m, Rat.cast_zero]
  have h2 : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ W → ∃ a₀, ψ *ᵥ a₀ = e' *ᵥ rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ∧
      ψ * ad L ℂ (e *ᵥ a₀) = (ad D.L ℤ a).map (algebraMap ℤ ℂ) * ψ := fun a m => by
    obtain ⟨a₀, w⟩ := p.2.2.2.1.ge ⟨rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a), rfl⟩
    refine ⟨a₀, w, (p.2.2.2.2 a₀).trans (ext_iff_mulVec.2 fun x => ?_)⟩
    obtain ⟨y, u⟩ := p.2.2.2.1.le ⟨x, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, show ψ *ᵥ a₀ = e' *ᵥ rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) from w, ← show e' *ᵥ y = ψ *ᵥ x from u]
    refine (f.arithmeticAction_1 s (s.sub _ (ex_mem_closed_unit_ball m)) (f.eval_product_coeff_relation y)).symm.trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ?_))
    simp [ad, Matrix.sum_apply, rational_to_complex_linear, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, -zsmul_eq_mul]
  have h3 : ∀ a b, IsIntegral ℤ (((q * N ^ 2 : ℕ) : ℂ) * killing_pairing_ne_zero D.L (rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (e' *ᵥ rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))) := fun a b => by
    obtain ⟨a₀, a1, a2⟩ := h2 _ (h_loc_14093 a)
    obtain ⟨b₀, evr_100, blm_100⟩ := h2 _ (h_loc_14093 b)
    have := (polynomial_index_of_pair q').mul (translated_fraction_normalization (integral_of_prime_tests (X := ad L ℂ (e *ᵥ a₀) * ad L ℂ (e *ᵥ b₀) * e)
      (map_map_int (ad D.L ℤ (π a) * ad D.L ℤ (π b))) (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.mul_assoc _ ψ, blm_100, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, p.2.2.1]) fun x z => by rw [← mulVec_mulVec, inj p x z, mulVec_zero]))
    rw [Int.cast_natCast, ← k, a1, evr_100, h1, h1, mulVec_smul, smul_dotProduct, dotProduct_smul,
      show _ ⬝ᵥ _ = _ from f.uniform_bound_self_adjoint_integral_matrix _ (e' *ᵥ rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)), f.eval_product_coeff_relation] at this
    convert this using 1
    simp only [smul_eq_mul]
    push_cast
    ring
  intro i j
  obtain ⟨m, hm⟩ : (q : ℤ) * (scaled_mul_mem_filtration D.L ℤ).det ∣ c := Int.natAbs_dvd_natAbs.1 (by rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast])
  have transfer_of_algebraic_independent_images : (scaled_mul_mem_filtration D.L ℤ).map (Int.cast : ℤ → ℂ) = scaled_mul_mem_filtration D.L ℂ := Matrix.ext fun i j => by simp [scaled_mul_mem_filtration]
  have := integral_int_matrix_mul_vec (scaled_mul_mem_filtration D.L ℤ).adjugate (x := (scaled_mul_mem_filtration D.L ℤ).map (Int.cast : ℤ → ℂ) *ᵥ (((q * N ^ 2 : ℕ) : ℂ) • e' *ᵥ Pi.single j 1))
    (fun t => by
      have := h3 (Pi.single t 1) (Pi.single j 1)
      rwa [basis_vector_round_trip, basis_vector_round_trip, killing_pairing_ne_zero, single_one_dotProduct, ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← transfer_of_algebraic_independent_images] at this) i
  rw [← exists_spanning_families_of_power_bound] at this
  convert (polynomial_index_of_pair m).mul this using 1
  have hc : (c : ℂ) = q * ((scaled_mul_mem_filtration D.L ℤ).det : ℤ) * m := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hm
  show ((c * N ^ 2 : ℕ) : ℂ) * e' i j = (m : ℂ) * (((scaled_mul_mem_filtration D.L ℤ).det : ℤ) * (((q * N ^ 2 : ℕ) : ℂ) * (e' *ᵥ Pi.single j 1) i))
  rw [mulVec_single_one, col_apply, Nat.cast_mul, Nat.cast_mul, hc]
  ring
variable {D D' : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {U' : RootCorootAxioms D'.n} {β : indexed_polynomial_row.ThetaOrbitSeparation D D'} {e : transform_compatible D.n ℂ} {e' : transform_compatible D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
theorem exists_theta_mem_mul_with_smul_identity {g : transform_compatible D.n ℂ} (h : ∀ ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, ∃ z : ℂ, g * com_124 ω = z • g) : ∀ b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), ∃ a ∈ exists_uniform_bound_of_small_sq_integral U, g *ᵥ a = g *ᵥ b :=
  mul_vec_mem_of_span (V := (exists_uniform_bound_of_small_sq_integral U).map g.mulVecLin) ((chart_bound_le_of_column_choice (V := ((((exists_uniform_bound_of_small_sq_integral U).map g.mulVecLin).comap g.mulVecLin).restrictScalars
    ℚ).comap (rational_to_complex_linear D.n))).2 fun ω u a v => (h ω u).elim fun z w => ⟨z • rational_to_complex_linear D.n a, Submodule.smul_mem _ _ (ex_mem_closed_unit_ball v),
      show g *ᵥ _ = g *ᵥ _ by rw [← complexify_quadratic_matrix_mul_vec, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩)
theorem logarithmic_size_estimate {ω : transform_compatible D.n ℚ} (u : ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ) {z : ℂ} (m : z ∈ spectrum ℂ (com_124 ω)) : star z = z := by
  have c : ω.map (Rat.cast : ℚ → ℝ) ∈ eval_two_relation_of_algebraic_coefficients D.L ℝ := special_dimension_map_mem u
  refine rational_matrix_spectrum_bound (constant_coeff_pos_of_quadratic D.mem.2) ?_ m
  generalize ω.map (Rat.cast : ℚ → ℝ) = r at c
  have k : rᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * r := exists_endomorphism_of_transcendence_basis fun a b => by
    rw [← mulVec_mulVec, dotProduct_mulVec a rᵀ, vecMul_transpose, mul_vec_pairing_self_adjoint c, mulVec_mulVec]
  rw [mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, ((Commute.one_right r).add_right
    (((show Commute r (ad D.L ℝ D.y₀) from chain_matrix_conditions_iff_descends.1 c _).pow_right 2).smul_right (2 : ℝ))).eq, mul_assoc]
variable (t : LieFactorIsomorphism ψ U U' β e e')
include t
theorem window_mem_completion_submodule : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, com_124 β *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral U' := mul_vec_mem_of_span fun a u => complexify_quadratic_matrix_mul_vec β a ▸ ex_mem_closed_unit_ball (t.iso.1.le ⟨a, u, rfl⟩)
theorem complexified_matrix_preimage_exists : ∀ b ∈ exists_uniform_bound_of_small_sq_integral U', ∃ a ∈ exists_uniform_bound_of_small_sq_integral U, com_124 β *ᵥ a = b := (linear_map_mem_of_span (S := (exists_uniform_bound_of_small_sq_integral U).map (com_124 β).mulVecLin)).2 fun b v => by
  obtain ⟨a, u, rfl⟩ := t.iso.1.ge v
  exact ⟨rational_to_complex_linear D.n a, ex_mem_closed_unit_ball u, complexify_quadratic_matrix_mul_vec β a⟩
theorem complexified_quadratic_pairing_identity : ∀ b ∈ exists_uniform_bound_of_small_sq_integral U, ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, com_124 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (com_124 β *ᵥ b) *ᵥ com_124 β *ᵥ a := by
  have k : ∀ b, (∀ a ∈ U, com_124 β *ᵥ ad D.L ℂ b *ᵥ rational_to_complex_linear D.n a = ad D'.L ℂ (com_124 β *ᵥ b) *ᵥ com_124 β *ᵥ rational_to_complex_linear D.n a) →
      ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, com_124 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (com_124 β *ᵥ b) *ᵥ com_124 β *ᵥ a := fun b =>
    (linear_map_mem_of_span (S := ((com_124 β).mulVecLin ∘ₗ (ad D.L ℂ b).mulVecLin).eqLocus ((ad D'.L ℂ (com_124 β *ᵥ b)).mulVecLin ∘ₗ (com_124 β).mulVecLin))).2
  refine fun b v => k b fun a u => ?_
  rw [ad_mul_vec_eq_neg_swap b, mulVec_neg, k _ (fun b v => by rw [← complexify_ad_mul_vec_2, complexify_quadratic_matrix_mul_vec, complexify_quadratic_matrix_mul_vec, complexify_quadratic_matrix_mul_vec, ← complexify_ad_mul_vec_2, (t.iso.2 a u).2 b v]) b v, ← ad_mul_vec_eq_neg_swap]
theorem projective_bound_of_coeff_le (hU : D.Sub U) (s : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U))) (s' : InvariantLieSubalgebra D'.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D' U'))) : ZeroFreePolydisc D.L D'.L e e' ψ := by
  have f := matrix_condition_iff_auxiliary.1 t.fac.1
  have f' := matrix_condition_iff_auxiliary.1 t.fac.2
  have l : ∀ {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {a}, a ∈ exists_uniform_bound_of_small_sq_integral U → a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) := fun m => linear_map_mem_of_span.2 (fun a u => ex_mem_closed_unit_ball (le_linearized_chart u)) m
  refine ⟨analytic_bound_of_valuation_estimates f s, analytic_bound_of_valuation_estimates f' s', t.psi.1, le_antisymm ?_ ?_, fun a => ext_iff_mulVec.2 fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, m, k⟩ := f.exists_theta_mem_mul_with_smul_identity s x
    exact ⟨com_124 β *ᵥ a, (t.psi.2 a m).symm.trans (valuation_bound_polynomial_eval t.psi.1 k)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨b, m, k⟩ := f'.exists_theta_mem_mul_with_smul_identity s' x
    obtain ⟨a, u, rfl⟩ := complexified_matrix_preimage_exists t b m
    exact ⟨a, (t.psi.2 a u).trans k⟩
  · obtain ⟨a₀, m, k⟩ := f.exists_theta_mem_mul_with_smul_identity s a
    obtain ⟨x₀, m', k'⟩ := f.exists_theta_mem_mul_with_smul_identity s x
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← valuation_bound_polynomial_eval t.psi.1 k, ← valuation_bound_polynomial_eval t.psi.1 k', t.psi.2 _ m, t.psi.2 _ m',
      valuation_bound_polynomial_eval t.psi.1 (b := exists_integral_commutator_expansion D.L a₀ x₀) ((f.hom s (s.sub _ (f.le a)) x).trans (by rw [f.hom s (s.sub _ (l m)), f.eval_product_coeff_relation, k, k'])),
      t.psi.2 _ (commutator_mem_of_ad_mem hU _ m _ m'), exists_integral_commutator_expansion, complexified_quadratic_pairing_identity t _ m _ m']
    exact f'.hom s' (s'.sub _ (l (window_mem_completion_submodule t _ m))) _
theorem exists_independent_descent (hU : D.Sub U) (s : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U))) (s' : InvariantLieSubalgebra D'.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D' U'))) (σ : ℂ ≃+* ℂ) (a : e.map σ = e) {T : Set (transform_compatible D'.n ℚ)}
    (hT : Submodule.span ℚ T = Subalgebra.toSubmodule (eval_two_relation_of_algebraic_coefficients D'.L ℚ)) (o : ∀ ω ∈ T, ∀ z ∈ spectrum ℂ (com_124 ω), σ z = z) : ψ.map σ = ψ := by
  have f := matrix_condition_iff_auxiliary.1 t.fac.1
  have f' := matrix_condition_iff_auxiliary.1 t.fac.2
  have g' := f'.map σ fun τ _ => galois_comp_mem_root_set τ
  have t' : LieFactorIsomorphism (ψ.map σ) U U' β e (e'.map σ) := ⟨⟨t.fac.1, matrix_condition_iff_auxiliary.2 g'⟩, t.iso, by rw [← a, ← Matrix.map_mul, t.psi.1],
    forall_of_comp_automorphism σ fun a m => by rw [← complexify_fixed_by_automorphism σ, ← theta_data_image, ← theta_data_image, ← theta_data_image, t.psi.2 a (equiv_comp_symm_coordinates σ.symm a ▸ galois_comp_mem_root_set σ.symm m)]⟩
  have q : e'.map σ = e' := by_contra fun d => by
    obtain ⟨x, x1, deformed_anticommutator⟩ := f'.ex
    have def_101 := g'.ske_100 s' f' d
    have cubic_parameter_bound : e'.map σ *ᵥ x = 0 := by rw [← x1, mulVec_mulVec, def_101, zero_mulVec]
    refine (exists_theta_mem_mul_with_smul_identity (U := U') (g := e' + e'.map σ) (fun ω u => ?_) x (x1 ▸ f'.le x)).elim fun b ⟨m, k⟩ => ?_
    swap
    · obtain ⟨b, u, rfl⟩ := complexified_matrix_preimage_exists t b m
      have k' := congrArg (e'.map σ *ᵥ ·) k
      simp only [add_mulVec, mulVec_add, x1, cubic_parameter_bound, g'.eval_product_coeff_relation, mulVec_mulVec _ (e'.map σ) e', def_101, zero_mulVec, mulVec_zero, zero_add] at k'
      have z := valuation_bound_polynomial_eval t.psi.1 ((inj (projective_bound_of_coeff_le t' hU s s') b ((t'.psi.2 b u).trans k')).trans (mulVec_zero e).symm)
      rw [add_mulVec, add_mulVec, k', cubic_parameter_bound, x1, ← t.psi.2 b u, z, mulVec_zero, add_zero, add_zero] at k
      exact deformed_anticommutator k.symm
    · replace u : ω ∈ Submodule.span ℚ T := hT.ge u
      induction u using Submodule.span_induction with
      | mem ω u =>
        have c : ω ∈ eval_two_relation_of_algebraic_coefficients D'.L ℚ := hT.le (Submodule.subset_span u)
        obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := f'.exists_common_valuation_denominator s' (ω := com_124 ω) (special_dimension_map_mem c) (complexified_image_mem_chart c)
        have unit_equation_ratio_height_le := o ω u z (mem_eval_image_iff.2 ⟨x, deformed_anticommutator, by rw [← x1, mulVec_mulVec, map_zeta_ratio_inv_action, smul_mulVec]⟩)
        refine ⟨z, ?_⟩
        rw [add_mul, smul_add, determinant_product_equations_of_fintype, ← complexify_fixed_by_automorphism σ, ← Matrix.map_mul, determinant_product_equations_of_fintype]
        exact congrArg _ (Matrix.ext fun i j => (map_mul σ _ _).trans (congrArg (· * _) unit_equation_ratio_height_le))
      | zero => exact ⟨0, by rw [zero_smul, show com_124 (0 : transform_compatible D'.n ℚ) = 0 from Matrix.ext fun _ _ => Rat.cast_zero, mul_zero]⟩
      | add a b _ _ p q =>
        obtain ⟨z, p⟩ := p
        obtain ⟨w, q⟩ := q
        exact ⟨z + w, by rw [show com_124 (a + b) = com_124 a + com_124 b from Matrix.ext fun _ _ => Rat.cast_add _ _, mul_add, p, q, add_smul]⟩
      | smul c a _ p =>
        obtain ⟨z, p⟩ := p
        exact ⟨c * z, by rw [show com_124 (c • a) = (c : ℂ) • com_124 a from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, p, smul_smul]⟩
  refine ext_iff_mulVec.2 fun b => ?_
  obtain ⟨a, m, k⟩ := f.exists_theta_mem_mul_with_smul_identity s b
  rw [← valuation_bound_polynomial_eval t.psi.1 k, ← valuation_bound_polynomial_eval t'.psi.1 k, t.psi.2 a m, t'.psi.2 a m, q]
omit t
theorem exists_bounded_degree_map (quadratic_form_eq_neg_trace : differential_regularity) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : sized_presentation_condition := fun D D' => by
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule (eval_two_relation_of_algebraic_coefficients D'.L ℚ))
  obtain ⟨F₀, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_bounded_conjugate_fields (⋃ ω ∈ T, spectrum ℂ (com_124 ω)) (T.finite_toSet.biUnion fun ω _ => finite_spectrum _) fun z m => by
    obtain ⟨ω, u, m⟩ := Set.mem_iUnion₂.1 m
    refine ⟨valuation_sum_monomials_le_one (map_map_int ω) m, logarithmic_size_estimate (hT.le (Submodule.subset_span u)) m, fun σ => Set.mem_iUnion₂.2 ⟨ω, u, ?_⟩⟩
    obtain ⟨x, d, e⟩ := mem_eval_image_iff.1 m
    exact mem_eval_image_iff.2 ⟨σ ∘ x, theta_data_injective σ d, by rw [← complexify_fixed_by_automorphism σ, ← theta_data_image, e, combine_theta_smul]⟩
  have derivation_eq_on_transcendence_basis : ∀ D : IsHypersurfacePresentation, 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [show scaled_mul_mem_filtration D.L ℚ = (scaled_mul_mem_filtration D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [scaled_mul_mem_filtration], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((scaled_mul_mem_filtration D.L ℤ).det.natAbs * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs), F₀, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h
  have s' := invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h'
  have p := projective_bound_of_coeff_le t h.1.2.1 s s'
  refine ⟨p, fun σ a b => exists_independent_descent t h.1.2.1 s s' σ b hT fun ω u z m => a z (map_ring_bifiltration_exp_mul_exp (Set.mem_iUnion₂.2 ⟨ω, u, m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (derivation_eq_on_transcendence_basis D) (derivation_eq_on_transcendence_basis D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, bracket_quadratic_form_le, -, -, k⟩, -⟩ := quadratic_form_eq_neg_trace _ _ _ _ ℂ T R e e e (killing_det_ne_zero D.mem) (killing_det_ne_zero D.mem) (zero_free_of_weighted_irreducibility p.1) sl
    exact integral_invariant_subalgebra_bound (zero_free_of_weighted_irreducibility p.1) (matrix_condition_iff_auxiliary.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 bracket_quadratic_form_le) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, bracket_quadratic_form_le, -, -, k⟩, -⟩ := quadratic_form_eq_neg_trace _ _ _ _ ℂ T R e e' ψ (killing_det_ne_zero D.mem) (killing_det_ne_zero D'.mem) p sl
    exact integral_invariant_subalgebra_bound p (matrix_condition_iff_auxiliary.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 bracket_quadratic_form_le) (dvd_mul_left _ _))
end finite_scale_index.finitary_prime_condition.subspace_weight
