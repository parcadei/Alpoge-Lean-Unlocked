import P.ZeroFreePolydiscIffRingBifiltration_M62294
import P.ExistsPositiveTraceRatio_M89270
import P.QuadraticFormsBound_M60102
import P.PadicComplexValuationPartialDeriv_M44838
import P.MatrixCongruenceDegreeBound_M41652
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Int_101
open Matrix finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound)
variable {D₀ D : IsHypersurfacePresentation} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {e : transform_compatible D.n ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
section
variable (a : lie_coordinate_transform D e) (S : Sc D₀ D (e * exists_positive_trace_ratio ι) e s)
include S
include a
end
theorem coefficient_family_extension_compatibility (num : bounded_presentation_pair_estimates) (exists_common_valuation_denominator : matrix_measure_condition_1) (s₀ : valuative_differential_condition D₀) {y : complex_coordinate_condition D₀.n ℝ} (hy : y ∈ D₀.X) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.coordinate_coefficient_family y).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 9) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ D ι X, valuative_differential_condition D →
    D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → WronskianValuationBounds D ((X + 2) ^ c) (aeval_eq_zero_iff_of_prime_relation ι y) := by
  obtain ⟨c, exists_common_valuation_denominator⟩ := exists_common_valuation_denominator n
  obtain ⟨_, -, num⟩ := num n
  obtain ⟨K, k⟩ := PolynomialMethods.FiniteVariableFamily.ValuedSubfields_1.hypersurface_derivative_bound D₀ y
  refine ⟨2 + c + n * K, fun D ι X s₁ l b => ?_⟩
  have m := b.2.2.2.1 y hy
  obtain ⟨-, S, e, sz⟩ := exists_common_valuation_denominator D X l s₁ b.2.2.2.2.1
  obtain ⟨q, q0, bracket_quadratic_form_le, hq⟩ := rational_cast_mul_vec_eq b.1
  refine ⟨m, fun a a0 => ?_⟩
  obtain ⟨ω, w, i, h⟩ : ∃ ω ∈ S, ∃ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le ω *ᵥ ι *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) ≠ 0 := by
    by_contra! z
    have : ∀ v, (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ᵥ* scaled_mul_mem_filtration D.L ℚ) ⬝ᵥ v = 0 := gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ᵥ* scaled_mul_mem_filtration D.L ℚ))) fun ω w x => by
      change (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ᵥ* scaled_mul_mem_filtration D.L ℚ) ⬝ᵥ _ = 0
      replace w := e.ge w
      induction w using Submodule.span_induction with
      | mem ω w =>
        obtain ⟨ω, w, rfl⟩ := w
        rw [← dotProduct_mulVec, pi_eq_sum_univ' x]
        simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul]
        exact Finset.sum_eq_zero fun i _ => by
          rw [show Pi.single i (1 : ℚ) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) from funext fun j => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply], z ω w i, smul_zero]
      | zero => simp
      | add _ _ u v p r => rw [add_mulVec, dotProduct_add, p, r, add_zero]
      | smul _ _ u p => rw [smul_mulVec, dotProduct_smul, p, smul_zero]
    have := eq_zero_of_vecMul_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ this)
    exact a0 (funext fun i => Int.cast_eq_zero.1 (congrFun this i))
  obtain ⟨v, wed_100⟩ := hq (Pi.single i 1)
  have z : a ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ ω *ᵥ v ≠ 0 := fun z => mul_ne_zero (Nat.cast_ne_zero.2 q0.ne' : (q : ℚ) ≠ 0) h (by
    rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, ← mulVec_smul, ← wed_100]
    simpa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, triple_iterate_le_of_ack_bound, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) z)
  have shifted_commutator_sandwich_eq_zero := ((num D l _ m _ m).2.2.2.2.2.2.2 (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (ω.map Int.cast *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v))).2
  rw [show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ ω.map Int.cast *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v) = (a ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ ω *ᵥ v : ℤ) by
    simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, scaled_mul_mem_filtration, mulVec, dotProduct]] at shifted_commutator_sandwich_eq_zero
  have mul_106 : quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y) (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v)) ≤ (X + 2) ^ 2 * (X + 2) ^ (n * K) := by
    have t := pullback_quadratic_form_eq_dim_mul s₀ s₁ b y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)))
    have n0 : (1 : ℝ) ≤ D₀.n := Nat.one_le_cast.2 (valuation_eq_uniformizer_pow_2 s₀)
    have p0 := quadratic_form_nonneg_of_mem m (exists_positive_trace_ratio ι *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)))
    have t2 : quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y) (exists_positive_trace_ratio ι *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1))) ≤ (n * K : ℕ) := (le_mul_of_one_le_left p0 n0).trans (t.trans_le (by
      push_cast; exact mul_le_mul (Nat.cast_le.2 l) (k i) (quadratic_form_nonneg_of_mem hy _) n.cast_nonneg))
    rw [wed_100, real_coordinate_scaling, ← lifted_matrix_mul_vec, quadratic_forms_eq_sum_embeddings, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← pow_two]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left (by omega) 2) (t2.trans (by exact_mod_cast translated_subobject_le _ _)) p0 (by positivity)
  refine (show (1 : ℝ) ≤ _ by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs z)).trans (shifted_commutator_sandwich_eq_zero.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((sz ω w _ m _).trans ((mul_le_mul_of_nonneg_left mul_106 (by positivity)).trans_eq ?_)) (quadratic_form_nonneg_of_mem m _)
  push_cast; ring
theorem submodule_pushout_of_denominators (num : bounded_presentation_pair_estimates) (exists_common_valuation_denominator : matrix_measure_condition_1) : matrix_submodule_condition_8 := by
  intro D₀ y₀ t₀ C n
  have s₀ := C.exists_limit_polynomial_system.1
  obtain ⟨c₁, h1⟩ := coefficient_family_extension_compatibility num exists_common_valuation_denominator s₀ C.exists_limit_polynomial_system.2.2.2 n
  choose c h_loc_15278 hc using fun i => (matrix_congruence_degree_bound s₀ (C.inv i).2.2.1).ex
  obtain ⟨c₂, l₂⟩ : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.hypersurface_coefficient_family D₀ y₀ t₀) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 3) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun c₂ : ℕ => ∀ i, c i ≤ c₂ := .intro (Finset.univ.sup c)
    (b := ⟨fun R s => Finset.sup_le fun i _ => (h_loc_15278 i).le R ⟨s.1.1, s.2.2 i⟩⟩) fun i => Finset.le_sup (Finset.mem_univ i)
  clear h_loc_15278
  refine ⟨c₁ + c₂ + 3, (), trivial, fun D ι X t s₁ l b E => ?_⟩
  obtain ⟨r, e, s, p, e1, -, S, k⟩ := lifted_constraint_subspace s₀ s₁ b
  have h := hom_intertwines_ad (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have inu_100 : ∀ i, exists_positive_trace_ratio (t i) * exists_positive_trace_ratio ι = exists_positive_trace_ratio ι * exists_positive_trace_ratio (t₀ i) := fun i => by rw [← matrix_transform_mul_1, (E i).1, matrix_transform_mul_1]
  have st : ∀ i j, s j * exists_positive_trace_ratio (t i) = exists_positive_trace_ratio (t₀ i) * s j := fun i j =>
    intertwines_of_commutes (p j) (S j) (inu_100 i) (fun _ => commutes_of_sequence_commutes (E i).2) fun _ => commutes_of_sequence_commutes (C.inv i).2.2.1
  have fx : ∀ i v, aeval_eq_zero_iff_of_prime_relation (t₀ i) v = v → aeval_eq_zero_iff_of_prime_relation (t i) (aeval_eq_zero_iff_of_prime_relation ι v) = aeval_eq_zero_iff_of_prime_relation ι v := fun i v f =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (inu_100 i)).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f)))
  refine ⟨?_, wronskian_valuation_bounds_mono (h1 D ι X s₁ l b) (Nat.pow_le_pow_right (by omega) (by omega)), ?_, fun i => ?_⟩
  · obtain ⟨h_loc_16306, w₀, q⟩ := C.exists_limit_polynomial_system.2.1
    obtain ⟨ω, w, z⟩ := commute_of_centralizer s₀ b w₀
    refine ⟨ω, w, fun a o => q a (mulVec_injective (funext fun v => ?_))⟩
    have : Function.Injective ι.mulVecLin := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by
      have := ι.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = D₀.n from b.2.1] at this
      omega))
    refine this ?_
    simp only [mulVecLin_apply, mulVec_mulVec, z, o, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  · rintro _ ⟨u, rfl⟩ f
    rw [← one_mulVec (mulVecLin _ u), ← e1, sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← (S j).zero_free_polydisc_iff_ring_bifiltration, ← mulVec_mulVec, C.tr (s j *ᵥ _) ⟨s j *ᵥ u, ?_⟩ fun i => ?_, mulVec_zero]
    · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ u) (intertwine_adjoint_embedding (p j) (S j) b y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
    · rw [← mulVec_neg, ← f i]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ _) (st i j)).symm.trans (mulVec_mulVec _ _ _).symm)
  have cm : ∀ {A B : transform_compatible D.n ℚ}, (∀ ω ∈ matrix_sequence_congruence D, ω * A = A * ω) → (∀ ω ∈ matrix_sequence_congruence D, ω * B = B * ω) → ∀ ω ∈ matrix_sequence_congruence D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have t2 : t i * t i = 1 := lift_unique_of_jacobian b (cm (E i).2 (E i).2) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, (E i).1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).2.1, Matrix.mul_one, Matrix.one_mul])
  have hm : SurjectiveParabolicLieEndomorphism D.L (t i) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t i) ∘ₗ matrix_to_derivation_polynomial D.L ℚ)
      (LinearMap.mulRight ℚ (t i) ∘ₗ matrix_to_derivation_polynomial D.L ℚ ∘ₗ (t i).mulVecLin)) fun ω w x => by
    change t i * ad D.L ℚ _ = ad D.L ℚ (t i *ᵥ _) * t i
    rw [mulVec_mulVec _ (t i), ← (E i).2 ω w, ← mulVec_mulVec, (conjugate_commutation_criterion w).ad, (conjugate_commutation_criterion w).ad, ← mul_assoc, ← (E i).2 ω w, mul_assoc, mul_assoc]
    refine congrArg _ (lift_unique_of_jacobian b (cm (E i).2 fun _ w => w _) (cm (fun _ w => w _) (E i).2) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).1.2.2.1, Matrix.mul_assoc, (E i).1,
      mulVec_mulVec, (E i).1, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have m := b.2.2.2.1 y₀ C.exists_limit_polynomial_system.2.2.2
  have pair_eq_code_of_equality := fx i y₀ (C.inv i).2.2.2
  have I : Is D.L D.L (exists_positive_trace_ratio (t i)) (exists_positive_trace_ratio (t i)) := ⟨by rw [← matrix_transform_mul_1, t2, trace_ratio_one], fun x => by
      induction (mem_derivation_residue_set_top : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, hm, matrix_transform_mul_1]
      | zero => simp [ad_zero_2]
      | add x z _ _ a b => rw [mulVec_add, ad_add_3, ad_add_3, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  have io : D.OrderedFamilyIso D (t i) := ⟨exists_adjoin_coeffs_of_valuation_cover.2 (IsUnit.of_mul_eq_one _ t2), rfl, hm, fun x o =>
    I.prime_quotient_substitution_relations (a := aeval_eq_zero_iff_of_prime_relation ι y₀) ((congrArg (· ∈ D.X) pair_eq_code_of_equality).mpr m) (mem_homogeneous_system_1 m) ((orbit_eq_of_mem m).ge o)⟩
  refine ⟨io, t2, pair_eq_code_of_equality, ?_, ?_⟩
  · obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := C.nd i
    obtain ⟨r₀, f, q, f1, -⟩ := exists_hypersurface_presentation D₀
    obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
      (by rwa [← Finset.mul_sum, f1, mul_one])
    obtain ⟨a, u⟩ := (q j).2.2.2 P (polynomial_system_of_mem_matrix_span p1)
    have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
      (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, projection_eq_of_bracket_eq_zero])
    obtain ⟨⟨j', g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (valuation_eq_uniformizer_pow_2 s₁).ne'))).1
    have exists_local_orthogonal_decomposition := zero_free_polydisc_iff_ring_bifiltration (S j')
    refine ⟨e j', mem_span_of_matrix_system (p j').1, (p j').2.2.1, (p j').2.1, fun W w => (Submodule.eq_bot_iff _).2 fun x o => ?_⟩
    have := transpose_mul_form_eq_form_mul (W.map (s j').mulVecLin) (by
      rintro _ ⟨x, o, rfl⟩
      obtain ⟨tez_100, twm_100, analytic_tensor_entry⟩ := w x o
      rw [mulVecLin_apply]
      refine ⟨by rw [mulVec_mulVec, ← exists_local_orthogonal_decomposition, g, ← Matrix.mul_assoc, u'], ?_, ?_⟩
      · rw [dot_killing_mul_vec_eq_trace_2, ← tez_100, ← (S j').zero_free_polydisc_iff_ring_bifiltration, ← mulVec_mulVec, (S j').ad, ← Matrix.mul_assoc, trace_mul_comm] at twm_100
        have A := (S j').pm.1.ad (s j' *ᵥ x)
        rw [mulVec_mulVec, exists_local_orthogonal_decomposition] at A
        exact (dot_killing_mul_vec_eq_trace_2 _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using twm_100))
      · rintro _ ⟨v, rfl⟩ subspace_discrepancy
        refine ⟨_, analytic_tensor_entry (aeval_eq_zero_iff_of_prime_relation ι _) ⟨exists_positive_trace_ratio ι *ᵥ v, ?_⟩ (fx i _ subspace_discrepancy), ?_⟩
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (h y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (intertwine_adjoint_embedding (p j') (S j') b _)).trans (mulVec_mulVec _ _ _).symm))
    rw [← (w x o).1, ← (S j').zero_free_polydisc_iff_ring_bifiltration, ← mulVec_mulVec, show s j' *ᵥ x = 0 from this.le ⟨x, o, rfl⟩, mulVec_zero]
  rintro B l' ⟨α, ⟨a1, -, a2⟩, a3⟩
  obtain rfl : l' = α * t i * α⁻¹ := by rw [← a3, mul_assoc, ordered_iso_mul_inv a1, mul_one]
  obtain ⟨t', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := hc i D ι X X b
  obtain rfl := lift_unique_of_jacobian b definable_formula_exists_arrays (E i).2 (bracket_quadratic_form_le.trans (E i).1.symm)
  refine ⟨ordered_family_iso_mul_1 (ordered_family_iso_mul_1 a1 io) (ordered_family_iso_inv a1), by rw [← mul_assoc, ← mul_assoc, a3, mul_assoc α, t2, mul_one, ordered_iso_mul_inv a1],
    matrix_condition_mono (det_den_mul_1 (det_den_mul_1 a2 eva_104) (inverse_height_bound a1 b.2.2.2.2.1 a2)) ?_⟩
  have : c i ≤ c₁ + c₂ := (l₂ i).trans le_add_self
  rw [show ∀ S k : ℕ, S ^ (k + 3) = S * S ^ k * (S * S) from fun S k => by ring]
  gcongr <;> omega
end finite_scale_index.is_adjoint_weight_basis.Int_101
