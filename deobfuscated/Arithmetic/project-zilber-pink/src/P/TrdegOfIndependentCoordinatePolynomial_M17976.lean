import P.ExistsUniformValuationBoundOfIsAlgebra_M78536
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ scale_eq_1 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem matrix_eq_of_twisted_sums {X Y : Matrix ι ι ℝ} (h : exists_nonzero_twisted_power_sum X = exists_nonzero_twisted_power_sum Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem weighted_irreducibility_sub_one {X : ℕ → Matrix ι ι ℤ} (h : ∀ K, 0 < K → lie_representation_of_adjoint_generation K (X K) = 1) : WeightedIrreducibilityBounds fun K => com_124 (X K) - 1 :=
  (prime_power_coordinate_bound (B := fun _ => 1) fun K hK => conjugate_period_lattice_iff_local.2 ((h K hK).trans (map_one _).symm)).congr fun _ _ => by
    rw [← map_one com_124]; rfl
theorem WeightedIrreducibilityBounds.trdeg_of_independent_coordinate_polynomials {X : ℕ → Matrix ρ ρ ℂ} (h : WeightedIrreducibilityBounds X) : WeightedIrreducibilityBounds fun K => trdeg_of_surjective_eval_with_relation (X K) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨trdeg_of_surjective_eval_with_relation Z, by ext; simp [e, trdeg_of_surjective_eval_with_relation, prime_ideal_matrix_lift, trace, Finset.mul_sum]⟩⟩
theorem root_translation_intertwining (D : ApproximateRootTranslations Ω χ J Θ) (D' : ApproximateRootTranslations Ω χ' J' scale_eq_1) (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) {π : Matrix ι ι ℂ}
    (h_loc_22478 : has_normalized_inverse_data fun _ => π) (h1 : π * π = π) (h2 : πᵀ * com_124 Ω = com_124 Ω * π) (h3 : π * exists_nonzero_twisted_power_sum J = exists_nonzero_twisted_power_sum J * π) :
    ∃ (π' : Matrix ι ι ℂ) (A A' : Matrix ι ι ℤ) (d : ℕ), 0 < d ∧ Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω ∧ bifiltration_and_deriv_compatibility_of_over A * J = J * bifiltration_and_deriv_compatibility_of_over A ∧
      A'ᵀ * Ω * A' = ((d : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → ConjugatePeriodLattice N (u N * A) (A' * u N)) ∧
      π + π - 1 = (d : ℂ)⁻¹ • com_124 A ∧ π' + π' - 1 = (d : ℂ)⁻¹ • com_124 A' ∧ (has_normalized_inverse_data fun _ => π') ∧ π' * π' = π' ∧
      π'ᵀ * com_124 Ω = com_124 Ω * π' ∧ π' * exists_nonzero_twisted_power_sum J' = exists_nonzero_twisted_power_sum J' * π' ∧ (WeightedIrreducibilityBounds fun K => com_124 (u K) * π - π' * com_124 (u K)) ∧
      π'.trace = π.trace ∧ ∀ X : Matrix ι ι ℂ, (has_normalized_inverse_data fun _ => X) → (WeightedIrreducibilityBounds fun K => X * com_124 (u K)) → X = 0 := by
  have evr_100 : has_normalized_inverse_data fun _ : ℕ => (1 : Matrix ι ι ℂ) := by simpa using normalized_inverse_complexify fun _ => (1 : Matrix ι ι ℤ)
  obtain ⟨d, hd, hA⟩ := (h_loc_22478.add h_loc_22478).fg_adjoin_and_is_transcendence_basis evr_100
  obtain ⟨A, hA⟩ := hA 0
  replace hA : com_124 A = (d : ℂ) • (π + π - 1) := hA.symm
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have a1 : Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω := complexify_quadratic_matrix_injective (by
    rw [map_mul, map_mul, complexify_transpose_1, hA, complexify_matrix_rat_smul_1]
    simp only [transpose_smul, transpose_sub, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul,
      h2, one_mul]
    simp only [mul_sub, mul_add, mul_assoc, h1, mul_one]
    push_cast; module)
  have a2 : bifiltration_and_deriv_compatibility_of_over A * J = J * bifiltration_and_deriv_compatibility_of_over A := matrix_eq_of_twisted_sums (by
    simp only [map_mul, transform_eq_complexification, hA, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul, mul_sub, mul_add, h3, one_mul, mul_one])
  obtain ⟨A', a3, link, le_one_sub_inv_mul⟩ := addition_formula_derivatives D D D' D' h h hd a1 a2
  obtain ⟨w, -, hw⟩ := h.exi_104 D'
  have distinguished_exponent_value : WeightedIrreducibilityBounds fun K => com_124 (u K) * com_124 (w K) - 1 :=
    (weighted_irreducibility_sub_one fun K hK => (map_mul _ _ _).trans (hw K hK).2).congr fun _ _ => by rw [map_mul]
  have mem_weight_of_fixed_of_mem_weight : WeightedIrreducibilityBounds fun K => com_124 (w K) * com_124 (u K) - 1 :=
    (weighted_irreducibility_sub_one fun K hK => (map_mul _ _ _).trans (hw K hK).1).congr fun _ _ => by rw [map_mul]
  have can : ∀ X : Matrix ι ι ℂ, (has_normalized_inverse_data fun _ => X) → (WeightedIrreducibilityBounds fun K => X * com_124 (u K)) → X = 0 := fun X a b =>
    (((b.mul (normalized_inverse_complexify w)).fg_adjoin_and_is_transcendence_basis (a.mul_mem_ideal_smul_subalgebra distinguished_exponent_value)).congr fun _ _ => by noncomm_ring).exists_bounded_local_ideal_expansion
  have sβ := complex_quadratic_matrix_scale hd a3
  have cβ : (d : ℂ)⁻¹ • com_124 A' * exists_nonzero_twisted_power_sum J' = exists_nonzero_twisted_power_sum J' * (d : ℂ)⁻¹ • com_124 A' := by
    rw [smul_mul_assoc, mul_smul_comm, ← transform_eq_complexification, ← map_mul, ← map_mul, le_one_sub_inv_mul]
  have h_loc_14979 := (normalized_inverse_complexify fun _ => A').hol_100 hd
  have e₁ : WeightedIrreducibilityBounds fun K => com_124 (u K) * (π + π - 1) - (d : ℂ)⁻¹ • com_124 A' * com_124 (u K) :=
    ((prime_power_coordinate_bound link).hol_100 hd).congr fun K _ => by
      rw [← inv_smul_smul₀ h0 (π + π - 1), ← hA, matrix_lift_mul, matrix_lift_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  refine ⟨((2 : ℕ) : ℂ)⁻¹ • (1 + (d : ℂ)⁻¹ • com_124 A'), A, A', d, hd, a1, a2, a3, link, by rw [hA, inv_smul_smul₀ h0], ?_⟩
  generalize (d : ℂ)⁻¹ • com_124 A' = β at *
  have h_loc_11475 : β * β = 1 := sub_eq_zero.1 (can _ ((h_loc_14979.mul h_loc_14979).fg_adjoin_and_is_transcendence_basis evr_100)
    (((h_loc_14979.mul_mem_ideal_smul_subalgebra e₁).add (e₁.mul ((h_loc_22478.add h_loc_22478).fg_adjoin_and_is_transcendence_basis evr_100))).exi_106.congr fun K _ => by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h1, mul_one, one_mul]; abel))
  have h_loc_8253 : βᵀ * com_124 Ω = com_124 Ω * β := by rw [← mul_one (βᵀ * _), ← h_loc_11475, ← mul_assoc, sβ]
  have h_loc_6075 := (evr_100.add h_loc_14979).hol_100 two_pos
  have e : WeightedIrreducibilityBounds fun K => com_124 (u K) * π - ((2 : ℕ) : ℂ)⁻¹ • (1 + β) * com_124 (u K) := (e₁.hol_100 two_pos).congr fun K _ => by
    simp only [smul_mul_assoc, mul_sub, mul_add, add_mul, mul_one, one_mul, Nat.cast_ofNat]; module
  refine ⟨by simp only [Nat.cast_ofNat]; module, h_loc_6075, ?_, ?_, ?_, e, ?_, can⟩
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, h_loc_11475, Nat.cast_ofNat]; module
  · simp only [transpose_smul, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one,
      one_mul, h_loc_8253]
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, cβ]
  · generalize ((2 : ℕ) : ℂ)⁻¹ • (1 + β) = π' at *
    have := ((((h_loc_22478.mul_mem_ideal_smul_subalgebra mem_weight_of_fixed_of_mem_weight).fg_adjoin_and_is_transcendence_basis (e.mul (normalized_inverse_complexify w))).fg_adjoin_and_is_transcendence_basis (h_loc_6075.mul_mem_ideal_smul_subalgebra distinguished_exponent_value)).trdeg_of_independent_coordinate_polynomials.congr (X' := fun _ => trdeg_of_surjective_eval_with_relation (π' - π))
      fun K _ => by
        ext
        simp only [trdeg_of_surjective_eval_with_relation, of_apply, mul_sub, sub_mul, trace_sub, mul_one, mul_assoc, trace_mul_comm (com_124 (u K))]
        ring).exists_bounded_local_ideal_expansion
    exact sub_eq_zero.1 ((trace_sub _ _).symm.trans (congrFun (congrFun this ()) ()))
theorem idempotent_ring_identity {R : Type} [Ring R] {p r : R} (h1 : p * p = p) (h2 : p * r * p = 0) :
    (1 - r - (1 + r) * (p + p - 1)) * ((p + p - 1) * (1 + r)) + (4 : ℕ) • ((1 - p) * r) =
      (1 - p) * ((2 : ℕ) • ((1 - r * p) * ((p + p - 1) * (1 + r))) + (4 : ℕ) • r) * (1 - p) := by
  have a1 : ∀ z, p * (p * z) = p * z := fun z => by rw [← mul_assoc, h1]
  have a2 : ∀ z, p * (r * (p * z)) = 0 := fun z => by rw [← mul_assoc, ← mul_assoc, h2, zero_mul]
  have a3 : p * (r * p) = 0 := by rw [← mul_assoc, h2]
  simp only [smul_mul_assoc, mul_smul_comm, zero_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, h1, a1, a2, a3, mul_zero]
  abel
def repeated_block_matrix {R : Type} [CommRing R] (ι : Type) [DecidableEq ι] (μ : Matrix ρ ρ R) : Matrix (ι × ρ) (ι × ρ) R :=
  Matrix.of fun p q => if p.1 = q.1 then μ q.2 p.2 else 0
omit [DecidableEq ρ] in
theorem vectorize_mul_eq_block_mul {R : Type} [CommRing R] (X : Matrix ι ρ R) (μ : Matrix ρ ρ R) : valuation_nat_eq_one_of_comap_eq (X * μ) = repeated_block_matrix ι μ * valuation_nat_eq_one_of_comap_eq X := by
  ext ⟨i, j⟩ k; simp [valuation_nat_eq_one_of_comap_eq, repeated_block_matrix, mul_apply, Fintype.sum_prod_type, mul_comm]
theorem repeated_block_commutes {R : Type} [CommRing R] (X : Matrix ι ι R) (μ : Matrix ρ ρ R) : repeated_block_matrix ι μ * norm_sq_mul_pow_le_sum_of_squares ρ X = norm_sq_mul_pow_le_sum_of_squares ρ X * repeated_block_matrix ι μ := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [norm_sq_mul_pow_le_sum_of_squares, repeated_block_matrix, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_comm]
omit [DecidableEq ι] in
theorem mul_vec_flatten {R : Type} [CommRing R] (X : Matrix ι ι R) (Y : Matrix ι ρ R) : norm_sq_mul_pow_le_sum_of_squares ρ X * valuation_nat_eq_one_of_comap_eq Y = valuation_nat_eq_one_of_comap_eq (X * Y) := by
  ext ⟨i, j⟩ k; simp [norm_sq_mul_pow_le_sum_of_squares, valuation_nat_eq_one_of_comap_eq, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
omit [DecidableEq ι] [DecidableEq ρ] in
theorem tensor_coordinate_dot_product {R : Type} [CommRing R] (X Y : Matrix ι ρ R) : (valuation_nat_eq_one_of_comap_eq X)ᵀ * valuation_nat_eq_one_of_comap_eq Y = trdeg_of_surjective_eval_with_relation (Xᵀ * Y) := by
  ext; simp [valuation_nat_eq_one_of_comap_eq, trdeg_of_surjective_eval_with_relation, mul_apply, trace, Fintype.sum_prod_type_right]
theorem root_translation_matrix_compatibility (D : ApproximateRootTranslations Ω χ J Θ) (D' : ApproximateRootTranslations Ω χ' J' scale_eq_1) (S : ThetaTranslationData Ω σ Θ scale_eq_1 u κ) (l : theta_matrix_compatibility Ω σ Θ scale_eq_1 u κ v v' s s' B C)
    (is_analytic_over_of_involution_preserving : represents_uniformized_map v) (h_arg_2879 : represents_uniformized_map v') {π : Matrix (ι × ρ) (ι × ρ) ℂ} (h_loc_22478 : has_normalized_inverse_data fun _ => π) (h1 : π * π = π)
    (h2 : πᵀ * norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) = norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * π) (h3 : π * norm_sq_mul_pow_le_sum_of_squares ρ (exists_nonzero_twisted_power_sum J) = norm_sq_mul_pow_le_sum_of_squares ρ (exists_nonzero_twisted_power_sum J) * π) (h4 : π * valuation_nat_eq_one_of_comap_eq v = valuation_nat_eq_one_of_comap_eq v) :
    ∃ (π' : Matrix (ι × ρ) (ι × ρ) ℂ) (b₀ : Matrix ι ρ ℂ), (has_normalized_inverse_data fun _ => π') ∧ (has_normalized_inverse_data fun _ => b₀) ∧ π' * π' = π' ∧
      π'ᵀ * norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) = norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * π' ∧ π' * norm_sq_mul_pow_le_sum_of_squares ρ (exists_nonzero_twisted_power_sum J') = norm_sq_mul_pow_le_sum_of_squares ρ (exists_nonzero_twisted_power_sum J') * π' ∧
      (WeightedIrreducibilityBounds fun K => norm_sq_mul_pow_le_sum_of_squares ρ (com_124 (u K)) * π - π' * norm_sq_mul_pow_le_sum_of_squares ρ (com_124 (u K))) ∧ π'.trace = π.trace ∧ valuation_nat_eq_one_of_comap_eq b₀ = (1 - π') * valuation_nat_eq_one_of_comap_eq v' ∧
      (WeightedIrreducibilityBounds fun K => valuation_nat_eq_one_of_comap_eq b₀ - (1 - π') * valuation_nat_eq_one_of_comap_eq (prime_ideal_matrix_lift (B K))) ∧ ∀ μ : Matrix ρ ρ ℤ, μ.IsSymm → π * repeated_block_matrix ι (prime_ideal_matrix_lift μ) * π = 0 →
        (s * prime_ideal_matrix_lift μ).trace = 0 → π' * repeated_block_matrix ι (prime_ideal_matrix_lift μ) * π' = 0 ∧
          WeightedIrreducibilityBounds fun K => trdeg_of_surjective_eval_with_relation ((s' - prime_ideal_matrix_lift (C K) + b₀ᵀ * com_124 Ω * (v' - prime_ideal_matrix_lift (B K))) * prime_ideal_matrix_lift μ) := by
  obtain ⟨π', A, A', d, hd, a1, a2, a3, link, hγ, hβ, h_loc_6075, p1, p2, projection_eq_of_bracket_eq_zero, e, transpose_mul_form_eq_form_mul, can⟩ :=
    root_translation_intertwining D.pow D'.pow S.h.pow h_loc_22478 h1 (by rwa [matrix_transform_commutes]) (by rwa [transform_norm_commute])
  simp only [matrix_transform_commutes, transform_norm_commute] at p2 projection_eq_of_bracket_eq_zero e can
  choose! k hk using fun K (hK : 0 < K) => automorphism_preserves_roots σ hK
  have exi_122 : ∀ {a b : Type}, has_normalized_inverse_data fun _ : ℕ => (0 : Matrix a b ℂ) := ⟨1, one_pos, fun _ => ⟨0, by ext; simp [prime_ideal_matrix_lift]⟩⟩
  have evr_100 : has_normalized_inverse_data fun _ : ℕ => (1 : Matrix (ι × ρ) (ι × ρ) ℂ) := by simpa using normalized_inverse_complexify fun _ => (1 : Matrix (ι × ρ) _ ℤ)
  have m1 : prime_ideal_matrix_lift (1 : Matrix ρ ρ ℤ) = 1 := map_one com_124
  have vp : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), valuation_nat_eq_one_of_comap_eq (X * prime_ideal_matrix_lift (1 + μ)) = (1 + repeated_block_matrix ι (prime_ideal_matrix_lift μ)) * valuation_nat_eq_one_of_comap_eq X := fun X μ => by
    rw [prime_matrix_lift_add, m1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← vectorize_mul_eq_block_mul]; rfl
  have homogeneous_eval_ne_zero_and_place : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), valuation_nat_eq_one_of_comap_eq (X * prime_ideal_matrix_lift (1 - μ)) = (1 - repeated_block_matrix ι (prime_ideal_matrix_lift μ)) * valuation_nat_eq_one_of_comap_eq X := fun X μ => by
    rw [prime_matrix_lift_sub, m1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← vectorize_mul_eq_block_mul]; rfl
  have tr : ∀ (X : Matrix ρ ρ ℂ) (μ : Matrix ρ ρ ℤ), μ.IsSymm → trdeg_of_surjective_eval_with_relation ((prime_ideal_matrix_lift (1 + μ))ᵀ * X * prime_ideal_matrix_lift (1 + μ)) =
      trdeg_of_surjective_eval_with_relation ((prime_ideal_matrix_lift (1 - μ))ᵀ * X * prime_ideal_matrix_lift (1 - μ)) + (4 : ℂ) • trdeg_of_surjective_eval_with_relation (X * prime_ideal_matrix_lift μ) := fun X μ h => by
    ext
    simp only [← matrix_lift_transpose, transpose_add, transpose_sub, transpose_one, h.eq, prime_matrix_lift_add, prime_matrix_lift_sub, m1, trdeg_of_surjective_eval_with_relation, of_apply, add_mul,
      mul_add, sub_mul, mul_sub, one_mul, mul_one, trace_add, trace_sub, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      trace_mul_comm (prime_ideal_matrix_lift μ) X]
    ring
  have matrix_map_mul_1 : ∀ {X : Matrix ι ρ ℂ} (μ : Matrix ρ ρ ℤ), represents_uniformized_map X → represents_uniformized_map (valuation_nat_eq_one_of_comap_eq (X * prime_ideal_matrix_lift μ)) := fun μ h p _ => by
    simp [valuation_nat_eq_one_of_comap_eq, mul_apply, prime_ideal_matrix_lift, h _]
  have main := fun (μ : Matrix ρ ρ ℤ) (hμ : μ.IsSymm) (h5 : π * repeated_block_matrix ι (prime_ideal_matrix_lift μ) * π = 0) (abv_100 : (s * prime_ideal_matrix_lift μ).trace = 0) =>
    compare_approximate_root_translations D.pow D.pow D'.pow D'.pow S.h.pow S.h.pow S.v.pow S.v.pow S.norm_power_sequence_bound hd a1 a2 a3 link hγ hβ (matrix_map_mul_1 _ h_arg_2879) (matrix_map_mul_1 _ is_analytic_over_of_involution_preserving)
      (matrix_map_mul_1 _ h_arg_2879) exi_122 exi_122 (by
        rw [vp, homogeneous_eval_ne_zero_and_place, add_zero, ← h4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 1
        simp only [mul_add, add_mul, sub_mul, mul_one, one_mul, h1, h5]; abel)
      (fun m => by
        rw [tr s μ hμ, show trdeg_of_surjective_eval_with_relation (s * prime_ideal_matrix_lift μ) = 0 by ext; exact abv_100]; simp) hk (l.pull (1 + μ)).pow (l.pull (1 - μ)).pow
      fun _ => rfl
  have tendsto_inv_pow_at_top_zero : repeated_block_matrix ι (prime_ideal_matrix_lift (0 : Matrix ρ ρ ℤ)) = 0 := by ext; simp [repeated_block_matrix, prime_ideal_matrix_lift]
  have mixed_monomial_coordinate : ∀ (X : Matrix ι ρ ℤ) (μ : Matrix ρ ρ ℤ), prime_ideal_matrix_lift (valuation_nat_eq_one_of_comap_eq (X * μ)) = valuation_nat_eq_one_of_comap_eq (prime_ideal_matrix_lift X * prime_ideal_matrix_lift μ) := fun X μ => by rw [← matrix_lift_mul]; rfl
  have ε : WeightedIrreducibilityBounds fun K => (1 - π') * valuation_nat_eq_one_of_comap_eq v' - (1 - π') * valuation_nat_eq_one_of_comap_eq (prime_ideal_matrix_lift (B K)) :=
    ((main 0 isSymm_zero (by simp [tendsto_inv_pow_at_top_zero]) (by simp [prime_ideal_matrix_lift])).1.hol_100 two_pos).congr fun K _ => by
      simp only [m1, Matrix.mul_one, show prime_ideal_matrix_lift (valuation_nat_eq_one_of_comap_eq (B K)) = valuation_nat_eq_one_of_comap_eq (prime_ideal_matrix_lift (B K)) from rfl, add_zero, sub_zero, Matrix.one_mul, Matrix.mul_zero, Matrix.sub_mul, Matrix.add_mul,
        Nat.cast_ofNat]
      module
  have map_polynomial_family_comp := normalized_inverse_const_of_sub ε ((evr_100.fg_adjoin_and_is_transcendence_basis h_loc_6075).mul (integer_matrix_lift_condition fun K => valuation_nat_eq_one_of_comap_eq (B K)))
  obtain ⟨b₀, hb⟩ : ∃ b₀, valuation_nat_eq_one_of_comap_eq b₀ = (1 - π') * valuation_nat_eq_one_of_comap_eq v' := ⟨Matrix.of fun i j => ((1 - π') * valuation_nat_eq_one_of_comap_eq v' : Matrix _ Unit ℂ) (i, j) (), rfl⟩
  refine ⟨π', b₀, h_loc_6075, (hb ▸ map_polynomial_family_comp).cont_diff_at_smul_fderiv_apply (fun i j => (i, j)) fun _ _ => (), p1, p2, projection_eq_of_bracket_eq_zero, e, transpose_mul_form_eq_form_mul, hb, hb ▸ ε,
    fun μ hμ h5 abv_100 => ?_⟩
  have h_loc_15100 : has_normalized_inverse_data fun _ : ℕ => repeated_block_matrix ι (prime_ideal_matrix_lift μ) := ⟨1, one_pos, fun _ => ⟨repeated_block_matrix ι μ, by ext; simp [repeated_block_matrix, prime_ideal_matrix_lift]⟩⟩
  have q : π' * repeated_block_matrix ι (prime_ideal_matrix_lift μ) * π' = 0 := can _ ((h_loc_6075.mul h_loc_15100).mul h_loc_6075)
    ((((e.mul h_loc_15100).mul h_loc_22478).add ((h_loc_6075.mul h_loc_15100).mul_mem_ideal_smul_subalgebra e)).exi_106.congr fun K _ => by
      rw [sub_mul, sub_mul, mul_assoc _ π, mul_assoc _ _ π, h5, mul_assoc π' (norm_sq_mul_pow_le_sum_of_squares _ _), ← repeated_block_commutes]
      noncomm_ring)
  have degree_factor : (repeated_block_matrix ι (prime_ideal_matrix_lift μ))ᵀ * norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) = norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * repeated_block_matrix ι (prime_ideal_matrix_lift μ) := by
    rw [← repeated_block_commutes]; congr 1; ext p q; simp [repeated_block_matrix, prime_ideal_matrix_lift, eq_comm, hμ.apply p.2 q.2]
  have unit_subspace : has_normalized_inverse_data fun _ : ℕ => norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) := by simpa only [matrix_transform_commutes] using normalized_inverse_complexify fun _ => norm_sq_mul_pow_le_sum_of_squares ρ Ω
  have bN := ((evr_100.fg_adjoin_and_is_transcendence_basis (h_loc_15100.mul h_loc_6075)).mul (((h_loc_6075.add h_loc_6075).fg_adjoin_and_is_transcendence_basis evr_100).mul (evr_100.add h_loc_15100))).point_condition_zsmul fun _ => 2
  have h_loc_13579 := ((main μ hμ h5 abv_100).2.hol_100 two_pos).congr (X' := fun K => _) fun K _ =>
    (show ∀ X : Matrix Unit Unit ℂ, X = ((2 : ℕ) : ℂ)⁻¹ • (X + Xᵀ) from fun X => by ext; simp; ring) _
  refine ⟨q, (((((map_polynomial_family_comp.T.mul unit_subspace).mul (bN.add (h_loc_15100.point_condition_zsmul fun _ => 4))).mul_mem_ideal_smul_subalgebra ε).fg_adjoin_and_is_transcendence_basis h_loc_13579).hol_100 four_pos).congr fun K _ => ?_⟩
  have dou_100 : ∀ ν : Matrix ρ ρ ℤ, prime_ideal_matrix_lift (trdeg_of_surjective_eval_with_relation (νᵀ * C K * ν)) = trdeg_of_surjective_eval_with_relation ((prime_ideal_matrix_lift ν)ᵀ * prime_ideal_matrix_lift (C K) * prime_ideal_matrix_lift ν) := fun ν => by
    rw [← matrix_lift_transpose, ← matrix_lift_mul, ← matrix_lift_mul]; ext; simp [trdeg_of_surjective_eval_with_relation, prime_ideal_matrix_lift, trace]
  have t1 : trdeg_of_surjective_eval_with_relation ((s' - prime_ideal_matrix_lift (C K) + b₀ᵀ * com_124 Ω * (v' - prime_ideal_matrix_lift (B K))) * prime_ideal_matrix_lift μ) = trdeg_of_surjective_eval_with_relation (s' * prime_ideal_matrix_lift μ) - trdeg_of_surjective_eval_with_relation (prime_ideal_matrix_lift (C K) * prime_ideal_matrix_lift μ) +
      (valuation_nat_eq_one_of_comap_eq b₀)ᵀ * norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * repeated_block_matrix ι (prime_ideal_matrix_lift μ) * (valuation_nat_eq_one_of_comap_eq v' - valuation_nat_eq_one_of_comap_eq (prime_ideal_matrix_lift (B K))) := by
    rw [Matrix.mul_assoc (_ * _) (repeated_block_matrix _ _), show valuation_nat_eq_one_of_comap_eq v' - valuation_nat_eq_one_of_comap_eq (prime_ideal_matrix_lift (B K)) = valuation_nat_eq_one_of_comap_eq (v' - prime_ideal_matrix_lift (B K)) from rfl, ← vectorize_mul_eq_block_mul,
      Matrix.mul_assoc (valuation_nat_eq_one_of_comap_eq b₀)ᵀ, mul_vec_flatten, tensor_coordinate_dot_product]
    ext; simp [trdeg_of_surjective_eval_with_relation, add_mul, sub_mul, Matrix.mul_assoc]
  rw [t1, hb, mixed_monomial_coordinate, mixed_monomial_coordinate, vp, vp, homogeneous_eval_ne_zero_and_place, dou_100, dou_100, tr _ _ hμ, tr _ _ hμ, matrix_transform_commutes, ← Matrix.mul_sub, ← Matrix.mul_sub]
  have t2 := idempotent_ring_identity p1 q
  generalize repeated_block_matrix ι (prime_ideal_matrix_lift μ) = r at *
  generalize norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) = O at *
  generalize valuation_nat_eq_one_of_comap_eq v' - valuation_nat_eq_one_of_comap_eq (prime_ideal_matrix_lift (B K)) = W
  have c1 : ((1 - π') * valuation_nat_eq_one_of_comap_eq v')ᵀ * O = (valuation_nat_eq_one_of_comap_eq v')ᵀ * O * (1 - π') := by
    simp only [transpose_mul, transpose_sub, transpose_one, Matrix.mul_assoc, sub_mul, mul_sub, p2, one_mul, mul_one]
  have c2 : ((1 - r) * valuation_nat_eq_one_of_comap_eq v' - (π' + π' - 1) * ((1 + r) * valuation_nat_eq_one_of_comap_eq v'))ᵀ * O =
      (valuation_nat_eq_one_of_comap_eq v')ᵀ * O * (1 - r - (1 + r) * (π' + π' - 1)) := by
    have h_loc_3465 : ∀ z : Matrix _ (ι × ρ) ℂ, rᵀ * (O * z) = O * (r * z) := fun z => by rw [← mul_assoc, degree_factor, mul_assoc]
    rw [← Matrix.mul_assoc (_ - 1), ← Matrix.sub_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp only [transpose_mul, transpose_sub, transpose_add, transpose_one, mul_assoc, sub_mul, mul_sub, add_mul, mul_add,
      p2, degree_factor, h_loc_3465, one_mul, mul_one]
    abel
  have matrix_submodule_bound_combined := congrArg (fun z => (valuation_nat_eq_one_of_comap_eq v')ᵀ * O * z * W) t2
  rw [c1, c2]
  generalize π' + π' - 1 = β at *
  generalize 1 + r = r₁ at *
  generalize 1 - r - r₁ * β = a at *
  generalize 1 - π' = n at *
  generalize 1 - r * π' = z at *
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_zero,
    Nat.cast_ofNat, Int.cast_ofNat] at matrix_submodule_bound_combined ⊢
  linear_combination (norm := module) (1 / 4 : ℂ) • matrix_submodule_bound_combined

end SiegelGeometry.number_field_prime_condition_16
