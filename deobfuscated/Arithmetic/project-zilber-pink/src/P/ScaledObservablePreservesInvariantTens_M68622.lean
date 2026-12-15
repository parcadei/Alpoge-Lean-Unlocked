import P.EvenHeightInequalities_M73985
import P.DetMonoOfPosSemidefSub_M79382
import P.ExistsFiniteLevelTransforms_M89253
import P.DistLeOfRareResidueError_M96084

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.W
open Matrix
open SiegelGeometry.N (dist_le_of_rare_residue_error)

def CompatibleLevelCorrespondences (c : ℝ) (n : ℕ) : Prop := 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), SiegelGeometry.DifferentialHeightData c ((SiegelGeometry.real_matrix_of_int P.1)ᵀ * Q * SiegelGeometry.real_matrix_of_int P.1) χ
open SiegelGeometry finite_scale_index.R in
theorem compatible_levels_of_reduced_periods (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {n : ℕ} {c : ℝ} (hc : 0 < c) (H : ∀ τ ∈ exi_130 n, ∃ γ : GermExpressionBound n, Med_100 c (arithmeticAction_1 γ.1 τ)) : CompatibleLevelCorrespondences c n := by
  refine ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have matrix_tuple_value := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ exi_130 n :=
    ⟨((show (t • Q).IsSymm from matrix_tuple_value.1).map _).smul _, im.symm ▸ matrix_tuple_value⟩
  obtain ⟨γ, ⟨auxiliary_polynomial_substitution_1, self_adjoint_lie_projection_reindex⟩, r1, r2, add_le_mul_add_div, -⟩ := H _ hτ
  have x := (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((arithmeticAction_1 γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := self_adjoint_lie_projection_reindex.1
  generalize arithmeticAction_1 γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over (fromBlocks A B C D) = fromBlocks (real_matrix_of_int A) (real_matrix_of_int B) (real_matrix_of_int C) (real_matrix_of_int D) from fromBlocks_map _ _ _ _ _,
    complex_of_rooted_direction_system, complex_of_rooted_direction_system, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at add_le_mul_add_div
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_loc_7414 := self_adjoint_lie_projection_reindex.det_pos.ne'.isUnit
  have s1 : real_matrix_of_int B * (real_matrix_of_int C)ᵀ + -(real_matrix_of_int A * (real_matrix_of_int D)ᵀ) = -1 := by
    have := congrArg number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : real_matrix_of_int D * (real_matrix_of_int C)ᵀ + -(real_matrix_of_int C * (real_matrix_of_int D)ᵀ) = 0 := by
    have := congrArg number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : real_matrix_of_int D * (t • Q)⁻¹ * (real_matrix_of_int D)ᵀ + real_matrix_of_int C * (t • Q) * (real_matrix_of_int C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (real_matrix_of_int D)ᵀ - x.2.2.2 * (real_matrix_of_int C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ real_matrix_of_int C i j ^ 2 := by
      simpa [real_matrix_of_int] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => real_matrix_of_int C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (real_matrix_of_int C i))
    have a3 : 0 ≤ (real_matrix_of_int D * (t • Q)⁻¹ * (real_matrix_of_int D)ᵀ) i i := (matrix_tuple_value.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have le_one_sub_inv_mul : (real_matrix_of_int C * (t • Q) * (real_matrix_of_int C)ᵀ) i i = t * (real_matrix_of_int C i ⬝ᵥ Q *ᵥ real_matrix_of_int C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have iterate_two_pow_le_ack := congrFun (congrFun S i) i
    have iterate_ack_le_higher_ack := add_le_mul_add_div (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_loc_7414, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at iterate_ack_le_higher_ack
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans iterate_ack_le_higher_ack
    rw [Matrix.add_apply, le_one_sub_inv_mul] at iterate_two_pow_le_ack
    have iterate_ack_six_le_ack_eight : t * l ≤ Y⁻¹ i i := by nlinarith
    have hierarchy_le_of_domain_vector := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left iterate_ack_six_le_ack_eight (mul_nonneg (sq_nonneg c) (this.le.trans iterate_ack_six_le_ack_eight))]
  have z : real_matrix_of_int (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have ist_101 : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have ite_101 : real_matrix_of_int D * (real_matrix_of_int A)ᵀ = 1 := (real_matrix_of_int_mul D Aᵀ).symm.trans (ist_101 ▸ map_one number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over)
  have y : real_matrix_of_int A * Q * (real_matrix_of_int A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (real_matrix_of_int A) h_loc_7414]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ matrix_tuple_value.det_pos.ne'.isUnit, mul_assoc, ite_101, mul_one]
  have inu_100 := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 ist_101, ist_101⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos inu_100 (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos inu_100, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) inu_100.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (add_le_mul_add_div m) inu_100.le
theorem invariant_subspace_isometry (pow_100 : SiegelGeometry.N.reduced_period_matrix_criterion) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (n : ℕ) : CompatibleLevelCorrespondences (1 / dist_le_of_rare_residue_error n) n := compatible_levels_of_reduced_periods exists_square_decomposition_of_quartic
  (one_div_pos.2 (Nat.cast_pos.2 (by unfold dist_le_of_rare_residue_error; positivity))) fun τ m => ((pow_100 n).1 τ m).imp fun _ => (pow_100 n).2 _
open finite_scale_index finite_scale_index.polynomial_differentiation_condition_1 in
theorem weighted_residue_tensor_bound {n : ℕ} {c₀ : ℝ} (h : CompatibleLevelCorrespondences c₀ n) : weighted_residue_bound.preserves_invariant_tensors (((n + 1) * (c₀⁻¹ + 1)) ^ (2 * n + 1)) n := by
  obtain ⟨hc₀, hW⟩ := h
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have h_lt_272 : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have harnack_imaginary_part : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have polynomial_differentiation : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have analytic_germ_condition_holds : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (polynomial_differentiation j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have h_mem_853 : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ harnack_imaginary_part hk
  have hc1 : 1 ≤ c := one_le_pow₀ harnack_imaginary_part
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ h_lt_272.le hac j).trans (h_mem_853 j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (polynomial_differentiation j hj) j).trans (h_mem_853 j (by omega))
  have binary_cubic_covariant : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (analytic_germ_condition_holds j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := h_mem_853 _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using h_mem_853 1 (by omega))
  refine ⟨hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, chart_zero, h_ne_zero_699⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, h_loc_11380⟩ := exists_monotone_differential_height Q P0 chart_zero h_ne_zero_699
  exact ⟨P, χ, hmono, differential_height_mono (inv_nonneg.2 (by linarith)) hci h_loc_11380,
    differential_height_of_pos_def hc₀ hc1 H1 H2 binary_cubic_covariant Q hQ P χ hmono h_loc_11380⟩
def scaled_observable_family (n : ℕ) : ℕ := ((n + 1) * (dist_le_of_rare_residue_error n + 1)) ^ (2 * n + 1)
theorem scaled_observable_preserves_invariant_tensors (g_of_lefschetz_and_symmetric_operators : SiegelGeometry.N.reduced_period_matrix_criterion) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (n : ℕ) : weighted_residue_bound.preserves_invariant_tensors (scaled_observable_family n) n := by
  have := weighted_residue_tensor_bound (invariant_subspace_isometry g_of_lefschetz_and_symmetric_operators exists_square_decomposition_of_quartic n)
  rw [one_div, inv_inv] at this
  exact_mod_cast this
end PolynomialMethods.W
namespace finite_scale_index.joint_observable_filtration
open Matrix Module NumberField finite_scale_index.L finite_scale_index.E.ArithmeticCoordinates_2
open W (valuative_differential_condition matrix_sequence_congruence)
theorem _root_.PolynomialMethods.W.exists_finite_level_transforms (n : ℕ) (D : IsHypersurfacePresentation) (X : ℕ) (hn : D.n ≤ n) (s : valuative_differential_condition D) (hX : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X) :
    PolynomialMethods.weighted_residue_bound.FiniteReductionBounds ((1 + (2 * (n * n) + 2) * (n * n)) * 2) D X := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (eval_two_relation_of_algebraic_coefficients D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (mul_comm_of_special_dimension D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := det_eq_schur_complement_of_one s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : matrix_sequence_congruence D = eval_two_relation_of_algebraic_coefficients D.L ℚ := Set.ext fun _ => chain_matrix_conditions_iff_descends.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* transform_compatible D.n ℚ), ∀ ω, ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨eval_two_relation_of_algebraic_coefficients D.L ℚ, f.toField, (eval_two_relation_of_algebraic_coefficients D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : transform_compatible D.n ℤ →+* transform_compatible D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have sum_imaginary_smul_eq : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have exists_unimodular_congr_lower_bound_of_diag : z (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun q => killing_det_ne_zero (R := ℚ) D.mem (by rw [← exists_unimodular_congr_lower_bound_of_diag, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((scaled_mul_mem_filtration D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (scaled_mul_mem_filtration D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := exists_integral_trace_representative ρ (sum_imaginary_smul_eq (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, chain_matrix_conditions_iff_descends.1 (m x), mul_assoc, chain_matrix_conditions_iff_descends.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, chain_matrix_conditions_iff_descends.1 (m ξ), mul_assoc, ← ad_rat_cast (m ξ), ← dot_killing_mul_vec_eq_trace_2, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(scaled_mul_mem_filtration D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (scaled_mul_mem_filtration D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have exists_monic_division_degree_bound := Int.natAbs_le_of_dvd_ne_zero (discriminant_dvd_pow_finrank _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ sum_imaginary_smul_eq A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at exists_monic_division_degree_bound
  obtain ⟨b, hb⟩ := finitary_prime_condition.EventuallyRingHom.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (eval_two_relation_of_algebraic_coefficients D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((scaled_mul_mem_filtration D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ eval_two_relation_of_algebraic_coefficients D.L ℝ := r ▸ special_dimension_map_mem (m _)
  obtain ⟨P, P', d, u, q, w⟩ := exists_quadratic_lie_separator (Q := D.exists_exponential_summability y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * T := exists_endomorphism_of_transcendence_basis fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mul_vec_pairing_self_adjoint c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (chain_matrix_conditions_iff_descends.1 c y) 2).smul_right (2 : ℝ))
    rw [IsHypersurfacePresentation.exists_exponential_summability, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings, polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings, q, w, pow_mul]
  refine conjugate_diagonal_quadratic_le u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := exists_embedding_of_diagonal_entry ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast exists_uniform_auxiliary_threshold rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) exists_monic_division_degree_bound)
end finite_scale_index.joint_observable_filtration
