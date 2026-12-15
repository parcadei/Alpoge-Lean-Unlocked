import P.ExistsIntermediateFieldWithIndepGenera_M47350
import P.TotalDegreeMulLeOfAddLe_M24563

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T.K
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 hiding com_124 bifiltration_and_deriv_compatibility_of_over prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
class CyclotomicBaseField where
  K : IntermediateField ℚ ℂ
  Q : ℕ
  un : ∀ z : ℂ, z ^ (2 * Q ^ 2) = 1 → z ∈ K
variable [κ : CyclotomicBaseField] {g : ℕ} {τ : WittCoordinateLift g} {s x y : ℂ} {B B' : ℝ}
def BoundedAlgebraicInteger (B : ℝ) (x : ℂ) : Prop := W.BoundedAlgebraicInteger B x ∧ x ∈ κ.K
theorem mono (h : BoundedAlgebraicInteger B x) (l : B ≤ B') : BoundedAlgebraicInteger B' x := ⟨W.IntegralLinearIndependence.mono h.1 l, h.2⟩
theorem exists_bounded_local_ideal_expansion : BoundedAlgebraicInteger B 0 := ⟨W.IntegralLinearIndependence.exists_bounded_local_ideal_expansion, zero_mem _⟩
theorem mul (h : BoundedAlgebraicInteger B x) (h' : BoundedAlgebraicInteger B' y) : BoundedAlgebraicInteger (B + B') (x * y) := ⟨W.IntegralLinearIndependence.mul h.1 h'.1, mul_mem h.2 h'.2⟩
theorem pow (h : BoundedAlgebraicInteger B x) (n : ℕ) : BoundedAlgebraicInteger (n * B) (x ^ n) := ⟨W.IntegralLinearIndependence.pow h.1 n, pow_mem h.2 n⟩
theorem bounded_algebraic_integer_sum {ι : Type} [Fintype ι] (f : ι → ℂ) (h : ∀ i, BoundedAlgebraicInteger B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    BoundedAlgebraicInteger (B' + B) (∑ i, f i) := ⟨T.bounded_algebraic_integer_sum f (fun i => (h i).1) hc, sum_mem fun i _ => (h i).2⟩
theorem bounded_integer_of_abs_le (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : BoundedAlgebraicInteger B n := ⟨T.bounded_integer_of_abs_le n h, intCast_mem _ n⟩
theorem bounded_algebraic_integer_pow (R k : ℕ) : BoundedAlgebraicInteger (k * R) ((R : ℂ) ^ k) := ⟨T.bounded_algebraic_integer_pow R k, pow_mem (natCast_mem _ R) k⟩
theorem scaled_correction_lift {z : ℂ} {n : ℕ} (d : n ∣ 2 * κ.Q ^ 2) (hn : 0 < n) (h : z ^ n = 1) : BoundedAlgebraicInteger 0 z :=
  ⟨T.scaled_correction_lift hn h, κ.un z (d.elim fun c e => by rw [e, pow_mul, h, one_pow])⟩
omit κ in
theorem ex_pow_eq_one_of_integral_mul {k : ℕ} {a : ℂ} (n : ℤ) (h : k * a = n) : ex a ^ k = 1 := by
  rw [← zpow_natCast, ← ex_zpow, Int.cast_natCast, h, quadratic_exp_invariant_int_shift]
theorem exists_integer_multiple_bounded_integral (q : ℚ) (n : ℤ) (h : 2 * κ.Q ^ 2 * q = n) : BoundedAlgebraicInteger 0 (ex q) := ⟨T.exists_integer_multiple_bounded_integral q, κ.un _ (ex_pow_eq_one_of_integral_mul n (by exact_mod_cast h))⟩
def box_parametrization_principle (s : ℂ) (B : ℝ) (τ : WittCoordinateLift g) : Prop := ∀ (y : power_series_order_ideal g → ℚ) (n : power_series_order_ideal g → ℤ), (∀ i, κ.Q * y i = n i) → BoundedAlgebraicInteger B (s * SiegelGeometry.exists_rational_intertwiner_of_weight_vanishing τ y)
theorem eve_101 (hτ : τ ∈ exi_130 g) (h : box_parametrization_principle s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, BoundedAlgebraicInteger 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) (hQ : κ.Q = R) (n : Fin g → ℤ)
    (ha : ∀ j, R * a j = n j) :
    BoundedAlgebraicInteger (2 * g * R + B) (R ^ g * s * ∑' w, F w * E τ (number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w - fun i => (a i : ℂ))) := by
  let y : (Fin g → Fin R) → power_series_order_ideal g → ℚ := fun k => Sum.elim (fun j => (valuation_subring_coordinate_criterion k j : ℚ) / R) a
  let q : (Fin g → Fin R) × (Fin g → Fin R) → ℚ := fun p => (∑ j, (a j / 2 - valuation_subring_coordinate_criterion p.2 j) * valuation_subring_coordinate_criterion p.1 j) / R
  have e : ∀ w, (R : ℂ) ^ g * s * (F w * E τ (number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w - fun i => (a i : ℂ))) =
      ∑ p, F (valuation_subring_coordinate_criterion p.2) * ex (q p) * (s * term τ (fun i => y p.1 i) w) := fun w => by
    rw [mul_mul_mul_comm, exists_admissible_scale_index hR hp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (ex _), E, term, ← determinant_product_equations_add, ← determinant_product_equations_add]
    congr 2
    change _ = _ + ((number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w - fun i => (a i : ℂ)) / 2 + _ + _)
    generalize (number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w - fun i => (a i : ℂ)) / 2 = t
    rw [add_comm, add_assoc, add_left_comm]
    congr 1
    simp only [q, y, dotProduct, Finset.sum_div, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [int_family_apply]
    ring
  rw [← tsum_mul_left, tsum_congr e, Summable.tsum_finsetSum fun p _ =>
    ((summable_norm_theta_term hτ _).of_norm.mul_left _).mul_left _]
  refine bounded_algebraic_integer_sum _ (fun p => ?_) (by convert exists_binomial_remainder R (2 * g) using 1 <;> simp [two_mul, pow_add])
  rw [tsum_mul_left, tsum_mul_left]
  simpa [theta_translate_eq_exp_mul, period_point_functional] using mul (mul (hF (valuation_subring_coordinate_criterion p.2)) (exists_integer_multiple_bounded_integral (q p) (∑ j, (n j - 2 * R * valuation_subring_coordinate_criterion p.2 j) * valuation_subring_coordinate_criterion p.1 j) (by
    simp only [q, hQ, Finset.sum_div, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rw [← ha]; field_simp)))
    (h (y p.1) (Sum.elim (valuation_subring_coordinate_criterion p.1) n) (by
      rw [hQ]; rintro (j | j)
      exacts [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hR.ne'), ha j]))
theorem exi_200 (hτ : τ ∈ exi_130 g) (h : box_parametrization_principle s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    (X D S : Matrix (Fin g) (Fin g) ℤ)
    (hX : X * D = ((N : ℤ) ^ 2) • 1) {τ' : WittCoordinateLift g} (h' : τ' ∈ exi_130 g)
    (e : τ' = ((N : ℂ) ^ 2)⁻¹ • ((number_field_prime_condition_16.com_124 X)ᵀ * τ * number_field_prime_condition_16.com_124 X + number_field_prime_condition_16.com_124 S)) (c : FiniteRelationWitnesses g M) :
    BoundedAlgebraicInteger (g * N + (2 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + B)) ((2 * N ^ 4 * M ^ 2 : ℕ) ^ g * s * number_field_evaluation_estimate M τ' c) := by
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have m0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inj : Function.Injective X.mulVec := fun a b hab => by
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := X) (fun h0 => ?_) (by rw [mulVec_sub, hab, sub_self]))
    have := congrArg det hX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact absurd this.symm (by positivity)
  rw [number_field_evaluation_estimate, theta_translate_eq_exp_mul, period_point_functional, split hN (summable_norm_theta_term h' _).of_norm, Finset.mul_sum]
  refine bounded_algebraic_integer_sum _ (fun r => ?_) (by simpa using exists_binomial_remainder N g)
  let u : (Fin g → ℤ) → Fin g → ℤ := fun m => (M : ℤ) • (valuation_subring_coordinate_criterion r + (N : ℤ) • m) - valuation_subring_coordinate_criterion (c ∘ .inr)
  let φ : (Fin g → ℤ) → ℂ := fun m => ex ((((u m ⬝ᵥ S *ᵥ u m + 2 * N ^ 2 * (u m ⬝ᵥ valuation_subring_coordinate_criterion (c ∘ .inl)) +
    N ^ 2 * (valuation_subring_coordinate_criterion (c ∘ .inr) ⬝ᵥ valuation_subring_coordinate_criterion (c ∘ .inl)) : ℤ) : ℚ) / (2 * N ^ 2 * M ^ 2) : ℚ))
  have h_loc_15064 : ∀ m v, φ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = φ m := fun m v => by
    obtain ⟨t, ht⟩ : ∃ t, u (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = u m + (2 * N ^ 2 * M ^ 2 : ℤ) • t :=
      ⟨(M * N : ℤ) • v, funext fun j => by simp [u]; ring⟩
    refine ex_eq_of_sub_even (t ⬝ᵥ S *ᵥ u m + u m ⬝ᵥ S *ᵥ t + 2 * N ^ 2 * M ^ 2 * (t ⬝ᵥ S *ᵥ t) + 2 * N ^ 2 * (t ⬝ᵥ valuation_subring_coordinate_criterion (c ∘ .inl))) ?_
    simp only [ht, add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have sh : ∀ m v, X *ᵥ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • D *ᵥ v) = X *ᵥ m + ((2 * N ^ 4 * M ^ 2 : ℕ) : ℤ) • v := fun m v => by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hX, smul_mulVec, one_mulVec, smul_smul]
    congr 2
    push_cast
    ring
  convert eve_101 hτ h (R := 2 * N ^ 4 * M ^ 2) (by positivity) (F := Function.extend X.mulVec φ 0) (fun w => ?_) (fun w v => ?_)
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) hQ (fun i => -(X *ᵥ u 0) i * (2 * N ^ 3 * M))
    (fun i => by push_cast; field_simp) using 2
  · refine Eq.trans (tsum_congr fun m => ?_) (inj.tsum_eq fun w hw => by_contra fun H => hw
      (mul_eq_zero_of_left (Function.extend_apply' φ (0 : (Fin g → ℤ) → ℂ) w H) _))
    have e1 : number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (valuation_subring_coordinate_criterion r + (N : ℤ) • m) - (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ .inr = (M : ℂ)⁻¹ • number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u m) := by
      ext j; simp [u, int_family_apply, valuation_subring_coordinate_criterion]; field_simp
    have e2 : ∀ f : Fin g → power_series_order_ideal g, (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ f = (M : ℂ)⁻¹ • number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (valuation_subring_coordinate_criterion (c ∘ f)) := fun f => by
      ext j; simp [int_family_apply, valuation_subring_coordinate_criterion]; field_simp
    have spe_100 : (number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (X *ᵥ m) - fun i => ((-((X *ᵥ u 0) i : ℚ) / (N * M) : ℚ) : ℂ)) = ((N : ℂ) * M)⁻¹ • number_field_prime_condition_16.com_124 X *ᵥ number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (u m) := by
      have : u m = u 0 + (N * M : ℤ) • m := funext fun j => by simp [u]; ring
      rw [complexify_matrix_mul_vec_eq, this, mulVec_add, mulVec_smul]
      ext j; simp [int_family_apply]; field_simp; ring
    rw [inj.extend_apply, E, spe_100, term, e1, e2, e2, ← determinant_product_equations_add, e]
    congr 1
    simp only [smul_mulVec, add_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec _ (number_field_prime_condition_16.com_124 X)ᵀ, vecMul_transpose, complexify_matrix_mul_vec_eq S, cast_dot_product]
    push_cast
    field_simp
    ring
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [inj.extend_apply]
      exact exists_integer_multiple_bounded_integral _ (_ * (4 * N ^ 6 * M ^ 2)) (by
        rw [hQ, Int.cast_mul, mul_comm, div_mul_eq_mul_div, mul_div_assoc]; congr 1; push_cast; field_simp; ring)
    · rw [Function.extend_apply' _ _ _ H]
      exact exists_bounded_local_ideal_expansion
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, h_loc_15064]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩
theorem exists_intermediate_field_with_indep_generators {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ exi_130 g) (s0 : s ≠ 0) (h : box_parametrization_principle s B τ)
    (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    {α : upper_half_plane_relation g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      BoundedAlgebraicInteger (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => number_field_evaluation_estimate M (upper_half_plane_action α τ) i ^ 2)
        (fun i => ((com_124 α).toBlocks₂₁ * τ + (com_124 α).toBlocks₂₂).det * number_field_evaluation_estimate M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : exists_derivation_over_algebraic_extension A = _⟩ := clear hd
  have sp : ∀ (α : upper_half_plane_relation g ℚ) (A : upper_half_plane_relation g ℤ), α ∈ symplecticGroup (Fin g) ℚ → exists_derivation_over_algebraic_extension A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => integral_matrix_transform_injective (by
    rw [germ_value_mul, germ_value_mul, matrix_extension_transpose, rational_matrix_int_smul, map_symplectic_form_rat_1, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := polynomial_growth_and_local_extension A (by positivity) (sp α A hα hA)
  obtain ⟨l1, exists_square_decomposition_of_quartic, -, exi_119⟩ := nondegenerate_matrix_conditions_hold g
  have hp := mul_mem (exists_square_decomposition_of_quartic γ).1 hα
  have hP : exists_derivation_over_algebraic_extension (γ.1 * A) = (N : ℚ) • (exists_derivation_over_algebraic_extension γ.1 * α) := by rw [germ_value_mul, hA, mul_smul_comm]
  have ha : α = exists_derivation_over_algebraic_extension γ⁻¹.1 * (exists_derivation_over_algebraic_extension γ.1 * α) := by
    rw [← mul_assoc, ← germ_value_mul, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [exists_derivation_over_algebraic_extension]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, exists_derivation_over_algebraic_extension γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have add_lt_of_lt_1 : ((N : ℂ)⁻¹ • (number_field_prime_condition_16.com_124 a)ᵀ) * ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 d) = 1 := by
    rw [smul_mul_smul_comm, ← complexify_transpose_1, ← map_mul, ad, number_field_prime_condition_16.complexify_matrix_rat_smul_1, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : com_124 p = fromBlocks ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 a) ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 b') 0 ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 d) := by
    have := congrArg com_124 hP
    rw [complexify_matrix_rat_smul_1, complexify_matrix_eq, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [number_field_prime_condition_16.complexify_quadratic_matrix_apply]
  have ap : upper_half_plane_action p τ = ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 a * τ + (N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 b') * ((N : ℂ)⁻¹ • (number_field_prime_condition_16.com_124 a)ᵀ) := by
    change ((com_124 p).toBlocks₁₁ * τ + (com_124 p).toBlocks₁₂) * ((com_124 p).toBlocks₂₁ * τ + (com_124 p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv add_lt_of_lt_1]
    simp
  obtain ⟨p1, -, p2⟩ := (exi_119 p hp).2 τ hτ
  have exi_145 : (com_124 α).toBlocks₂₁ * τ + (com_124 α).toBlocks₂₂ = den δ.1 (upper_half_plane_action p τ) * ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 d) := by
    rw [ha, of_real_matrix_mul_1, complexify_matrix_eq, ← fromBlocks_toBlocks (number_field_prime_condition_16.com_124 δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, add_lt_of_lt_1, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := exi_200 hτ h hN hM hQ aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, complexify_transpose_1, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := b.mono δ
  obtain ⟨t, t2, matrix_submodule_bound_combined⟩ := determinant_product_equations_of_fintype _ p1
  have d0 := ((exists_square_decomposition_of_quartic δ).2 _ p1).1
  have bracket_quadratic_form_le : 8 * M ^ 2 ∣ 2 * κ.Q ^ 2 := ⟨N ^ 8 * M ^ 2, by rw [hQ]; ring⟩
  replace h := fun i : FiniteRelationWitnesses g M => h (fun j => ((i j : ℕ) : ℚ) / M) (fun j => (i j : ℕ) * (2 * N ^ 4 * M)) fun j => by
    rw [hQ]; push_cast; field_simp
  have local_pair_relation : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [exi_145, ha, p2 _ (exists_square_decomposition_of_quartic δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (upper_half_plane_action p τ)).det = Δ at *
  have maximal_valuation_difference : (R : ℂ) ≠ 0 := by exact_mod_cast local_pair_relation.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [maximal_valuation_difference, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (bounded_algebraic_integer_pow N g) (scaled_correction_lift (z := t ^ 2 / Δ * ζ i ^ 2) bracket_quadratic_form_le (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, matrix_submodule_bound_combined]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), map_zeta_ratio_inv_action, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have exists_continuous_polynomial_divided_difference : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (exists_binomial_remainder N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (bounded_algebraic_integer_pow R (2 * g)) (bounded_integer_of_abs_le _ exists_continuous_polynomial_divided_difference)) (pow (h i) 2) using 1
      rw [Sum.elim_inr, show (number_field_prime_condition_16.com_124 d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, number_field_evaluation_estimate, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]
theorem all (entry_condition : 0 < κ.Q) (h : T.box_parametrization_principle s B τ) (m : ∀ i, s * number_field_evaluation_estimate κ.Q τ i ∈ κ.K) : box_parametrization_principle s B τ := fun y n e => ⟨h y, by
  have q0 : (κ.Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 entry_condition.ne'
  have bracket_quadratic_form_le : (κ.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 entry_condition.ne'
  choose r a u using fun i => show ∃ (r : Fin κ.Q) (a : ℤ), n i = (r : ℕ) + κ.Q * a from
    ⟨⟨(n i).natMod κ.Q, Int.natMod_lt entry_condition.ne'⟩, n i / κ.Q, (Int.emod_add_mul_ediv _ _).symm.trans
      (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg (n i) (by omega))).symm)⟩
  rw [show y = fun i => ((r i : ℕ) : ℚ) / κ.Q + a i from funext fun i => mul_left_cancel₀ q0 (by
    rw [e, u]; push_cast; field_simp), rational_shift_phase, mul_left_comm]
  refine mul_mem (κ.un _ (ex_pow_eq_one_of_integral_mul (∑ j, κ.Q * ((r (.inl j) : ℕ) * a (.inr j) - (r (.inr j) : ℕ) * a (.inl j) +
    κ.Q * (a (.inl j) * a (.inr j)))) ?_)) (m r)
  simp only [Finset.sum_div, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; field_simp⟩
end finite_scale_index.polynomial_differentiation_condition_1.T.K
