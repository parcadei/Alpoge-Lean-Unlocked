import P.CoefficientEqMulExp_M15830

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.B
open Matrix Complex SiegelGeometry

variable {g r M : ℕ}

def projective_line_zero_count {κ : Type} (l : κ → ℤ) : κ → ℝ := fun i => (l i : ℝ)
def exists_integral_adjoint_separator (x y : power_series_order_ideal g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
def smul_aeval_mem_of_integral (x y : power_series_order_ideal g → ℤ) : ℤ := x ⬝ᵥ J (Fin g) ℤ *ᵥ y
def root_weight_of_positive_form (l : power_series_order_ideal g → ℤ) : ℤ := (l ∘ .inl) ⬝ᵥ (l ∘ .inr)
def reindex_sigma_of_admissible (c : FiniteRelationWitnesses g M) : power_series_order_ideal g → ℤ := fun i => (c i : ℕ)
def mem_zero_locus_iff (o : analytic_index_space r) : Fin r → ℤ := fun j => o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem reduction_coordinates_eq (o : analytic_index_space r) : coordinate_lift_mul_vec (exi_110 o) = projective_line_zero_count (mem_zero_locus_iff o) := by
  funext j
  rcases o with _ | p
  · simp [coordinate_lift_mul_vec, exi_110, projective_line_zero_count, mem_zero_locus_iff]
  · simp only [coordinate_lift_mul_vec, exi_110, projective_line_zero_count, mem_zero_locus_iff, Option.elim]; split_ifs <;> simp

theorem projective_map_mul_vec {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    projective_line_zero_count (A *ᵥ v) = exists_positive_trace_ratio (A.map Int.cast) *ᵥ projective_line_zero_count v := by
  ext i; simp [mulVec, dotProduct, projective_line_zero_count, exists_positive_trace_ratio]

theorem projective_line_zero_count_add {κ : Type} (a b : κ → ℤ) : projective_line_zero_count (a + b) = projective_line_zero_count a + projective_line_zero_count b := funext fun i => by simp [projective_line_zero_count]
theorem zero_count_int_smul {κ : Type} (k : ℤ) (a : κ → ℤ) : projective_line_zero_count (k • a) = (k : ℝ) • projective_line_zero_count a := funext fun i => by simp [projective_line_zero_count]

theorem projective_pairing_eq (a b : power_series_order_ideal g → ℤ) : exists_integral_adjoint_separator (projective_line_zero_count a) (projective_line_zero_count b) = smul_aeval_mem_of_integral a b := by
  simp [exists_integral_adjoint_separator, smul_aeval_mem_of_integral, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, projective_line_zero_count]

theorem adjoint_pairing_add_left (x y z : power_series_order_ideal g → ℝ) : exists_integral_adjoint_separator (x + y) z = exists_integral_adjoint_separator x z + exists_integral_adjoint_separator y z := add_dotProduct _ _ _
theorem pairing_add_right (x y z : power_series_order_ideal g → ℝ) : exists_integral_adjoint_separator x (y + z) = exists_integral_adjoint_separator x y + exists_integral_adjoint_separator x z := by rw [exists_integral_adjoint_separator, mulVec_add, dotProduct_add]; rfl
theorem adjoint_pairing_smul_left (t : ℝ) (x y : power_series_order_ideal g → ℝ) : exists_integral_adjoint_separator (t • x) y = t * exists_integral_adjoint_separator x y := smul_dotProduct _ _ _
theorem symplectic_pairing_smul_right (t : ℝ) (x y : power_series_order_ideal g → ℝ) : exists_integral_adjoint_separator x (t • y) = t * exists_integral_adjoint_separator x y := by rw [exists_integral_adjoint_separator, mulVec_smul, dotProduct_smul]; rfl
theorem pairing_skew_1 (x y : power_series_order_ideal g → ℝ) : exists_integral_adjoint_separator x y = -exists_integral_adjoint_separator y x := adjoint_separator_skew x y

theorem pairing_mul_skew_1 (γ : GermExpressionBound g) (x y : power_series_order_ideal g → ℝ) : exists_integral_adjoint_separator (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ x) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ y) = exists_integral_adjoint_separator x y := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  have e1 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := number_field_prime_condition_16.map_symplectic_matrix_real
  have e2 : toR (exists_derivation_over_algebraic_extension γ.1) = (Int.castRingHom ℝ).mapMatrix γ.1 := by ext i j; simp [toR, exists_derivation_over_algebraic_extension]
  rw [map_mul, map_mul, e1, show (Int.castRingHom ℝ).mapMatrix γ.1ᵀ = ((Int.castRingHom ℝ).mapMatrix γ.1)ᵀ from rfl,
    ← e2] at h
  rw [exists_integral_adjoint_separator, exists_integral_adjoint_separator, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

theorem complex_series_translation (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) (l : power_series_order_ideal g → ℤ) :
    complex_series_value τ (y + projective_line_zero_count l) = ex ((root_weight_of_positive_form l + (exists_integral_adjoint_separator (projective_line_zero_count l) y : ℂ)) / 2) * complex_series_value τ y := by
  have e : (fun i => (((y + projective_line_zero_count l) i : ℝ) : ℂ)) = (fun i => (y i : ℂ)) + number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero l := by
    funext i; simp [projective_line_zero_count, number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have e1 : box_divisibility_of_separation (projective_line_zero_count l) = number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero l ∘ .inl := by funext i; simp [box_divisibility_of_separation, projective_line_zero_count, number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have e2 : is_term_grouped_coefficients (projective_line_zero_count l) = number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero l ∘ .inr := by funext i; simp [is_term_grouped_coefficients, projective_line_zero_count, number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  rw [complex_transform_cast, complex_transform_cast, e, number_field_prime_condition_16.complex_function_transform_add_shift, number_field_prime_condition_16.exists_bounded_eliminant_of_invariant_family, number_field_prime_condition_16.cast_dot_product, number_field_prime_condition_16.symplectic_pairing_eq_dot_difference, ← determinant_product_equations_add, exists_integral_adjoint_separator, characteristic_locus_eq_local_eval, e1, e2, ← add_div]
  rfl

theorem series_pair_formula (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) : weight_lt_of_boundary_bound τ x y = ex (-(exists_integral_adjoint_separator x y : ℂ) / 2) * complex_series_value τ (x + y) := rfl

theorem boundary_weight_formula (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) (l : power_series_order_ideal g → ℤ) :
    weight_lt_of_boundary_bound τ (x + projective_line_zero_count l) y = ex ((root_weight_of_positive_form l + (exists_integral_adjoint_separator (projective_line_zero_count l) x : ℂ)) / 2) * weight_lt_of_boundary_bound τ x y := by
  rw [series_pair_formula, series_pair_formula, add_right_comm, complex_series_translation, ← mul_assoc, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add, adjoint_pairing_add_left, pairing_add_right]
  congr 2; push_cast; ring

theorem weight_translate (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) (l : power_series_order_ideal g → ℤ) :
    weight_lt_of_boundary_bound τ x (y + projective_line_zero_count l) = ex ((root_weight_of_positive_form l + (exists_integral_adjoint_separator (projective_line_zero_count l) y : ℂ)) / 2 + exists_integral_adjoint_separator (projective_line_zero_count l) x) * weight_lt_of_boundary_bound τ x y := by
  rw [series_pair_formula, series_pair_formula, ← add_assoc, complex_series_translation, ← mul_assoc, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add, pairing_add_right, pairing_add_right,
    pairing_skew_1 x (projective_line_zero_count l)]
  congr 2; push_cast; ring

theorem finite_relation_series_bound (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) (c : FiniteRelationWitnesses g M) : exi_113 M τ y c = weight_lt_of_boundary_bound τ ((M : ℝ)⁻¹ • projective_line_zero_count (reindex_sigma_of_admissible c)) y := by
  rw [exi_113]; congr 1; funext i; simp [projective_line_zero_count, reindex_sigma_of_admissible, div_eq_inv_mul]

theorem theta_translation_formula (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) (l : power_series_order_ideal g → ℤ) (c : FiniteRelationWitnesses g M) : exi_113 M τ (y + projective_line_zero_count l) c =
    ex ((root_weight_of_positive_form l + (exists_integral_adjoint_separator (projective_line_zero_count l) y : ℂ)) / 2 + (smul_aeval_mem_of_integral l (reindex_sigma_of_admissible c) : ℂ) / M) * exi_113 M τ y c := by
  rw [finite_relation_series_bound, finite_relation_series_bound, weight_translate, symplectic_pairing_smul_right, projective_pairing_eq]
  congr 2; push_cast; ring

theorem pairing_transform_similitude {γ : GermExpressionBound g} {τ τ' : WittCoordinateLift g} {s : ℂ} {h : power_series_order_ideal g → ℝ}
    (H : ∀ y, complex_series_value τ' (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ y) = s * weight_lt_of_boundary_bound τ h y) (x y : power_series_order_ideal g → ℝ) :
    weight_lt_of_boundary_bound τ' (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ x) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ y) = s * ex (-(exists_integral_adjoint_separator h x : ℂ) / 2) * weight_lt_of_boundary_bound τ (h + x) y := by
  rw [series_pair_formula, pairing_mul_skew_1, ← mulVec_add, H, series_pair_formula, series_pair_formula, add_assoc, pairing_add_right, adjoint_pairing_add_left, mul_left_comm, mul_assoc s,
    ← mul_assoc (ex _), ← mul_assoc (ex _), ← determinant_product_equations_add, ← determinant_product_equations_add]
  congr 3; push_cast; ring

theorem exists_admissible_representative_mod (hM : 0 < M) (a : power_series_order_ideal g → ℤ) : ∃ (c : FiniteRelationWitnesses g M) (l : power_series_order_ideal g → ℤ), a = reindex_sigma_of_admissible c + (M : ℤ) • l := by
  have hz : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun i => ⟨(a i % M).toNat, by
    have := Int.emod_lt_of_pos (a i) hz
    have := Int.emod_nonneg (a i) hz.ne'
    omega⟩, fun i => a i / M, funext fun i => ?_⟩
  show a i = ((a i % M).toNat : ℤ) + M * (a i / M)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz.ne'), Int.emod_add_mul_ediv]

theorem zero_count_div_add (hM : 0 < M) (a l : power_series_order_ideal g → ℤ) : (M : ℝ)⁻¹ • projective_line_zero_count (a + (M : ℤ) • l) = (M : ℝ)⁻¹ • projective_line_zero_count a + projective_line_zero_count l := by
  rw [projective_line_zero_count_add, zero_count_int_smul, smul_add, smul_smul, Int.cast_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]

theorem period_action_permutation (hL : padic_complex_absolute_value_hypothesis) (hM : 0 < M) (h2 : 2 ∣ M) (γ : GermExpressionBound g) : ∃ (π : FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) (n : FiniteRelationWitnesses g M → ℤ),
    ∀ τ ∈ exi_130 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y c,
      exi_113 M (arithmeticAction_1 γ.1 τ) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ y) (π c) = s * ex (n c / (4 * M)) * exi_113 M τ y c := by
  obtain ⟨e, -, he⟩ := hL g γ
  obtain ⟨k, hk⟩ := h2
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h_loc_9784 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  choose π l hπ using fun c : FiniteRelationWitnesses g M => exists_admissible_representative_mod hM (γ.1 *ᵥ (reindex_sigma_of_admissible c + (-k : ℤ) • e))
  have hinj : Function.Injective π := fun c c' h => by
    have e1 : γ.1 *ᵥ (reindex_sigma_of_admissible c - reindex_sigma_of_admissible c') = (M : ℤ) • (l c - l c') := by
      rw [show reindex_sigma_of_admissible c - reindex_sigma_of_admissible c' = reindex_sigma_of_admissible c + (-k : ℤ) • e - (reindex_sigma_of_admissible c' + (-k : ℤ) • e) by abel, mulVec_sub, hπ, hπ, h, smul_sub]; abel
    have e2 := congrArg (γ⁻¹.1 *ᵥ ·) e1
    simp only [mulVec_mulVec, mulVec_smul] at e2
    rw [show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), one_mulVec] at e2
    funext i
    have h1 := (c i).2
    have h2 := (c' i).2
    have h3 : ((c i : ℕ) : ℤ) - (c' i : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, congrFun e2 i⟩ (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun c =>
    -smul_aeval_mem_of_integral e (reindex_sigma_of_admissible c + (-k : ℤ) • e) - 2 * M * root_weight_of_positive_form (l c) - 2 * smul_aeval_mem_of_integral (l c) (reindex_sigma_of_admissible (π c)), fun τ hτ => ?_⟩
  obtain ⟨s, hs, H⟩ := he τ hτ
  refine ⟨s, hs, fun y c => ?_⟩
  have common_divisor_coordinates : (fun i => (e i : ℝ) / 2) = (2 : ℝ)⁻¹ • projective_line_zero_count e := funext fun i => by simp [projective_line_zero_count, div_eq_inv_mul]
  have h1 := pairing_transform_similitude H ((M : ℝ)⁻¹ • projective_line_zero_count (reindex_sigma_of_admissible c + (-k : ℤ) • e)) y
  have spe_100 : (2 : ℝ)⁻¹ • projective_line_zero_count e + (M : ℝ)⁻¹ • projective_line_zero_count (reindex_sigma_of_admissible c + (-k : ℤ) • e) = (M : ℝ)⁻¹ • projective_line_zero_count (reindex_sigma_of_admissible c) := by
    have : (M : ℝ) = 2 * k := by exact_mod_cast hk
    funext i
    simp only [projective_line_zero_count, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp; linear_combination (e i : ℝ) * this
  rw [mulVec_smul, show toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ projective_line_zero_count _ = _ from (projective_map_mul_vec γ.1 _).symm, common_divisor_coordinates, spe_100, adjoint_pairing_smul_left, symplectic_pairing_smul_right, projective_pairing_eq, hπ,
    zero_count_div_add hM, boundary_weight_formula, symplectic_pairing_smul_right, projective_pairing_eq, ← finite_relation_series_bound, ← finite_relation_series_bound] at h1
  have shifted_commutator_sandwich_eq_zero : ∀ a b c f : ℂ, a + b = c → s * ex c * f = ex a * (s * ex b * f) := fun a b c f e => by
    rw [← e, determinant_product_equations_add]; ring
  refine mul_left_cancel₀ (ex_pow_succ_ne_zero _) (h1.trans (shifted_commutator_sandwich_eq_zero _ _ _ _ ?_))
  push_cast; field_simp; ring

theorem evaluation_transform_of_equivariance (hL : padic_complex_absolute_value_hypothesis) (hF : analytic_continuation_hypothesis_1) (hM : 0 < M) (h4 : 4 ∣ M) {γ : GermExpressionBound g} (hc : congruent_at_prime (2 * M) γ.1 1) {τ : WittCoordinateLift g}
    (hτ : τ ∈ exi_130 g) {κ : ℂ} (hκ : number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) = κ • number_field_evaluation_estimate M τ) (y : power_series_order_ideal g → ℝ) :
    exi_113 M (arithmeticAction_1 γ.1 τ) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ y) = κ • exi_113 M τ y := by
  obtain ⟨e, he0, he⟩ := hL g γ
  obtain ⟨s, hs, H⟩ := he τ hτ
  obtain rfl : e = 0 := he0 fun i j => (dvd_mul_right 2 (M : ℤ)).trans (by exact_mod_cast hc i j)
  obtain ⟨k, hk⟩ := h4
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hz : (M : ℤ) = 4 * k := by exact_mod_cast hk
  choose A hA using hc
  have hγ : ∀ a, γ.1 *ᵥ a = a + (M : ℤ) • (2 : ℤ) • Matrix.of A *ᵥ a := fun a => by
    have : γ.1 = 1 + (M : ℤ) • (2 : ℤ) • Matrix.of A := by
      ext i j
      have := hA i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
      push_cast at this; linarith
    rw [this, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  generalize Matrix.of A = B at hγ
  have key : ∀ a w, ex ((smul_aeval_mem_of_integral (B *ᵥ a) a : ℂ) / M) * weight_lt_of_boundary_bound (arithmeticAction_1 γ.1 τ) ((M : ℝ)⁻¹ • projective_line_zero_count a) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ w) =
      s * weight_lt_of_boundary_bound τ ((M : ℝ)⁻¹ • projective_line_zero_count a) w := fun a w => by
    have h1 := pairing_transform_similitude H ((M : ℝ)⁻¹ • projective_line_zero_count a) w
    have e0 : (fun i => (((0 : power_series_order_ideal g → ℤ) i : ℤ) : ℝ) / 2) = 0 := funext fun i => by simp
    have e1 : root_weight_of_positive_form ((2 : ℤ) • B *ᵥ a) = 4 * root_weight_of_positive_form (B *ᵥ a) := by
      simp only [root_weight_of_positive_form, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [mulVec_smul, show toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ projective_line_zero_count _ = _ from (projective_map_mul_vec γ.1 _).symm, hγ, zero_count_div_add hM, boundary_weight_formula, e0,
      zero_add, show exists_integral_adjoint_separator 0 ((M : ℝ)⁻¹ • projective_line_zero_count a) = 0 from zero_dotProduct _, ofReal_zero, neg_zero, zero_div, ex_zero_2,
      mul_one, e1, zero_count_int_smul, adjoint_pairing_smul_left, symplectic_pairing_smul_right, projective_pairing_eq] at h1
    rw [← h1, ← one_mul (ex (_ / (M : ℂ))), ← quadratic_exp_invariant_int_shift (2 * root_weight_of_positive_form (B *ᵥ a)), ← determinant_product_equations_add]
    congr 2
    push_cast; field_simp; ring
  have szp_100 : ∀ a, weight_lt_of_boundary_bound (arithmeticAction_1 γ.1 τ) ((M : ℝ)⁻¹ • projective_line_zero_count a) 0 = κ * weight_lt_of_boundary_bound τ ((M : ℝ)⁻¹ • projective_line_zero_count a) 0 := fun a => by
    obtain ⟨c, l, rfl⟩ := exists_admissible_representative_mod hM a
    rw [zero_count_div_add hM, boundary_weight_formula, boundary_weight_formula, ← finite_relation_series_bound, ← finite_relation_series_bound, fiber_eq_zero_of_ne_zero, fiber_eq_zero_of_ne_zero, hκ, mul_left_comm]; rfl
  have hq : ∀ a, ex ((smul_aeval_mem_of_integral (B *ᵥ a) a : ℂ) / M) * κ = s := fun a => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((hF g 2 two_pos dvd_rfl τ hτ).1 ((M : ℝ)⁻¹ • projective_line_zero_count a))
    have eva_108 : weight_lt_of_boundary_bound τ ((M : ℝ)⁻¹ • projective_line_zero_count (a + (2 * k : ℤ) • reindex_sigma_of_admissible c)) 0 ≠ 0 := by
      have e2 : (M : ℝ)⁻¹ • projective_line_zero_count (a + (2 * k : ℤ) • reindex_sigma_of_admissible c) + 0 = ((2 : ℕ) : ℝ)⁻¹ • projective_line_zero_count (reindex_sigma_of_admissible c) + (M : ℝ)⁻¹ • projective_line_zero_count a := by
        have h0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        have : (M : ℝ) = 4 * k := by exact_mod_cast hk
        funext i
        simp only [projective_line_zero_count, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        push_cast; field_simp; linear_combination -(reindex_sigma_of_admissible c i : ℝ) * this
      rw [finite_relation_series_bound, series_pair_formula] at hc
      rw [series_pair_formula, e2]
      exact mul_ne_zero (ex_pow_succ_ne_zero _) (right_ne_zero_of_mul hc)
    have h1 := key (a + (2 * k : ℤ) • reindex_sigma_of_admissible c) 0
    rw [mulVec_zero, szp_100, ← mul_assoc] at h1
    rw [← mul_right_cancel₀ eva_108 h1]
    have h2 := pairing_mul_skew_1 γ (projective_line_zero_count a) (projective_line_zero_count (reindex_sigma_of_admissible c))
    rw [show toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ projective_line_zero_count a = _ from (projective_map_mul_vec γ.1 _).symm,
      show toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ projective_line_zero_count (reindex_sigma_of_admissible c) = _ from (projective_map_mul_vec γ.1 _).symm, hγ, hγ] at h2
    have h3 := (projective_pairing_eq (B *ᵥ (a + (2 * k : ℤ) • reindex_sigma_of_admissible c)) (a + (2 * k : ℤ) • reindex_sigma_of_admissible c)).symm
    rw [mulVec_add B, mulVec_smul B] at h3
    simp only [projective_line_zero_count_add, zero_count_int_smul, adjoint_pairing_add_left, pairing_add_right, adjoint_pairing_smul_left, symplectic_pairing_smul_right, pairing_skew_1 (projective_line_zero_count a) (projective_line_zero_count (B *ᵥ reindex_sigma_of_admissible c))] at h2 h3
    simp only [projective_pairing_eq] at h2 h3
    have h4 := congrArg ofReal h2
    have h5 := congrArg ofReal h3
    have abv_100 : (M : ℂ) = 4 * k := by exact_mod_cast hk
    push_cast at h4 h5
    rw [mulVec_add B, mulVec_smul B, h5, ← mul_one (ex (_ / (M : ℂ))),
      ← quadratic_exp_invariant_int_shift (smul_aeval_mem_of_integral (B *ᵥ reindex_sigma_of_admissible c) a - M * smul_aeval_mem_of_integral (B *ᵥ a) (B *ᵥ reindex_sigma_of_admissible c) + k * smul_aeval_mem_of_integral (B *ᵥ reindex_sigma_of_admissible c) (reindex_sigma_of_admissible c)), ← determinant_product_equations_add]
    congr 2
    push_cast; field_simp
    rw [abv_100] at h4 ⊢
    linear_combination (-1 / 4 : ℂ) * h4
  funext c
  have h1 := key (reindex_sigma_of_admissible c) y
  rw [← hq (reindex_sigma_of_admissible c), mul_assoc, ← finite_relation_series_bound, ← finite_relation_series_bound] at h1
  exact mul_left_cancel₀ (ex_pow_succ_ne_zero _) h1

end is_admissible_matrix.B
