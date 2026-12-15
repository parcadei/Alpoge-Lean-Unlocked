import P.WeightedIrreducibilityBounds_M79674
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ scale_eq_1 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem exists_characteristic_shift (D : ApproximateRootTranslations Ω χ J Θ) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) : ∃ e : ι → ℤ,
    ((∀ m, χ (γ *ᵥ m) = χ m) → e = 0) ∧ ∀ m, χ (γ *ᵥ m) * χ m = ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) ((2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero e)) := by
  classical
  have n0 : ∀ m, χ m ≠ 0 := fun m => left_ne_zero_of_mul_eq_one (D.root_weight_of_positive_form m)
  let a : ι → ℤ := fun i => if χ (γ *ᵥ Pi.single i 1) * χ (Pi.single i 1) = 1 then 0 else 1
  refine ⟨(-Ω) *ᵥ a, fun h => ?_, fun m => ?_⟩
  · rw [show a = 0 from funext fun i => if_pos (by rw [h, D.root_weight_of_positive_form]), mulVec_zero]
  rw [← complexify_matrix_mul_vec_eq, ← mulVec_smul, D.form.exists_dual_coordinate_expansion]
  refine character_eq_exp_dot_product (φ := fun m => χ (γ *ᵥ m) * χ m) (fun m => mul_ne_zero (n0 _) (n0 _)) (fun x z => ?_) (fun i => ?_) m
  · obtain ⟨n, hn⟩ := adjoint_separator_integral Ω (integer_frequency_mem x) (integer_frequency_mem z)
    have h1 := D.bounded_eliminant_add (γ *ᵥ x) (γ *ᵥ z)
    rw [← complexify_matrix_mul_vec_eq, ← complexify_matrix_mul_vec_eq, quadratic_pairing_congruence, ← complexify_transpose_1, ← map_mul, ← map_mul, hγ, ← exists_integral_adjoint_separator, ← mulVec_add] at h1
    rw [mul_mul_mul_comm, h1, D.bounded_eliminant_add x z, mul_mul_mul_comm, ← determinant_product_equations_add, add_halves, hn, quadratic_exp_invariant_int_shift, one_mul]
  · simp only [a, Pi.smul_apply, int_family_apply]
    split_ifs with h
    · simp [h, ex_zero_2, -mulVec_single]
    · rw [(mul_self_eq_one_iff.1 (by rw [mul_mul_mul_comm, D.root_weight_of_positive_form, D.root_weight_of_positive_form, one_mul])).resolve_left h, ex, ← exp_pi_mul_I]
      congr 1; simp; ring
theorem exists_theta_multiplier (D : ApproximateRootTranslations Ω χ J Θ) (D' : ApproximateRootTranslations Ω χ J' scale_eq_1) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (blo_104 : bifiltration_and_deriv_compatibility_of_over γ * J = J' * bifiltration_and_deriv_compatibility_of_over γ) {x : ι → ℂ} (hx : ∀ m, χ (γ *ᵥ m) * χ m = ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) x)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, scale_eq_1 (com_124 γ *ᵥ y) = c * L Ω x Θ y := by
  have F := D.form
  have ha : (com_124 γ)ᵀ * com_124 Ω * com_124 γ = com_124 Ω := by rw [← complexify_transpose_1, ← map_mul, ← map_mul, hγ]
  have hl : ∀ m, L Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) (fun y => scale_eq_1 (com_124 γ *ᵥ y)) = χ (γ *ᵥ m) • fun y => scale_eq_1 (com_124 γ *ᵥ y) := fun m =>
    funext fun y => by rw [translate_comp_mul_vec ha, complexify_matrix_mul_vec_eq, D'.law]; rfl
  obtain ⟨c, hc⟩ := D.uniq _ (period_family_closed_under_translation F (period_family_comp_matrix ha (by rw [← transform_eq_complexification, ← map_mul, ← map_mul, blo_104]) D'.integral_of_derivation_valuation_bounds) (-x)) fun m => by
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.root_weight_of_positive_form (γ *ᵥ m))) ?_
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.root_weight_of_positive_form m)) ?_
    change _ • _ • _ = _ • _ • _
    rw [smul_comm (χ (γ *ᵥ m)) (χ m), ← map_smul (L Ω (-x)), ← hl, translation_comp_translation F, translation_comp_translation F, add_comm (-x)]
    simp only [smul_smul, ← mul_assoc, D.root_weight_of_positive_form, one_mul]
    rw [mul_comm (χ m), hx, ← determinant_product_equations_add, ← neg_one_smul ℂ x, separator_smul_left, separator_smul_right]
    congr 2; linear_combination (1 / 2) * F.commute_local_parameter_pow x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m)
  have e := congrArg (L Ω x) hc
  rw [translation_comp_translation F, add_neg_cancel, translation_zero_apply, ← neg_one_smul ℂ x, separator_smul_right, F.self, mul_zero, zero_div, ex_zero_2, one_smul, map_smul] at e
  refine ⟨c, fun h => D'.ne (funext fun y => ?_), congrFun e⟩
  simpa [h, (symplectic_block_bound F ha).2, -mul_neg] using congrFun e ((-(com_124 Ω * (com_124 γ)ᵀ * com_124 Ω)) *ᵥ y)
omit [DecidableEq ρ] in
theorem theta_matrix_compatibility.pull {ρ' : Type} [Fintype ρ'] (l : theta_matrix_compatibility Ω σ Θ scale_eq_1 u κ v v' s s' B C) (μ : Matrix ρ ρ' ℤ) :
    theta_matrix_compatibility Ω σ Θ scale_eq_1 u κ (v * prime_ideal_matrix_lift μ) (v' * prime_ideal_matrix_lift μ) ((prime_ideal_matrix_lift μ)ᵀ * s * prime_ideal_matrix_lift μ) ((prime_ideal_matrix_lift μ)ᵀ * s' * prime_ideal_matrix_lift μ) (fun K => B K * μ)
      fun K => μᵀ * C K * μ := fun N K a b m hm => by
  have d : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ ((prime_ideal_matrix_lift μ)ᵀ * X * prime_ideal_matrix_lift μ) *ᵥ m = (prime_ideal_matrix_lift μ *ᵥ m) ⬝ᵥ X *ᵥ prime_ideal_matrix_lift μ *ᵥ m := fun X => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]
  simp only [matrix_lift_mul, matrix_lift_transpose, ← Matrix.sub_mul, ← Matrix.mul_sub, d]
  simpa only [← mulVec_mulVec] using l N K a b _ (scaled_lift_mul_vec_mem μ hm)

def is_algebraic_of_mem_adjoin_1 {ι ρ R : Type} (y : ι × ρ → R) (j : ρ) (i : ι) : R := y (i, j)
def e721402 {ι R : Type} [Zero R] (j : ρ) (x : ι → R) (p : ι × ρ) : R := if p.2 = j then x p.1 else 0
def norm_sq_mul_pow_le_sum_of_squares {ι R : Type} [Zero R] (ρ : Type) [DecidableEq ρ] (X : Matrix ι ι R) : Matrix (ι × ρ) (ι × ρ) R :=
  blockDiagonal fun _ => X
def exists_uniform_valuation_bound_of_is_algebraic {ι : Type} (ρ : Type) [Fintype ρ] (Θ : (ι → ℂ) → ℂ) (y : ι × ρ → ℂ) : ℂ := ∏ j, Θ (is_algebraic_of_mem_adjoin_1 y j)
omit [DecidableEq ι] in
theorem block_mul_vec_apply_1 {R : Type} [CommRing R] (X : Matrix ι ι R) (y : ι × ρ → R) (j : ρ) : is_algebraic_of_mem_adjoin_1 (norm_sq_mul_pow_le_sum_of_squares ρ X *ᵥ y) j = X *ᵥ is_algebraic_of_mem_adjoin_1 y j := by
  ext i; simp [is_algebraic_of_mem_adjoin_1, norm_sq_mul_pow_le_sum_of_squares, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem normalized_inverse_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (X : Matrix ι ι R) :
    (norm_sq_mul_pow_le_sum_of_squares ρ X).map f = norm_sq_mul_pow_le_sum_of_squares ρ (X.map f) := blockDiagonal_map _ _ (map_zero f)
theorem matrix_transform_commutes (X : Matrix ι ι ℤ) : com_124 (norm_sq_mul_pow_le_sum_of_squares ρ X) = norm_sq_mul_pow_le_sum_of_squares ρ (com_124 X) := normalized_inverse_map (Int.castRingHom ℂ) X
theorem scalar_extension_commutes (X : Matrix ι ι ℤ) : bifiltration_and_deriv_compatibility_of_over (norm_sq_mul_pow_le_sum_of_squares ρ X) = norm_sq_mul_pow_le_sum_of_squares ρ (bifiltration_and_deriv_compatibility_of_over X) := normalized_inverse_map (Int.castRingHom ℝ) X
theorem transform_norm_commute (X : Matrix ι ι ℝ) : exists_nonzero_twisted_power_sum (norm_sq_mul_pow_le_sum_of_squares ρ X) = norm_sq_mul_pow_le_sum_of_squares ρ (exists_nonzero_twisted_power_sum X) := normalized_inverse_map ofRealHom X
omit [DecidableEq ι] in
theorem normalized_inverse_data_mul_2 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : norm_sq_mul_pow_le_sum_of_squares ρ X * norm_sq_mul_pow_le_sum_of_squares ρ Y = norm_sq_mul_pow_le_sum_of_squares ρ (X * Y) := (blockDiagonal_mul _ _).symm
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem arithmetic_bound_sq {R : Type} [CommRing R] (X : Matrix ι ι R) : (norm_sq_mul_pow_le_sum_of_squares ρ X)ᵀ = norm_sq_mul_pow_le_sum_of_squares ρ Xᵀ := blockDiagonal_transpose _
omit [Fintype ι] [Fintype ρ] in
theorem block_embedding_neg_one {R : Type} [CommRing R] : norm_sq_mul_pow_le_sum_of_squares ρ (-1 : Matrix ι ι R) = -1 :=
  (blockDiagonal_neg _).trans (congrArg _ blockDiagonal_one)
theorem product_pairing_eq_sum (x y : ι × ρ → ℂ) : exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares ρ Ω) x y = ∑ j, exists_integral_adjoint_separator Ω (is_algebraic_of_mem_adjoin_1 x j) (is_algebraic_of_mem_adjoin_1 y j) := by
  simp only [exists_integral_adjoint_separator, matrix_transform_commutes, ← block_mul_vec_apply_1]
  simp [dotProduct, Fintype.sum_prod_type_right, is_algebraic_of_mem_adjoin_1]
theorem ex_sum_le_sum {α : Type} (t : Finset α) (f : α → ℂ) : ex (∑ j ∈ t, f j) = ∏ j ∈ t, ex (f j) := by
  simp [ex, Finset.mul_sum, exp_sum]
theorem pairing_eq_prod_components (f : (ι → ℂ) → ℂ) (x y : ι × ρ → ℂ) : L (norm_sq_mul_pow_le_sum_of_squares ρ Ω) x (exists_uniform_valuation_bound_of_is_algebraic ρ f) y = ∏ j, L Ω (is_algebraic_of_mem_adjoin_1 x j) f (is_algebraic_of_mem_adjoin_1 y j) := by
  simp only [translation_operator_apply, Finset.prod_mul_distrib, ← ex_sum_le_sum, product_pairing_eq_sum, ← Finset.sum_div, Finset.sum_neg_distrib]; rfl
omit [Fintype ρ] in
theorem slice_single {ι R : Type} [Zero R] (j j' : ρ) (x : ι → R) : is_algebraic_of_mem_adjoin_1 (e721402 j x) j' = if j' = j then x else 0 := by
  ext i; simp only [is_algebraic_of_mem_adjoin_1, e721402]; split_ifs <;> rfl
theorem symplectic_pairing_blocks (j : ρ) (x : ι → ℂ) (y : ι × ρ → ℂ) : exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares ρ Ω) (e721402 j x) y = exists_integral_adjoint_separator Ω x (is_algebraic_of_mem_adjoin_1 y j) := by
  rw [product_pairing_eq_sum, Finset.sum_eq_single j (fun b _ h => by rw [slice_single, if_neg h, adjoint_separator_zero]) (by simp), slice_single, if_pos rfl]
theorem scaled_mem_iff_slices {ι ρ : Type} {c : ℂ} {y : ι × ρ → ℂ} : c • y ∈ adjoint_orbit_functions (ι × ρ) ↔ ∀ j, c • is_algebraic_of_mem_adjoin_1 y j ∈ adjoint_orbit_functions ι := by
  refine ⟨fun ⟨m, h⟩ j => ⟨is_algebraic_of_mem_adjoin_1 m j, funext fun i => congrFun h (i, j)⟩, fun h => ?_⟩
  choose m hm using h
  exact ⟨fun p => m p.2 p.1, funext fun p => congrFun (hm p.2) p.1⟩
theorem ApproximateRootTranslations.pow (D : ApproximateRootTranslations Ω χ J Θ) : ApproximateRootTranslations (norm_sq_mul_pow_le_sum_of_squares ρ Ω) (fun m => ∏ j, χ (is_algebraic_of_mem_adjoin_1 m j)) (norm_sq_mul_pow_le_sum_of_squares ρ J) (exists_uniform_valuation_bound_of_is_algebraic ρ Θ) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v wed_100 y => ?_⟩, fun m => funext fun y => ?_,
    Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩, fun f hf hl => ?_⟩
  · rw [arithmetic_bound_sq, D.form.ad_kernel_stable]; exact blockDiagonal_neg _
  · rw [normalized_inverse_data_mul_2, D.form.sq, block_embedding_neg_one]
  · rw [normalized_inverse_data_mul_2, D.sq, block_embedding_neg_one]
  · rw [scalar_extension_commutes, arithmetic_bound_sq, normalized_inverse_data_mul_2, normalized_inverse_data_mul_2, eq_neg_of_add_eq_zero_left D.sp]
    exact add_eq_zero_iff_eq_neg.2 (blockDiagonal_neg _)
  · simp only [← Finset.prod_mul_distrib, D.root_weight_of_positive_form, Finset.prod_const_one]
  · have : ∀ t : Finset ρ, complex_function_condition_2 fun y : ι × ρ → ℂ => ∏ j ∈ t, Θ (is_algebraic_of_mem_adjoin_1 y j) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using complex_function_condition_const 1
      | insert j t h ih =>
        have := (D.integral_of_derivation_valuation_bounds.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0).mul ih
        simp only [add_zero, Finset.prod_insert h] at this ⊢; exact this
    exact this _
  · rw [product_pairing_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_div, ex_sum_le_sum, exists_uniform_valuation_bound_of_is_algebraic, exists_uniform_valuation_bound_of_is_algebraic, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => D.integral_of_derivation_valuation_bounds.2 (is_algebraic_of_mem_adjoin_1 v j) (by rw [← block_mul_vec_apply_1, ← transform_norm_commute, wed_100]; rfl) _
  · rw [pairing_eq_prod_components, Pi.smul_apply, exists_uniform_valuation_bound_of_is_algebraic, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law (is_algebraic_of_mem_adjoin_1 m j)) _
  · have complex_linear_part_basis : ∀ (j : ρ) (x z : ι → ℂ), e721402 j (x + z) = e721402 j x + e721402 j z := fun j x z => by
      ext p; simp only [e721402, Pi.add_apply]; split_ifs <;> simp
    have h1 : ∀ (j : ρ) (w : ι × ρ → ℂ), is_algebraic_of_mem_adjoin_1 w j = 0 → ∃ c : ℂ, (fun z => f (e721402 j z + w)) = c • Θ := fun j w hw => by
      have e : ∀ z, is_algebraic_of_mem_adjoin_1 (e721402 j z + w) j = z := fun z => by
        ext i; simpa [is_algebraic_of_mem_adjoin_1, e721402] using congrFun hw i
      refine D.uniq _ ⟨hf.1.comp ⟨⟨e721402 j, complex_linear_part_basis j⟩, fun c x => by ext p; simp [e721402]⟩ w, fun v wed_100 z => ?_⟩
        fun m => translation_eigenvector_iff.2 fun z => ?_
      · have := hf.2 (e721402 j v) (by
          ext ⟨i, j'⟩
          refine congrFun (?_ : is_algebraic_of_mem_adjoin_1 (exists_nonzero_twisted_power_sum (norm_sq_mul_pow_le_sum_of_squares ρ J) *ᵥ e721402 j v) j' = I • is_algebraic_of_mem_adjoin_1 (e721402 j v) j') i
          rw [transform_norm_commute, block_mul_vec_apply_1, slice_single]; split_ifs <;> simp [wed_100]) (e721402 j z + w)
        rwa [symplectic_pairing_blocks, e, add_right_comm, ← complex_linear_part_basis] at this
      · have := translation_eigenvector_iff.1 (hl (e721402 j m)) (e721402 j z + w)
        rwa [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (e721402 j m) = e721402 j (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) by ext p; simp [e721402, int_family_apply], symplectic_pairing_blocks, e, add_right_comm, ← complex_linear_part_basis,
          Finset.prod_eq_single j (fun b _ h => by rw [slice_single, if_neg h, D.eliminant_zero]) (by simp), slice_single, if_pos rfl] at this
    have h2 : ∀ (y : ι × ρ → ℂ) (t : Finset ρ), f y * Θ y₀ ^ t.card =
        (f fun p => if p.2 ∈ t then y₀ p.1 else y p) * ∏ j ∈ t, Θ (is_algebraic_of_mem_adjoin_1 y j) := fun y t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t h ih =>
        obtain ⟨c, hc⟩ := h1 j (fun p => if p.2 = j then 0 else if p.2 ∈ t then y₀ p.1 else y p) (by ext; simp [is_algebraic_of_mem_adjoin_1])
        have a1 : (f fun p => if p.2 ∈ t then y₀ p.1 else y p) = c * Θ (is_algebraic_of_mem_adjoin_1 y j) :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [e721402, is_algebraic_of_mem_adjoin_1, e, h])) (congrFun hc _)
        have a2 : (f fun p => if p.2 ∈ insert j t then y₀ p.1 else y p) = c * Θ y₀ :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [e721402, e])) (congrFun hc _)
        rw [Finset.card_insert_of_notMem h, Finset.prod_insert h, pow_succ, ← mul_assoc, ih, a1, a2]; ring
    refine ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card ρ, funext fun y => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy)]
    simpa [exists_uniform_valuation_bound_of_is_algebraic] using h2 y Finset.univ
theorem lattice_congruence_preserved {N : ℕ} {X Y : Matrix ι ι ℤ} (h : ConjugatePeriodLattice N X Y) : ConjugatePeriodLattice N (norm_sq_mul_pow_le_sum_of_squares ρ X) (norm_sq_mul_pow_le_sum_of_squares ρ Y) :=
  conjugate_period_lattice_iff_local.2 (by rw [lie_representation_comparison, lie_representation_comparison, normalized_inverse_map, normalized_inverse_map, matrix_congruent_iff_map_eq.1 h])
theorem Val.pow (h : Val σ Θ scale_eq_1 u κ) : Val σ (exists_uniform_valuation_bound_of_is_algebraic ρ Θ) (exists_uniform_valuation_bound_of_is_algebraic ρ scale_eq_1) (fun N => norm_sq_mul_pow_le_sum_of_squares ρ (u N)) (κ ^ Fintype.card ρ) :=
  ⟨pow_ne_zero _ h.1, fun N K a b y hy => by
    simp only [exists_uniform_valuation_bound_of_is_algebraic, map_prod, h.2 N K a b _ (scaled_mem_iff_slices.1 hy _), Finset.prod_mul_distrib, matrix_transform_commutes, block_mul_vec_apply_1, Finset.prod_const,
      Finset.card_univ]⟩
theorem ThetaConjugacySystem.pow (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) : ThetaConjugacySystem (norm_sq_mul_pow_le_sum_of_squares ρ Ω) σ (exists_uniform_valuation_bound_of_is_algebraic ρ Θ) (exists_uniform_valuation_bound_of_is_algebraic ρ scale_eq_1) fun N => norm_sq_mul_pow_le_sum_of_squares ρ (u N) := by
  obtain ⟨κ, V⟩ := h.val
  refine ⟨fun N N' a b => lattice_congruence_preserved (h.cyclotomic_exponents_compatible N N' a b), fun N hN => (h.mul N hN).imp fun k a => ⟨a.1, ?_⟩, _, Val.pow V⟩
  rw [arithmetic_bound_sq, normalized_inverse_data_mul_2, normalized_inverse_data_mul_2, show k • norm_sq_mul_pow_le_sum_of_squares ρ Ω = norm_sq_mul_pow_le_sum_of_squares ρ (k • Ω) from (blockDiagonal_smul k _).symm]; exact lattice_congruence_preserved a.2
theorem power_mul_vec_low_sub {N : ℕ} {y y' : ι × ρ → ℂ} {c : ρ → ℂ} (h : ∀ j, theta_conjugation_relation Ω σ Θ scale_eq_1 u N (is_algebraic_of_mem_adjoin_1 y j) (is_algebraic_of_mem_adjoin_1 y' j) (c j)) :
    theta_conjugation_relation (norm_sq_mul_pow_le_sum_of_squares ρ Ω) σ (exists_uniform_valuation_bound_of_is_algebraic ρ Θ) (exists_uniform_valuation_bound_of_is_algebraic ρ scale_eq_1) (fun N => norm_sq_mul_pow_le_sum_of_squares ρ (u N)) N y y' (∏ j, c j) := fun x hx => by
  simp only [pairing_eq_prod_components, map_prod, h _ _ (scaled_mem_iff_slices.1 hx _), Finset.prod_mul_distrib, matrix_transform_commutes, block_mul_vec_apply_1]
theorem ThetaTranslationData.norm_power_sequence_bound (S : ThetaTranslationData Ω σ Θ scale_eq_1 u κ) : theta_transform_condition (norm_sq_mul_pow_le_sum_of_squares ρ Ω) σ (exists_uniform_valuation_bound_of_is_algebraic ρ Θ) (exists_uniform_valuation_bound_of_is_algebraic ρ scale_eq_1) fun N => norm_sq_mul_pow_le_sum_of_squares ρ (u N) := by
  intro N y p q a b hN hy hp hq h1 h2
  obtain ⟨χ', J', D'⟩ := S.D'
  choose x hx x0 using fun j => S.F.eval_ne_zero_iff_eventually N (y := is_algebraic_of_mem_adjoin_1 y j) fun i => hy (i, j)
  have col : ∀ {p a}, theta_conjugation_relation (norm_sq_mul_pow_le_sum_of_squares ρ Ω) σ (exists_uniform_valuation_bound_of_is_algebraic ρ Θ) (exists_uniform_valuation_bound_of_is_algebraic ρ scale_eq_1) (fun N => norm_sq_mul_pow_le_sum_of_squares ρ (u N)) (2 * N) y p a → ∀ j, ∃ c,
      theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) (is_algebraic_of_mem_adjoin_1 y j) (is_algebraic_of_mem_adjoin_1 p j) c := fun {p a} h j => by
    refine ⟨a * (∏ l ∈ Finset.univ.erase j, L Ω (com_124 (u (2 * (2 * N) ^ 2)) *ᵥ x l) scale_eq_1 (is_algebraic_of_mem_adjoin_1 p l)) /
      ∏ l ∈ Finset.univ.erase j, σ (L Ω (x l) Θ (is_algebraic_of_mem_adjoin_1 y l)), fun z hz => ?_⟩
    have e : ∀ l, is_algebraic_of_mem_adjoin_1 (fun r : ι × ρ => Function.update x j z r.2 r.1) l = Function.update x j z l := fun _ => rfl
    have := h (fun r => Function.update x j z r.2 r.1) (scaled_mem_iff_slices.2 fun l => by
      rw [e, Function.update_apply]; split_ifs; exacts [hz, hx l])
    simp only [pairing_eq_prod_components, map_prod, matrix_transform_commutes, block_mul_vec_apply_1, e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
      map_mul] at this
    have valuation_bound_polynomial_eval : ∀ F : ρ → (ι → ℂ) → ℂ, ∏ l ∈ Finset.univ.erase j, F l (Function.update x j z l) =
        ∏ l ∈ Finset.univ.erase j, F l (x l) := fun F =>
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [valuation_bound_polynomial_eval fun l w => σ (L Ω w Θ (is_algebraic_of_mem_adjoin_1 y l)), valuation_bound_polynomial_eval fun l w => L Ω (com_124 (u (2 * (2 * N) ^ 2)) *ᵥ w) scale_eq_1 (is_algebraic_of_mem_adjoin_1 p l)] at this
    rw [div_mul_eq_mul_div, eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero σ).2 (x0 l)), this]; ring
  choose c1 g1 using col h1
  choose c2 g2 using col h2
  choose w hw e _ using fun j => S.lift_unique_of_jacobian hN (fun i => hy (i, j)) (fun i => hp (i, j)) (fun i => hq (i, j)) (g1 j) (g2 j)
  have wed_100 : (fun r : ι × ρ => w r.2 r.1) ∈ adjoint_orbit_functions (ι × ρ) := by
    rw [← one_smul ℂ (fun r : ι × ρ => w r.2 r.1)]; exact scaled_mem_iff_slices.2 fun j => by rw [one_smul]; exact hw j
  obtain rfl : q = p + (2 * N : ℂ) • fun r : ι × ρ => w r.2 r.1 := funext fun r => congrFun (e r.2) r.1
  exact ⟨_, wed_100, rfl, (h2.const (h1.shift D'.pow wed_100) ⟨fun r => x r.2 r.1, scaled_mem_iff_slices.2 hx, by
    rw [pairing_eq_prod_components]; exact Finset.prod_ne_zero_iff.2 fun j _ => x0 j⟩).2⟩
def valuation_nat_eq_one_of_comap_eq {ι ρ R : Type} (X : Matrix ι ρ R) : Matrix (ι × ρ) Unit R := Matrix.of fun p _ => X p.1 p.2
def trdeg_of_surjective_eval_with_relation {R : Type} [CommRing R] (X : Matrix ρ ρ R) : Matrix Unit Unit R := Matrix.of fun _ _ => X.trace
theorem theta_matrix_compatibility.pow (l : theta_matrix_compatibility Ω σ Θ scale_eq_1 u κ v v' s s' B C) : theta_matrix_compatibility (norm_sq_mul_pow_le_sum_of_squares ρ Ω) σ (exists_uniform_valuation_bound_of_is_algebraic ρ Θ) (exists_uniform_valuation_bound_of_is_algebraic ρ scale_eq_1) (fun N => norm_sq_mul_pow_le_sum_of_squares ρ (u N))
    (κ ^ Fintype.card ρ) (valuation_nat_eq_one_of_comap_eq v) (valuation_nat_eq_one_of_comap_eq v') (trdeg_of_surjective_eval_with_relation s) (trdeg_of_surjective_eval_with_relation s') (fun K => valuation_nat_eq_one_of_comap_eq (B K)) fun K => trdeg_of_surjective_eval_with_relation (C K) := fun N K a b m hm => by
  have e1 : ∀ (X : Matrix ι ρ ℂ) j, is_algebraic_of_mem_adjoin_1 (valuation_nat_eq_one_of_comap_eq X *ᵥ m) j = X *ᵥ Pi.single j (m ()) := fun X j => by
    ext i; simp [is_algebraic_of_mem_adjoin_1, valuation_nat_eq_one_of_comap_eq, mulVec, dotProduct, Pi.single_apply]
  have e2 : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ trdeg_of_surjective_eval_with_relation X *ᵥ m = ∑ j, Pi.single j (m ()) ⬝ᵥ X *ᵥ Pi.single j (m ()) := fun X => by
    simp [trdeg_of_surjective_eval_with_relation, mulVec, dotProduct, Pi.single_apply, trace, Finset.mul_sum, Finset.sum_mul]
  have spe_100 : trdeg_of_surjective_eval_with_relation s' - prime_ideal_matrix_lift (trdeg_of_surjective_eval_with_relation (C K)) = trdeg_of_surjective_eval_with_relation (s' - prime_ideal_matrix_lift (C K)) := by ext; simp [trdeg_of_surjective_eval_with_relation, prime_ideal_matrix_lift, trace]
  obtain ⟨n, hn⟩ := hm
  convert power_mul_vec_low_sub (y := valuation_nat_eq_one_of_comap_eq v *ᵥ m) (y' := valuation_nat_eq_one_of_comap_eq (v' - prime_ideal_matrix_lift (B K)) *ᵥ m) fun j => (e1 _ j).symm ▸ (e1 _ j).symm ▸
    l N K a b (Pi.single j (m ())) ⟨Pi.single j (n ()), by
      ext i; by_cases h : i = j <;> simp [int_family_apply, h]; exact congrFun hn ()⟩ using 1
  · rfl
  beta_reduce
  rw [spe_100, e2, e2, product_pairing_eq_sum, show prime_ideal_matrix_lift (valuation_nat_eq_one_of_comap_eq (B K)) = valuation_nat_eq_one_of_comap_eq (prime_ideal_matrix_lift (B K)) from rfl]
  simp only [e1, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← map_prod, ← ex_sum_le_sum, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.prod_const, Finset.card_univ]

end SiegelGeometry.number_field_prime_condition_16
