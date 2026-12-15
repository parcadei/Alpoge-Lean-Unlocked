import P.TaggedMatrixPreservation_M38515

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q.FiniteSpan
open Matrix Complex finite_scale_index ArithmeticMatrix
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization stacked_period_matrix)
open is_admissible_matrix (spe_100 low)
variable {g r : ℕ}

def η (g r : ℕ) : Fin (g + r) → ℤ := Fin.append (fun _ => 0) fun _ => 1
def ω (g r : ℕ) : power_series_order_ideal (g + r) → ℤ := Sum.elim (η g r) fun i => -η g r i
theorem lift_coordinate_factor (i : Fin g) : η g r (Fin.castAdd r i) = 0 := Fin.append_left _ _ i
theorem eta_nat_add (j : Fin r) : η g r (Fin.natAdd g j) = 1 := Fin.append_right _ _ j
theorem omega_inl_1 (i : Fin (g + r)) : ω g r (.inl i) = η g r i := rfl
theorem omega_inr_eq_neg_eta (i : Fin (g + r)) : ω g r (.inr i) = -η g r i := rfl
theorem omega_inl (i : power_series_order_ideal g) : ω g r (spe_100 g r (.inl i)) = 0 := by
  rcases i with i | i
  exacts [lift_coordinate_factor i, neg_eq_zero.2 (lift_coordinate_factor i)]
theorem weight_middle_variable (j : Fin r) : ω g r (spe_100 g r (.inr (.inl j))) = 1 := eta_nat_add j
theorem weight_inr_inr (j : Fin r) : ω g r (spe_100 g r (.inr (.inr j))) = -1 := congrArg Neg.neg (eta_nat_add j)
theorem relation_sum_vanishes_iff : -is_admissible_matrix.quotient_curve_label g r = diagonal fun a => (ω g r a : ℚ) := by
  ext a b
  obtain ⟨a, rfl⟩ := (spe_100 g r).surjective a
  obtain ⟨b, rfl⟩ := (spe_100 g r).surjective b
  rw [diagonal_apply]
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [is_admissible_matrix.quotient_curve_label, is_admissible_matrix.bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, omega_inl, weight_middle_variable, weight_inr_inr, one_apply]
  split_ifs <;> simp

section
variable {K : Type} [Field K] {s t : K}
def transfer_derivation_bounds (t : K) : upper_half_plane_relation (g + r) K := diagonal fun a => t ^ ω g r a
theorem transfer_bound_mul (h : s * t = 1) : (transfer_derivation_bounds s : upper_half_plane_relation (g + r) K) * transfer_derivation_bounds t = 1 := by
  simp only [transfer_derivation_bounds, diagonal_mul_diagonal, ← mul_zpow, h, _root_.one_zpow, diagonal_one]
def exists_alg_equiv_of_fixed_values (t : K) : upper_half_plane_relation (g + r) K →ₗ[K] upper_half_plane_relation (g + r) K := LinearMap.mulLeftRight K (transfer_derivation_bounds t, transfer_derivation_bounds t⁻¹)
theorem lie_target_unique (A : upper_half_plane_relation (g + r) K) : exists_alg_equiv_of_fixed_values t A = transfer_derivation_bounds t * A * transfer_derivation_bounds t⁻¹ := LinearMap.mulLeftRight_apply _ _ _
theorem blo_104 : (transfer_derivation_bounds t : upper_half_plane_relation (g + r) K) * J _ K = J _ K * transfer_derivation_bounds t⁻¹ := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [transfer_derivation_bounds, J, omega_inl_1, omega_inr_eq_neg_eta, one_apply, e]
theorem hei_109 (j : Fin r) : transfer_derivation_bounds t *ᵥ low K g j = t • low K g j := funext fun a => by
  rw [transfer_derivation_bounds, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases e : a = .inl (Fin.natAdd g j)
  · rw [e, omega_inl_1, eta_nat_add, zpow_one]
  · rw [low, Pi.single_eq_of_ne e, mul_zero, mul_zero]
variable (h : t ≠ 0)
include h
theorem weighted_conjugation_apply_1 (A : upper_half_plane_relation (g + r) K) (a b) : exists_alg_equiv_of_fixed_values t A a b = t ^ (ω g r a - ω g r b) * A a b := by
  rw [lie_target_unique, transfer_derivation_bounds, transfer_derivation_bounds, mul_diagonal, diagonal_mul, zpow_sub₀ h, _root_.inv_zpow, div_eq_mul_inv, mul_right_comm]
theorem local_matrix_data_mul_1 (A C : upper_half_plane_relation (g + r) K) : exists_alg_equiv_of_fixed_values t (A * C) = exists_alg_equiv_of_fixed_values t A * exists_alg_equiv_of_fixed_values t C := by
  simp only [lie_target_unique, mul_assoc]
  rw [← mul_assoc (transfer_derivation_bounds t⁻¹) (transfer_derivation_bounds t), transfer_bound_mul (inv_mul_cancel₀ h), one_mul]
theorem subspace_image_inverse (A : upper_half_plane_relation (g + r) K) : exists_alg_equiv_of_fixed_values t⁻¹ (exists_alg_equiv_of_fixed_values t A) = A := Matrix.ext fun a b => by
  rw [weighted_conjugation_apply_1 (inv_ne_zero h), weighted_conjugation_apply_1 h, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ h, _root_.one_zpow, one_mul]
end

theorem exists_bounded_integral_realization {t : ℚ} (h : t ≠ 0) {A : upper_half_plane_relation (g + r) ℚ} (p : is_admissible_matrix.rational_block_condition A) : is_admissible_matrix.rational_block_condition (exists_alg_equiv_of_fixed_values t A) := by
  obtain ⟨a, c, b⟩ := p
  refine ⟨?_, c, fun j => ?_⟩
  · have u : ∀ s : ℚ, (transfer_derivation_bounds s : upper_half_plane_relation (g + r) ℚ)ᵀ = transfer_derivation_bounds s := fun s => diagonal_transpose _
    have v := blo_104 (g := g) (r := r) (t := t⁻¹)
    have := congrArg (fun X => transfer_derivation_bounds t⁻¹ * X * transfer_derivation_bounds t⁻¹) a
    rw [inv_inv] at v
    simp only [mul_add, add_mul, mul_zero, zero_mul] at this
    rw [PlaceSpecialization, lie_target_unique, transpose_mul, transpose_mul, u, u, ← this, mul_assoc, mul_assoc, blo_104, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), ← v]
    simp only [mul_assoc]
  · rw [lie_target_unique, ← mulVec_mulVec, ← mulVec_mulVec, hei_109, mulVec_smul, b, mulVec_smul, mulVec_smul, hei_109, smul_comm c, inv_smul_smul₀ h]
theorem complexification_preserves_subspace_action {t : ℚ} (h : t ≠ 0) (A : upper_half_plane_relation (g + r) ℚ) : is_admissible_matrix.toC (exists_alg_equiv_of_fixed_values t A) = exists_alg_equiv_of_fixed_values (t : ℂ) (is_admissible_matrix.toC A) := Matrix.ext fun a b => by
  rw [weighted_conjugation_apply_1 (Rat.cast_ne_zero.2 h), is_admissible_matrix.toC, is_admissible_matrix.toC, map_apply, map_apply, weighted_conjugation_apply_1 h]
  push_cast
  rfl

section
variable {s t : ℂ} {T : WittCoordinateLift (g + r)}
def scaled_from_cols_weight_le (t : ℂ) (T : WittCoordinateLift (g + r)) : WittCoordinateLift (g + r) := of fun i j => t ^ η g r i * T i j * t ^ η g r j
theorem scale_inverse_cancel (h : s * t = 1) : scaled_from_cols_weight_le s (scaled_from_cols_weight_le t T) = T := Matrix.ext fun i j => by
  have e : ∀ k : ℤ, s ^ k * t ^ k = 1 := fun k => by rw [← mul_zpow, h, _root_.one_zpow]
  simp only [scaled_from_cols_weight_le, of_apply]
  linear_combination (T i j * (s ^ η g r j * t ^ η g r j)) * e (η g r i) + T i j * e (η g r j)
theorem exists_iterate_close_to_constant (m : T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) : scaled_from_cols_weight_le t T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r := ⟨Matrix.ext fun i j => by
  simp only [scaled_from_cols_weight_le, transpose_apply, of_apply, m.1.apply i j]
  ring, by
  rw [show (scaled_from_cols_weight_le t T).submatrix (Fin.castAdd r) (Fin.castAdd r) = T.submatrix (Fin.castAdd r) (Fin.castAdd r) from
    Matrix.ext fun i j => by simp [scaled_from_cols_weight_le, lift_coordinate_factor]]
  exact m.2⟩
variable (h : t ≠ 0)
include h
theorem exists_integral_adjoint_separator (a j) : stacked_period_matrix (scaled_from_cols_weight_le t T) a j = t ^ ω g r a * stacked_period_matrix T a j * t ^ η g r j := by
  rcases a with i | i
  · rfl
  · by_cases e : i = j <;> simp [stacked_period_matrix, omega_inr_eq_neg_eta, one_apply, e, zpow_ne_zero _ h]
theorem transfer_self_adjoint (u : star t = t) : is_admissible_matrix.transfer_invariant_valuation_predicate (scaled_from_cols_weight_le t T) = exists_alg_equiv_of_fixed_values t (is_admissible_matrix.transfer_invariant_valuation_predicate T) := by
  have f : is_admissible_matrix.exists_homogeneous_of_bounded_polynomial (scaled_from_cols_weight_le t T) = transfer_derivation_bounds t * is_admissible_matrix.exists_homogeneous_of_bounded_polynomial T * transfer_derivation_bounds t := by
    ext a (j | j)
    · rw [transfer_derivation_bounds, mul_diagonal, diagonal_mul]
      exact exists_integral_adjoint_separator h a j
    · rw [transfer_derivation_bounds, mul_diagonal, diagonal_mul, omega_inr_eq_neg_eta]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [is_admissible_matrix.exists_homogeneous_of_bounded_polynomial, fromCols_apply_inr, of_apply, Fin.addCases_left]
        rw [exists_integral_adjoint_separator h, star_mul', star_mul', star_zpow₀, star_zpow₀, u, lift_coordinate_factor, neg_zero]
      · have := congrFun (hei_109 (g := g) (t := t) j) a
        rw [transfer_derivation_bounds, mulVec_diagonal] at this
        simp only [is_admissible_matrix.exists_homogeneous_of_bounded_polynomial, fromCols_apply_inr, of_apply, Fin.addCases_right]
        rw [this, eta_nat_add, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one, mul_right_comm, mul_inv_cancel₀ h, one_mul]
  have c : (transfer_derivation_bounds t : upper_half_plane_relation (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = fromBlocks (I • 1) 0 0 (-I • 1) * transfer_derivation_bounds t := by
    ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [transfer_derivation_bounds, one_apply, e, mul_comm]
  have i := transfer_bound_mul (g := g) (r := r) (mul_inv_cancel₀ h)
  rw [is_admissible_matrix.transfer_invariant_valuation_predicate, is_admissible_matrix.transfer_invariant_valuation_predicate, f, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i, lie_target_unique, mul_assoc _ (transfer_derivation_bounds t), c]
  simp only [mul_assoc]
  rw [← mul_assoc (transfer_derivation_bounds t) (transfer_derivation_bounds t⁻¹), i, one_mul]
end

variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲) {t : ℚ} (h : t ≠ 0)
include h in
theorem bounded_analytic_chart_of_prime {k : ℕ} {x : complex_coordinate_condition n ℚ} (m : x ∈ transfer_invariant_valuation_predicate D.L D.w ℚ k) : exists_alg_equiv_of_fixed_values t (e.ρ x) = e.ρ (t ^ k • x) := Matrix.ext fun a b => by
  have q := (e.exists_integral_commutator_expansion D.w).2.2 x
  rw [show ad D.L ℚ D.w *ᵥ x = _ from m, map_smul, e.inj.2.2.1, relation_sum_vanishes_iff] at q
  replace q := congrFun (congrFun q a) b
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at q
  rw [weighted_conjugation_apply_1 h, map_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases z : e.ρ x a b = 0
  · rw [z, mul_zero, mul_zero]
  · rw [show ω g r a - ω g r b = k from Int.cast_injective (α := ℚ) (mul_right_cancel₀ z (by push_cast; linear_combination -q)),
      zpow_natCast]
def exists_polynomial_of_unit_derivative (i : t⁻¹.den = 1) : TaggedMatrixPreservation D μ₀ r B 𝔲 where
  ρ := exists_alg_equiv_of_fixed_values t ∘ₗ e.ρ
  α := e.α
  σ μ := (scaled_from_cols_weight_le t (e.σ μ).1, (e.σ μ).2)
  auxiliary_polynomial_substitution_1 := ⟨e.auxiliary_polynomial_substitution_1.1, fun A => (e.auxiliary_polynomial_substitution_1.2 A).trans ⟨fun ⟨x, m, q⟩ => have m' := D.u.smul_mem (t ^ 2)⁻¹ m
    ⟨_, m', q.trans (((bounded_analytic_chart_of_prime e h (D.low m')).trans (by rw [smul_inv_smul₀ (pow_ne_zero 2 h)])).symm)⟩,
    fun ⟨x, m, q⟩ => ⟨_, D.u.smul_mem (t ^ 2) m, q.trans (bounded_analytic_chart_of_prime e h (D.low m))⟩⟩⟩
  exists_integral_commutator_expansion x := ⟨exists_bounded_integral_realization h (e.exists_integral_commutator_expansion x).1, (e.exists_integral_commutator_expansion x).2.1, fun y => by
    simp only [LinearMap.comp_apply]
    rw [(e.exists_integral_commutator_expansion x).2.2, map_sub, local_matrix_data_mul_1 h, local_matrix_data_mul_1 h]⟩
  inj := ⟨e.inj.1, fun x p => e.inj.2.1 x (by rw [← subspace_image_inverse h (e.ρ x), show exists_alg_equiv_of_fixed_values t (e.ρ x) = 0 from p, map_zero]), by
    rw [LinearMap.comp_apply, e.inj.2.2.1, relation_sum_vanishes_iff]
    ext a b
    rw [weighted_conjugation_apply_1 h]
    by_cases z : a = b <;> simp [z], e.inj.2.2.2⟩
  pt μ x := by
    have h' : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 h
    have k : exists_alg_equiv_of_fixed_values (t : ℂ) ((2 * I) • ∑ i, μ i • is_admissible_matrix.toC (e.ρ (Pi.single i 1))) =
        (2 * I) • ∑ i, μ i • is_admissible_matrix.toC ((exists_alg_equiv_of_fixed_values t ∘ₗ e.ρ) (Pi.single i 1)) := by
      simp only [map_smul, map_sum, LinearMap.comp_apply, complexification_preserves_subspace_action h]
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨m, rfl⟩
      exact ⟨⟨exists_iterate_close_to_constant a.1, a.2⟩, b, (transfer_self_adjoint h' (star_ratCast t)).trans ((congrArg _ c).trans k)⟩
    · rintro ⟨a, b, c⟩
      obtain ⟨m, q⟩ := (e.pt μ (scaled_from_cols_weight_le (t : ℂ)⁻¹ x.1, x.2)).2 ⟨⟨exists_iterate_close_to_constant a.1, a.2⟩, b,
        (transfer_self_adjoint (inv_ne_zero h') (by rw [star_inv₀, star_ratCast])).trans (by rw [c, ← k, subspace_image_inverse h'])⟩
      exact ⟨m, by rw [← q]; exact Prod.ext (scale_inverse_cancel (mul_inv_cancel₀ h')).symm rfl⟩
  col := ((MulAction.bijective₀ (α := power_series_order_ideal g → ℚ) h).bijOn_univ.comp e.col).congr fun v _ => funext fun i => by
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, weighted_conjugation_apply_1 h, omega_inl, weight_inr_inr, Finset.mul_sum]
    simp
  exists_kernel_vector_or_bounded_multiplier s m p j := by
    have := e.exists_kernel_vector_or_bounded_multiplier (t ^ 2 • s) (show _ *ᵥ _ = _ by rw [mulVec_smul, show _ *ᵥ s = _ from m, smul_comm]) (fun a b => bounded_analytic_chart_of_prime e h m ▸ p a b) j
    rw [show s j = ((t⁻¹.num ^ 2 * ((t ^ 2 • s) j).num : ℤ) : ℚ) by
      push_cast
      rw [(Rat.den_eq_one_iff _).1 i, (Rat.den_eq_one_iff _).1 this, Pi.smul_apply, smul_eq_mul]
      field_simp]
    exact Rat.den_intCast _

end ArithmeticAlgebra.Q.FiniteSpan
