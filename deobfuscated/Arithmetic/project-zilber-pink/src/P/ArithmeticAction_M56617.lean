import P.DifferentiableAtDetOfEntries_M58639
import P.CurvePointVanishingOfFiberHypotheses_M66035
import P.MulVecInjectiveOfFullColumnRank_M70634
import P.OneMatrixAction_M96409
import P.ReducedPeriodMatrixMonotone_M57080

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix Complex
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR PlaceSpecialization coefficient_norm_estimate nondegenerate_matrix_conditions_hold finite_type_of_open_fiber_point number_field_evaluation_estimate Med_100)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
variable {g M : ℕ} {τ : WittCoordinateLift g} {S : Matrix (power_series_order_ideal g) (Fin g) ℝ} {β : ℝ}

def RationalMatrixFamilyBounds (S : Matrix (power_series_order_ideal g) (Fin g) ℝ) : Prop := Sᵀ * J (Fin g) ℝ * S = 0 ∧ Function.Injective S.mulVec ∧
  ∃ Z : Matrix (power_series_order_ideal g) (Fin g) ℤ, S = Z.map (Int.castRingHom ℝ)
def configuration_permutation_subgroup (τ : WittCoordinateLift g) (S : Matrix (power_series_order_ideal g) (Fin g) ℝ) : ℝ := (Sᵀ * finite_type_of_open_fiber_point τ * S).det
def dependent_pair_germ_bound (τ : WittCoordinateLift g) (S : Matrix (power_series_order_ideal g) (Fin g) ℝ) : ℂ := (derivation_to_triples τ * S.map ofReal).det
def exists_fixed_tripotent_of_idempotent (M : ℕ) (τ : WittCoordinateLift g) : ℝ := (‖number_field_evaluation_estimate M τ‖ ^ 2) ^ 2 * (τ.map im).det

theorem fixed_real_and_imag (τ : WittCoordinateLift g) : τ = exists_nonzero_twisted_power_sum (τ.map re) + I • exists_nonzero_twisted_power_sum (τ.map im) :=
  Matrix.ext fun i j => (re_add_im (τ i j)).symm.trans (congrArg _ (mul_comm _ _))
theorem integral_and_residue_independent (h : τ ∈ exi_130 g) (l : Sᵀ * J (Fin g) ℝ * S = 0) : configuration_permutation_subgroup τ S * (τ.map im).det = ‖dependent_pair_germ_bound τ S‖ ^ 2 := by
  have u := h.2.det_pos.ne'.isUnit
  have mixed_anticommutator_eq_scaled_delta := mul_nonsing_inv _ u
  have y2 := nonsing_inv_mul _ u
  have variable_degree_and_coeff_le : (τ.map re)ᵀ = τ.map re := h.1.map _
  have auxiliary_polynomial_substitution_1 : (τ.map im)ᵀ = τ.map im := h.1.map _
  have e := fixed_real_and_imag τ
  rw [configuration_permutation_subgroup, dependent_pair_germ_bound, finite_type_of_open_fiber_point, complex_of_rooted_direction_system, ← fromRows_toRows S, derivation_to_triples, fromRows_map, fromCols_mul_fromRows]
  rw [← fromRows_toRows S] at l
  generalize τ.map re = X, τ.map im = Y, S.toRows₁ = A, S.toRows₂ = B at *
  generalize Y⁻¹ = Z at *
  simp only [transpose_fromRows, J, fromBlocks_multiply, fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_neg] at l ⊢
  have e1 : A.map ofReal + -(τ * B.map ofReal) = exists_nonzero_twisted_power_sum (A - X * B) - I • exists_nonzero_twisted_power_sum (Y * B) := by
    rw [e, map_sub, map_mul, map_mul, add_mul, smul_mul_assoc]
    exact (sub_eq_add_neg _ _).symm.trans (sub_sub _ _ _).symm
  have e2 : ∀ a b : Matrix (Fin g) (Fin g) ℝ, (exists_nonzero_twisted_power_sum a - I • exists_nonzero_twisted_power_sum b)ᴴ = exists_nonzero_twisted_power_sum aᵀ + I • exists_nonzero_twisted_power_sum bᵀ := fun a b =>
    Matrix.ext fun i j => by simp [SiegelGeometry.number_field_prime_condition_16.matrix_entry_apply]
  have spe_100 : ∀ a b d e : Matrix (Fin g) (Fin g) ℝ, (exists_nonzero_twisted_power_sum a + I • exists_nonzero_twisted_power_sum b) * exists_nonzero_twisted_power_sum Z * (exists_nonzero_twisted_power_sum d - I • exists_nonzero_twisted_power_sum e) =
      exists_nonzero_twisted_power_sum (a * Z * d + b * Z * e) + I • exists_nonzero_twisted_power_sum (b * Z * d - a * Z * e) := fun a b d e => by
    simp only [map_add, map_sub, map_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, I_mul_I,
      neg_smul, one_smul]
    abel
  have finite_prime_condition_of_max_valuation_diff := congrArg det (spe_100 (A - X * B)ᵀ (Y * B)ᵀ (A - X * B) (Y * B))
  have d : ∀ a : Matrix (Fin g) (Fin g) ℝ, (exists_nonzero_twisted_power_sum a).det = (a.det : ℝ) := fun a => (ofRealHom.map_det a).symm
  rw [← e2, det_mul, det_mul, det_conjTranspose, mul_right_comm, ← e1, transpose_sub, transpose_mul, transpose_mul, variable_degree_and_coeff_le, auxiliary_polynomial_substitution_1,
    mul_assoc Bᵀ Y, mixed_anticommutator_eq_scaled_delta, mul_assoc _ Z (Y * B), ← mul_assoc Z, y2, show Bᵀ * 1 * (A - X * B) - (Aᵀ - Bᵀ * X) * (1 * B) = 0 by
      rw [← l]; simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel, map_zero, smul_zero, add_zero, d, d, show star _ * _ = _ from conj_mul' _] at finite_prime_condition_of_max_valuation_diff
  rw [← mul_one (_ ^ 2), ← det_one (n := Fin g), ← y2, det_mul Z, ← mul_assoc (_ ^ 2), show _ * Z.det = _ by exact_mod_cast finite_prime_condition_of_max_valuation_diff]
  congr 2
  clear * -
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_mul, mul_zero]
  abel

theorem configuration_subgroup_pos (h : τ ∈ exi_130 g) (l : RationalMatrixFamilyBounds S) : 0 < configuration_permutation_subgroup τ S :=
  (((coefficient_norm_estimate g).1 τ h).2.2.1.conjTranspose_mul_mul_same l.2.1).det_pos

theorem low (h : τ ∈ exi_130 g) (l : RationalMatrixFamilyBounds S) (exi_122 : 0 < β) (b : ∀ i j, |(complex_of_rooted_direction_system τ * J (Fin g) ℝ) i j| ≤ β) :
    1 ≤ ((Fintype.card (power_series_order_ideal g) ^ 2 + 1) * β) ^ g * configuration_permutation_subgroup τ S := by
  obtain ⟨a1, -, a2, -⟩ := (coefficient_norm_estimate g).1 τ h
  obtain ⟨t, ht⟩ : ∃ t, t = (Fintype.card (power_series_order_ideal g) ^ 2 + 1) * β := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have e : finite_type_of_open_fiber_point τ * (complex_of_rooted_direction_system τ * J (Fin g) ℝ) = -1 := by rw [finite_type_of_open_fiber_point, neg_mul, mul_assoc, ← mul_assoc (complex_of_rooted_direction_system τ), a1, neg_one_mul, mul_neg, neg_neg, J_squared]
  generalize complex_of_rooted_direction_system τ * J (Fin g) ℝ = N at b e
  have zero_free_polydisc_iff_ring_bifiltration : (t • finite_type_of_open_fiber_point τ - 1).PosSemidef := .of_dotProduct_mulVec_nonneg ((a2.smul t0).1.sub isHermitian_one) fun v => by
    have com_109 : ∀ i, v i * v i ≤ v ⬝ᵥ v := fun i => Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have shifted_commutator_sandwich_eq_zero : -((N *ᵥ v) ⬝ᵥ v) ≤ Fintype.card (power_series_order_ideal g) • Fintype.card (power_series_order_ideal g) • (β * v ⬝ᵥ v) := by
      simp only [dotProduct, mulVec, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ _ fun j _ => (neg_le_abs _).trans ?_
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (b i j) (abs_le.2 ⟨by nlinarith [com_109 i, com_109 j, sq_nonneg (v i + v j)], by
        nlinarith [com_109 i, com_109 j, sq_nonneg (v i - v j)]⟩ : _ ≤ v ⬝ᵥ v) (abs_nonneg _) exi_122.le
    have mul_106 := a2.posSemidef.dotProduct_mulVec_nonneg (t • v + N *ᵥ v)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (N *ᵥ v) ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ v = -(v ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show (finite_type_of_open_fiber_point τ)ᵀ = finite_type_of_open_fiber_point τ from a2.1, mulVec_mulVec, e, neg_mulVec, one_mulVec, neg_dotProduct]
    have scaled_product_le_scaled_sq : 0 ≤ β * v ⬝ᵥ v := mul_nonneg exi_122.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    simp only [star_trivial, mulVec_add, mulVec_smul, mulVec_mulVec, e, neg_mulVec, one_mulVec, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_neg, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, smul_eq_mul, sub_mulVec, smul_mulVec, dotProduct_sub, nsmul_eq_mul] at shifted_commutator_sandwich_eq_zero mul_106 ⊢
    refine le_of_mul_le_mul_left ?_ t0
    have : t * v ⬝ᵥ v = _ := congrArg (· * v ⬝ᵥ v) ht
    linarith
  obtain ⟨-, i, Z, rfl⟩ := l
  have p := PosDef.one.conjTranspose_mul_mul_same i
  have k := (det_monotone_strict_of_positive_addition _ _ p (zero_free_polydisc_iff_ring_bifiltration.conjTranspose_mul_mul_same (Z.map (Int.castRingHom ℝ)))).1
  rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin, ht] at k
  refine le_trans ?_ k
  replace p := p.det_pos
  rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eq_intCast] at p ⊢
  exact_mod_cast p

theorem det_imaginary_part_lower_bound {c : ℝ} (c0 : 0 < c) : ∃ ε > 0, ∀ (τ : WittCoordinateLift g) S, Med_100 c τ → RationalMatrixFamilyBounds S → ε ≤ configuration_permutation_subgroup τ S * (τ.map im).det := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (c * c) • (1 : Matrix (Fin g) (Fin g) ℝ) := ⟨_, rfl⟩
  have p : Y.PosDef := hY ▸ PosDef.one.smul (mul_pos c0 c0)
  obtain ⟨β, hβ⟩ := (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun X => of.symm (fromBlocks (of X * Y⁻¹) (-(Y + of X * Y⁻¹ * of X)) Y⁻¹ (-(Y⁻¹ * of X)) * J (Fin g) ℝ))
    (Continuous.continuousOn (show Continuous fun X : Matrix (Fin g) (Fin g) ℝ =>
      fromBlocks (X * Y⁻¹) (-(Y + X * Y⁻¹ * X)) Y⁻¹ (-(Y⁻¹ * X)) * J (Fin g) ℝ by fun_prop))
  refine ⟨Y.det / ((Fintype.card (power_series_order_ideal g) ^ 2 + 1) * (|β| + 1)) ^ g, div_pos p.det_pos (by positivity), fun τ S r l => ?_⟩
  have zero_free_polydisc_iff_ring_bifiltration : (τ.map im - Y).PosSemidef := .of_dotProduct_mulVec_nonneg (r.1.2.1.sub p.1) fun v => by
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, hY, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc,
      dotProduct, Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul (r.2.1 i) (pow_two _).ge (mul_self_nonneg _)
      (c0.le.trans (r.2.1 i))) c0.le) (r.2.2.2.1 v)
  let σ : ℂ → WittCoordinateLift g := fun ζ => exists_nonzero_twisted_power_sum (τ.map re) + I • exists_nonzero_twisted_power_sum Y + ζ • exists_nonzero_twisted_power_sum (τ.map im - Y)
  have s1 : ∀ ζ, (σ ζ).map im = Y + ζ.im • (τ.map im - Y) := fun ζ => Matrix.ext fun i j => by simp [σ, SiegelGeometry.number_field_prime_condition_16.matrix_entry_apply, -map_sub]
  have s2 : ∀ ζ : ℂ, 0 ≤ ζ.im → σ ζ ∈ exi_130 g := fun ζ z => ⟨(((r.1.1.map _).map _).add ((IsSymm.map p.1 _).smul _)).add
    ((IsSymm.map zero_free_polydisc_iff_ring_bifiltration.1 _).smul _), s1 ζ ▸ p.add_posSemidef (zero_free_polydisc_iff_ring_bifiltration.smul z)⟩
  obtain ⟨q, -, hq⟩ := H.frame_local_height (derivation_to_triples (σ 0) * S.map ofReal) (fromCols 0 (-exists_nonzero_twisted_power_sum (τ.map im - Y)) * S.map ofReal) 0
  replace hq : ∀ ζ, q.eval ζ = dependent_pair_germ_bound (σ ζ) S := fun ζ => by
    have : derivation_to_triples (σ ζ) = derivation_to_triples (σ 0) + ζ • fromCols 0 (-exists_nonzero_twisted_power_sum (τ.map im - Y)) := by
      ext i (j | j) <;> simp [derivation_to_triples, σ, -map_sub, add_comm]
    rw [hq, dependent_pair_germ_bound, this, Matrix.add_mul, Matrix.smul_mul, smul_zero, add_zero]
    rfl
  have k := analytic_on_complex_ball.Y.mono q fun ζ z o => (mul_pos (configuration_subgroup_pos (s2 ζ z) l) (s2 ζ z).2.det_pos).ne' (by rw [integral_and_residue_independent (s2 ζ z) l.1, ← hq, o]; simp)
  have mul_vec_eq_zero_of_det_ne_zero := s1 0
  rw [zero_im, zero_smul, add_zero] at mul_vec_eq_zero_of_det_ne_zero
  rw [hq, hq, show σ I = τ by simp only [σ, map_sub, smul_sub, add_add_sub_cancel]; exact (fixed_real_and_imag τ).symm] at k
  rw [integral_and_residue_independent r.1 l.1, div_le_iff₀' (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) (by positivity))
  rw [← integral_and_residue_independent (s2 0 le_rfl) l.1, mul_vec_eq_zero_of_det_ne_zero, ← mul_assoc]
  refine le_mul_of_one_le_left p.det_pos.le (low (s2 0 le_rfl) l (by positivity) fun i j => ?_)
  rw [complex_of_rooted_direction_system, mul_vec_eq_zero_of_det_ne_zero, show (σ 0).map re = τ.map re from Matrix.ext fun i j => by simp [σ, SiegelGeometry.number_field_prime_condition_16.matrix_entry_apply]]
  exact ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hβ (τ.map re) (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (pi_norm_le_iff_of_nonneg (by norm_num)).2 (r.2.2.2.2 i)))))).trans
      (by linarith [le_abs_self β])

theorem germ_mem_adjoin (γ : SiegelGeometry.GermExpressionBound g) (h : τ ∈ exi_130 g) : SiegelGeometry.arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨l1, exists_square_decomposition_of_quartic, -, exists_affine_fourth_power_repr⟩ := nondegenerate_matrix_conditions_hold g
  exact l1 _ τ ▸ ((exists_affine_fourth_power_repr _ (exists_square_decomposition_of_quartic γ).1).2 τ h).1
theorem symplectic_real_identity (γ : SiegelGeometry.GermExpressionBound g) : (γ.1.map (Int.castRingHom ℝ))ᵀ * J (Fin g) ℝ * γ.1.map (Int.castRingHom ℝ) = J (Fin g) ℝ := by
  have e : J (Fin g) ℝ = (J (Fin g) ℤ).map (Int.castRingHom ℝ) := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [e, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 γ.2]
theorem symplectic_block_bound (γ : SiegelGeometry.GermExpressionBound g) : γ.1.map (Int.castRingHom ℝ) * (γ⁻¹.1.map (Int.castRingHom ℝ) * S) = S := by
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem RationalMatrixFamilyBounds.arithmeticAction_1 (l : RationalMatrixFamilyBounds S) (γ : SiegelGeometry.GermExpressionBound g) : RationalMatrixFamilyBounds (γ.1.map (Int.castRingHom ℝ) * S) := by
  refine ⟨?_, fun u v e => l.2.1 ?_, l.2.2.elim fun Z e => ⟨γ.1 * Z, by rw [e, Matrix.map_mul]⟩⟩
  · rw [← l.1]
    nth_rw 2 [← symplectic_real_identity γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  · rw [← symplectic_block_bound (S := S) γ⁻¹, inv_inv, ← mulVec_mulVec, e, mulVec_mulVec]
theorem configuration_invariant_under_action (γ : SiegelGeometry.GermExpressionBound g) (h : τ ∈ exi_130 g) : configuration_permutation_subgroup (SiegelGeometry.arithmeticAction_1 γ.1 τ) (γ.1.map (Int.castRingHom ℝ) * S) = configuration_permutation_subgroup τ S := by
  have e : γ.1.map (Int.castRingHom ℝ) * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 γ.1 τ) * γ.1.map (Int.castRingHom ℝ) := (SiegelGeometry.number_field_prime_condition_16.valuation_estimate_action nondegenerate_matrix_conditions_hold γ h).2
  rw [configuration_permutation_subgroup, configuration_permutation_subgroup, finite_type_of_open_fiber_point, finite_type_of_open_fiber_point]
  nth_rw 2 [← symplectic_real_identity γ]
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, e]

variable {𝒯 : _} (L : SiegelGeometry.Sig_100 g M 𝒯)
include L
theorem weighted_theta_norm_invariant (γ : SiegelGeometry.GermExpressionBound g) (h : τ ∈ exi_130 g) : exists_fixed_tripotent_of_idempotent M (SiegelGeometry.arithmeticAction_1 γ.1 τ) = exists_fixed_tripotent_of_idempotent M τ := by
  have d := (((nondegenerate_matrix_conditions_hold g).2.1 γ).2 τ h).1
  have v := R.compact_chart_density_gluing (M := γ.1.map (Int.castRingHom ℝ)) (τ := τ) (σ := SiegelGeometry.arithmeticAction_1 γ.1 τ) (W := SiegelGeometry.den γ.1 τ) (by
    rw [show exists_nonzero_twisted_power_sum (γ.1.map (Int.castRingHom ℝ)) = γ.1.map (Int.cast : ℤ → ℂ) from Matrix.ext fun i j => ofReal_intCast _, stacked_period_matrix, stacked_period_matrix, fromRows_mul, SiegelGeometry.arithmeticAction_1,
      nonsing_inv_mul_cancel_right _ _ d.isUnit, Matrix.one_mul, SiegelGeometry.den]
    nth_rw 1 [← fromBlocks_toBlocks (γ.1.map _)]
    rw [fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one])
  have k := congrArg det (symplectic_real_identity γ)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (isUnit_det_J _ _).ne_zero, mul_self_eq_one_iff] at k
  rw [k.resolve_right fun z => by
    nlinarith [h.2.det_pos, mul_pos (germ_mem_adjoin γ h).2.det_pos (pow_pos (norm_pos_iff.2 d) 2)], one_mul] at v
  rw [exists_fixed_tripotent_of_idempotent, exists_fixed_tripotent_of_idempotent, (SiegelGeometry.binary_map_spec g M 𝒯 L).2.2.2.2.2.2.1 γ τ h, v]
  ring

theorem exists_uniform_matrix_bounds : ∃ ε > 0, ∃ C ≥ 0, ∀ τ ∈ exi_130 g, (∀ S, RationalMatrixFamilyBounds S → ε ≤ exists_fixed_tripotent_of_idempotent M τ * configuration_permutation_subgroup τ S) ∧
    ∀ β > 0, (∀ i j, |(complex_of_rooted_direction_system τ * J (Fin g) ℝ) i j| ≤ β) → exists_fixed_tripotent_of_idempotent M τ ≤ C * β ^ g := by
  obtain ⟨-, -, c, c', -, c0, l, -, pow_100, -, b⟩ := id L
  obtain ⟨C, δ, δ0, d⟩ := b.decay
  obtain ⟨ε, e0, h⟩ := det_imaginary_part_lower_bound (g := g) (c0.trans_le l)
  refine ⟨(δ ^ 2) ^ 2 * ε, by positivity, (|C| ^ 2) ^ 2 * (Fintype.card (power_series_order_ideal g) ^ 2 + 1) ^ g, by positivity, fun τ m => ?_⟩
  obtain ⟨γ, r⟩ := pow_100 τ m
  obtain ⟨⟨i, d1⟩, d2, -⟩ := d _ ((SiegelGeometry.lie_comparison_witness g).2.1 _ _ _ c0 l r)
  rw [← weighted_theta_norm_invariant L γ m, exists_fixed_tripotent_of_idempotent]
  refine ⟨fun S s => ?_, fun β exi_122 k => ?_⟩
  · rw [← configuration_invariant_under_action γ m, mul_assoc, mul_comm (det _)]
    exact mul_le_mul (by have := d1.trans (norm_le_pi_norm _ i); gcongr) (h _ _ r (s.arithmeticAction_1 γ)) e0.le (by positivity)
  have s : RationalMatrixFamilyBounds (fromRows 1 0 : Matrix (power_series_order_ideal g) (Fin g) ℝ) := ⟨by simp [J, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows],
    fun u v e => funext fun i => by simpa using congrFun e (.inl i), fromRows 1 0, by simp [fromRows_map]⟩
  have shifted_commutator_sandwich_eq_zero := low m (s.arithmeticAction_1 γ⁻¹) exi_122 k
  have mul_106 := integral_and_residue_independent r.1 s.1
  rw [← configuration_invariant_under_action γ m, symplectic_block_bound] at shifted_commutator_sandwich_eq_zero
  rw [show dependent_pair_germ_bound _ _ = 1 by simp [dependent_pair_germ_bound, derivation_to_triples, fromRows_map, fromCols_mul_fromRows], norm_one, one_pow] at mul_106
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (by have := (pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => (d2 i).trans (le_abs_self C); gcongr)
    ((le_mul_of_one_le_left r.1.2.det_pos.le shifted_commutator_sandwich_eq_zero).trans_eq (by rw [mul_assoc, mul_106, mul_one])) r.1.2.det_pos.le (by positivity)

end finite_scale_index.polynomial_differentiation_condition_1.U
