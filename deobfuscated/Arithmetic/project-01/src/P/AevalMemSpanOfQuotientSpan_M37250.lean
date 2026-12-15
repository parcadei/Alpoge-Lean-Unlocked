import P.NormalizedWeightCoordinates_M97579
import P.NormKernelDescentLowerBound_M22927
import P.PadicComplexValuation_M12641

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.T
open AlgebraicCoordinates_1.K
open E291425 (base_field)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finite_coordinate_space K N)}

theorem aeval_mem_span_of_quotient_span : admissible_local_sections.rational_trace := by
  intro δ b directional_and_weierstrass_derivations
  obtain ⟨C₀, h₀⟩ : ∃ C₀, ∀ e ≤ δ ^ 2, 2 * (AlgebraicCoordinates_1.X.combine_algebra_blocks 1 e + e) + algebraic_relation_of_cofinite_specializations 1 (AlgebraicCoordinates_1.X.combine_algebra_blocks 1 e + e) ≤ C₀ :=
    ⟨_, fun e h => Finset.le_sup (f := fun e => 2 * (AlgebraicCoordinates_1.X.combine_algebra_blocks 1 e + e) + algebraic_relation_of_cofinite_specializations 1 (AlgebraicCoordinates_1.X.combine_algebra_blocks 1 e + e))
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  have i := Int_100.analytic_at_matrix_of
  have k := Int_100.const
  have p1 := (i.add (k 1)).pow 2
  obtain ⟨c, hc⟩ := (((k (2 * C₀)).mul i).add (i.mul ((((((k 3).mul (i.mul (k b))).add (k ((b + 1) ^ 3))).add
    (((i.mul (k b)).add p1).mul (k b))).add (k 1)).add ((k b).mul ((((k 3).mul p1).mul (i.add (k 1))).add
      (((k 3).mul p1).pow 2)))))).exists_denominator_dual_derivation_basis
  clear i k p1
  refine ⟨c + C₀ + δ ^ b + 2, fun n d hn q H j r t projective_realization_bound rational_matrix_bound_of_similitude inv hH norm_leading_coeff_mul_le analytic_bound_of_sum z => ?_⟩
  have mp := fun i => coordinate_degree_card_pos (d.C.C i)
  have D1 : 0 < d.D := (mp 0).trans_le (d.C.le 0 (Nat.zero_le _))
  have h_le_8259 : (1 : ℝ) ≤ δ ^ d.J := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
  obtain ⟨h_le_5033, dedekind_valuation_condition_1⟩ := d.one
  have H0 : 0 ≤ H := (ValuedFieldExtensions_6.affine_height_nonneg_2 _).trans hH
  obtain rfl | t0 := eq_or_ne t 0
  · exact lie_hom_map_zero.trans_le (by positivity)
  have upper_half_plane_value_1 : b ≤ d.J := (Nat.pow_le_pow_iff_right directional_and_weierstrass_derivations).1
    (le_trans (by omega) ((Nat.le_mul_of_pos_right n (Nat.pow_pos D1)).trans d.exi_138))
  have adjoin_image_eq_top_of_base_change : ∀ i ≤ 3 * d.J, ∀ x, x ≤ n → GeneralPosition_1 (x * d.D) (d.C.X i) := fun i a x y => (d.C.gen i a).1.mono (Nat.mul_le_mul y
    ((Nat.le_mul_of_pos_left _ Module.finrank_pos).trans (Nat.le_self_pow (by omega) _))) subset_rfl
  let s : ℕ → finite_coordinate_space base_field 1 := fun i => i.rec t fun i y => ((d.C.φ (j + i)).map d.σ).arithmeticAction_1 y
  have hs : ∀ i, j + i ≤ 3 * d.J → s i ≠ 0 ∧
      (∃ c : base_field, (d.C.C (j + i)).field_range_le_of_ratios_generate (s i) = c • (d.f.up d.σ)^[i] ((d.C.C j).field_range_le_of_ratios_generate t)) ∧ δ ^ i *
        (d.C.m j * norm_kernel_descent t - d.D * (C₀ * (d.τ + 1))) ≤ d.C.m (j + i) * norm_kernel_descent (s i) - d.D * (C₀ * (d.τ + 1)) := fun i => by
    induction i with
    | zero => exact fun _ => ⟨t0, ⟨1, (one_smul _ _).symm⟩, by rw [pow_zero, one_mul]; rfl⟩
    | succ i ih =>
      intro a
      obtain ⟨a1, ⟨c, a2⟩, a3⟩ := ih (by omega)
      obtain ⟨c', le_one_sub_inv_mul⟩ := arithmetic_action_lift_smul d.C (j := j + i) a (s i)
      obtain ⟨evr_100, blm_100, def_100, -⟩ := d.C.step (j + i) a
      refine ⟨DifferentialLieComparison.arithmetic_action_ne_zero _ a1, ⟨c' * c ^ δ, le_one_sub_inv_mul.trans ?_⟩, ?_⟩
      · rw [a2, Function.iterate_succ_apply', ← smul_smul]
        exact congrArg _ (funext fun l => by
          simp only [ProjectiveEndomorphismData.up, ← eval_map, eval_smul_of_homogeneous ((d.f.hom l).map d.σ), Pi.smul_apply, smul_eq_mul])
      have := h₀ _ blm_100
      have par_102 := (norm_kernel_descent_lower_bound (σ := d.σ) (Nat.pos_of_ne_zero fun w => (Nat.mul_pos (show 0 < δ by omega)
        (mp (j + i))).ne' (by rw [← evr_100, w, zero_mul])) def_100
        ((adjoin_image_eq_top_of_base_change _ (by omega) _ (by omega)).mono (Nat.le_mul_of_pos_right _ D1) subset_rfl) (d.low _ (by omega)) (d.low _ a)
        a1).trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_add_le_right this)) (by positivity)) _)
      have auxiliary_height_bound := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (d.C.le _ a)) (show 0 ≤ C₀ * (d.τ + 1) by positivity)
      have polynomial_matrix_data_1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ δ by exact_mod_cast directional_and_weierstrass_derivations)
        (show 0 ≤ d.D * (C₀ * (d.τ + 1)) by positivity)
      replace par_102 := mul_le_mul_of_nonneg_left par_102 (d.C.m (j + i + 1)).cast_nonneg
      rw [← mul_assoc, ← Nat.cast_mul, mul_comm (d.C.m _), evr_100, Nat.cast_mul] at par_102
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left a3 δ.cast_nonneg).trans ?_
      change _ ≤ d.C.m (j + i + 1) * norm_kernel_descent (DifferentialLieComparison.arithmeticAction_1 _ _) - _
      change (d.C.m (j + i + 1) : ℝ) * _ ≤ _ at auxiliary_height_bound
      linarith
  have u := projective_realization_bound.2.aeval _ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials d.g).hom
  have u0 := (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials d.g).bind_ne_zero_of_ne_zero one_pos projective_realization_bound.1
  obtain ⟨i, hi⟩ : ∃ i : Fin (b + 1), ¬ map d.σ (d.C.C (j + (d.J + i))).q ∣ bind₁ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials d.g).F q := by
    by_contra! w
    have := (totalDegree_le_of_dvd_of_isDomain (Fintype.prod_dvd_of_isRelPrime (fun i l e =>
      (d.C.C _).prime.irreducible.isRelPrime_iff_not_dvd.2 fun x => e (Fin.ext (by
        have := d.C.ne _ (by omega) _ (by omega) (dvd_of_associated_map _ _ ((d.C.C _).prime.associated_of_dvd (d.C.C _).prime x))
        omega))) w) u0).trans u.totalDegree_le
    rw [(IsHomogeneous.prod _ _ _ fun i _ => (d.C.C _).hom.2.map d.σ).totalDegree
      (Finset.prod_ne_zero_iff.2 fun i _ => (d.C.C _).prime.ne_zero)] at this
    have := (Finset.card_nsmul_le_sum _ _ 1 fun i _ => mp _).trans this
    simp at this
    omega
  have lv : j + (d.J + i) ≤ 3 * d.J := by omega
  have packing_count := d.C.le _ lv
  obtain ⟨-, ⟨c', a2⟩, a3⟩ := hs _ lv
  obtain ⟨y, ρ, family_projection_1, e, hy⟩ := exists_bounded_relation_coefficients (d.C.C (j + (d.J + i))) ((adjoin_image_eq_top_of_base_change _ lv 2 (by omega)).mono (by omega) subset_rfl)
    (d.low _ lv) d.g (by positivity) fun x a => d.flat _ (by
      obtain ⟨k, l, c, kl, w⟩ := ((d.C.gen _ lv).2 x a).2
      have sc := fun n => Function.Semiconj.iterate_right (f := (d.σ ∘ ·)) (ga := d.f.arithmeticAction_1) (gb := d.f.up d.σ)
        (fun x => funext fun i => eval₂_comp _ _ _) n fun l => eval x ((d.C.C (j + (d.J + i))).ι l)
      refine ⟨k, l, d.σ c, kl, ?_⟩
      rw [show (d.C.C _).field_range_le_of_ratios_generate (d.σ ∘ x) = d.σ ∘ _ from funext fun l => (eval₂_comp _ _ _).symm, ← sc, ← sc, w]
      exact funext fun _ => map_mul d.σ _ _)
  have ev : ∀ x, eval x (bind₁ (has_deriv_at_analytic_curve y) q) = ρ ^ q.totalDegree * eval (d.g.1 *ᵥ (d.C.C _).field_range_le_of_ratios_generate x) q := fun x => by
    rw [eval_bind_2, e, eval_smul_of_homogeneous projective_realization_bound.2]
  have le_one_sub_inv_mul := homogeneous_norm_le_support_bound projective_realization_bound.2 y (fun w => hi (conic_equation_dvd_of_bind_eq_zero _ u (MvPolynomial.funext fun x => by
    rw [eval_bind_mapped_coordinates, DifferentialLieComparison.eval_bind_eq_eval_action, DifferentialLieComparison.linear_action_eq_mul_vec, map_zero]
    exact (mul_eq_zero.1 ((ev x).symm.trans (by rw [w, map_zero]))).resolve_left (pow_ne_zero _ family_projection_1)))) (t := s (d.J + i)) (by
    rw [ev, a2, mulVec_smul, eval_smul_of_homogeneous projective_realization_bound.2, Nat.le_induction (P := fun l _ => eval (d.g.1 *ᵥ (d.f.up d.σ)^[l]
      ((d.C.C j).field_range_le_of_ratios_generate t)) q = 0) z (fun l _ h => Function.iterate_succ_apply' _ _ _ ▸ inv _ h) _ (by omega), mul_zero,
      mul_zero])
  have iterate_two_pow_le_ack : norm_kernel_descent (s (d.J + i)) ≤ definable_coordinate_bounds b d.D + (H + b * (3 * (d.D + 1) ^ 2 * (d.U + d.D * d.τ) + (3 * (d.D + 1) ^ 2) ^ 2)) :=
    le_one_sub_inv_mul.trans (add_le_add (Nat.cast_le.2 (by unfold definable_coordinate_bounds; gcongr)) (add_le_add hH (mul_le_mul (Nat.cast_le.2 rational_matrix_bound_of_similitude)
      (hy.trans (by gcongr)) (AlgebraicCoordinates_1.X.norm_kernel_descent_nonneg _) b.cast_nonneg)))
  replace hc : (2 * C₀ * d.D + d.D * (definable_coordinate_bounds b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) : ℝ) ≤
      (c + C₀ + δ ^ b + 2 : ℕ) * d.D ^ (c + C₀ + δ ^ b + 2) := by
    exact_mod_cast (hc _ D1).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right D1 (by omega)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  have adjoint_relation_of_local_coordinates : 0 ≤ (d.U + H) / δ ^ d.J := by positivity
  have T1 : d.τ + (d.U + H) ≤ δ ^ (d.J + i) * (d.τ + (d.U + H) / δ ^ d.J) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (by omega))
      (Nat.le_add_right d.J i)) (by positivity))
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    exact add_le_add_left (le_mul_of_one_le_left (by positivity) h_le_8259) _
  generalize (d.U + H) / δ ^ d.J = W at *
  have iterate_ack_le_higher_ack : norm_kernel_descent (s (d.J + i)) ≤ (definable_coordinate_bounds b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) *
      (d.τ + (d.U + H)) := by
    rw [add_mul, add_mul, add_assoc, mul_assoc, add_mul, mul_assoc _ _ (_ + _), add_comm (d.D : ℝ) 1, add_mul 1]
    rw [add_comm (d.D : ℝ) 1] at iterate_two_pow_le_ack
    refine iterate_two_pow_le_ack.trans (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) ?_)
    gcongr
    exacts [by linarith, by linarith, by linarith, le_mul_of_one_le_right (by positivity) (by linarith)]
  have a7 := le_of_mul_le_mul_left ((a3.trans (sub_le_self _ (by positivity))).trans ((mul_le_mul (Nat.cast_le.2 packing_count)
    (iterate_ack_le_higher_ack.trans (mul_le_mul_of_nonneg_left T1 (by positivity))) (AlgebraicCoordinates_1.X.norm_kernel_descent_nonneg _) (Nat.cast_nonneg _)).trans_eq (by
      rw [← mul_assoc, mul_left_comm]))) (by positivity)
  have iterate_ack_six_le_ack_eight : norm_kernel_descent t ≤ d.C.m j * norm_kernel_descent t := le_mul_of_one_le_left (AlgebraicCoordinates_1.X.norm_kernel_descent_nonneg _) (Nat.one_le_cast.2 (mp j))
  change norm_kernel_descent t ≤ _
  nlinarith [mul_nonneg (mul_nonneg d.D.cast_nonneg C₀.cast_nonneg) (show 0 ≤ d.τ - 1 + 2 * W by linarith)]
theorem list_of_fn_coordinates : admissible_local_sections.polynomial_height_estimate_5 := fun _ => aeval_mem_span_of_quotient_span

end AlgebraicCoordinates_1.T
