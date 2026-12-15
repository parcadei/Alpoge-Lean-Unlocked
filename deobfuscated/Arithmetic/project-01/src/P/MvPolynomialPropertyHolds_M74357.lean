module
public import P.ArithmeticPolynomialCondition_M19380

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.lifted_complexity_bound
open MvPolynomial w_arith.V.EffectiveForm_1 Matrix

private theorem aeval_int_weighted_homogeneous_scale {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

public theorem mv_polynomial_property_holds : arithmetic_polynomial_condition_8 := by
  intro g M s R hR τ hτ E₀ h_loc_16118 a κ μ B h_le_2775 hB h_loc_7251
  have hκ : κ ≠ 0 := left_ne_zero_of_mul h_le_2775
  have h_loc_1157 : theta_value_at_level M τ a ≠ 0 := right_ne_zero_of_mul h_le_2775
  have hQ : ∀ e e' : rank_condition_space g M, ∑ j, ∑ k, B j k *
      (theta_partial_derivative {j} M τ 0 e.1 * theta_partial_derivative {k} M τ 0 e'.1) = 0 := by
    intro e e'
    obtain ⟨hb, h_mem_354⟩ := hR a e e'
    have h := h_mem_354 τ hτ
    dsimp only at h
    obtain ⟨h1, h2⟩ := h
    simp only [period_polynomial_coordinate] at h2
    set r := fun c => aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M) (theta_value_at_level M τ))
      (R a e e' c) with hr
    have eval_weighted_homogeneous_smul_1 : ∀ c, aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M) fun b =>
        κ * theta_value_at_level M τ b) (R a e e' c) = κ ^ 3 * r c := by
      intro c
      rw [show (fun o : Option (Der_100 g M) => o.elim (residue_character_component M) fun b => κ * theta_value_at_level M τ b) =
        fun v => κ ^ (v.elim 0 fun _ => 1) * v.elim (residue_character_component M) (theta_value_at_level M τ) from
          funext fun o => by cases o <;> simp]
      exact aeval_int_weighted_homogeneous_scale (hb c).2 κ _
    set S := fun c => ∑ j, ∑ k, B j k * theta_partial_derivative {j, k} M τ 0 c with hS
    have hp := h_loc_7251 e e'
    simp only [eval_weighted_homogeneous_smul_1] at hp
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∑ c, κ ^ 3 * r c * (μ * (κ * theta_value_at_level M τ c) + S c) =
        κ ^ 3 * μ * κ * ∑ c, r c * theta_value_at_level M τ c + κ ^ 3 * ∑ c, r c * S c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hswap : ∑ c, r c * S c = ∑ j, ∑ k, B j k * ∑ c, r c * theta_partial_derivative {j, k} M τ 0 c := by
      simp only [hS, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    have hsym : ∑ j, ∑ k, B j k * (theta_partial_derivative {k} M τ 0 e.1 * theta_partial_derivative {j} M τ 0 e'.1) =
        ∑ j, ∑ k, B j k * (theta_partial_derivative {j} M τ 0 e.1 * theta_partial_derivative {k} M τ 0 e'.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hB.apply j k]
    have house_zero_2 : κ ^ 3 * (2 ^ g * theta_value_at_level M τ a ^ 2) * (2 * ∑ j, ∑ k, B j k *
        (theta_partial_derivative {j} M τ 0 e.1 * theta_partial_derivative {k} M τ 0 e'.1)) = 0 := by
      rw [← hp, parabolic_lie_automorphism_exp_of_nilpotent_ad, hswap, h1, mul_zero, zero_add]
      have h3 : ∑ j, ∑ k, B j k * ∑ c, r c * theta_partial_derivative {j, k} M τ 0 c =
          ∑ j, ∑ k, B j k * (2 ^ g * theta_value_at_level M τ a ^ 2 *
            (theta_partial_derivative {j} M τ 0 e.1 * theta_partial_derivative {k} M τ 0 e'.1 +
              theta_partial_derivative {k} M τ 0 e.1 * theta_partial_derivative {j} M τ 0 e'.1)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h2 j k]
      rw [h3]
      have hsplit : ∑ j, ∑ k, B j k * (2 ^ g * theta_value_at_level M τ a ^ 2 *
          (theta_partial_derivative {j} M τ 0 e.1 * theta_partial_derivative {k} M τ 0 e'.1 +
            theta_partial_derivative {k} M τ 0 e.1 * theta_partial_derivative {j} M τ 0 e'.1)) =
          2 ^ g * theta_value_at_level M τ a ^ 2 *
            ((∑ j, ∑ k, B j k * (theta_partial_derivative {j} M τ 0 e.1 * theta_partial_derivative {k} M τ 0 e'.1)) +
              ∑ j, ∑ k, B j k * (theta_partial_derivative {k} M τ 0 e.1 * theta_partial_derivative {j} M τ 0 e'.1)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hsym]
      ring
    have eva_108 : κ ^ 3 * (2 ^ g * theta_value_at_level M τ a ^ 2) * 2 ≠ 0 := by
      have : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ h_loc_1157))) this
    rw [← mul_assoc] at house_zero_2
    exact (mul_eq_zero.mp house_zero_2).resolve_left eva_108
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => theta_partial_derivative {j} M τ 0 (E₀ i).1 with hA
  have dif_105 : IsUnit A.det := isUnit_iff_ne_zero.mpr h_loc_16118
  have h_loc_17726 : A * B * Aᵀ = 0 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← hQ (E₀ i) (E₀ i')]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hA, Matrix.of_apply]
    ring
  have h_loc_22966 : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  calc B = A⁻¹ * (A * B * Aᵀ) * Aᵀ⁻¹ := by
        rw [Matrix.mul_assoc A, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A dif_105, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv Aᵀ h_loc_22966, Matrix.mul_one]
    _ = 0 := by rw [h_loc_17726, Matrix.mul_zero, Matrix.zero_mul]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.lifted_complexity_bound
