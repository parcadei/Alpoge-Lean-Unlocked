import P.RelationCountingBound_M57774
import P.ExistsBoundedCounterexampleCondition_M25243
import P.FiniteMatrixEstimateHolds_M02584
import P.IntegralFrameRootEstimate_M66835
import P.ExistsUniformModelThreshold_M15100

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.polynomial_degree_bound_35

open MvPolynomial Matrix w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.GradedOperatorExpansion NumberFieldEmbeddings_1 ArithmeticAnalysis ComplexArithmetic.K
open scoped Nat

variable {g M : ℕ}

theorem theta_term_multiset_prod (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) :
    theta_partial_derivative s M τ 0 c = ex (complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).2) *
      ∑' l, (s.map fun j => exists_uniform_model_threshold (field_range_le_of_ratios_generate c) l j).prod * term τ (field_range_le_of_ratios_generate c) l := by
  rw [theta_partial_derivative, theta_multiderivative_term, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hu : (fun j => (((l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = exists_uniform_model_threshold (field_range_le_of_ratios_generate c) l := by
    funext j
    simp [exists_uniform_model_threshold, field_range_le_of_ratios_generate]
  have h1 : weighted_degree_1 s (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) =
      (s.map fun j => exists_uniform_model_threshold (field_range_le_of_ratios_generate c) l j).prod := by
    rw [weighted_degree_1, ← hu]
  have h2 : theta_series_lattice_term τ (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) = ex (complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).2) * term τ (field_range_le_of_ratios_generate c) l := by
    rw [theta_series_lattice_term, hu, term, ex, ex, ← Complex.exp_add]
    congr 1
    simp only [dotProduct, exists_uniform_model_threshold, field_range_le_of_ratios_generate, complex_of_rooted_direction_system, Pi.zero_apply, zero_add, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h1, h2]
  ring

theorem phase_is_of_finite_order (c : Der_100 g M) : IsOfFinOrder (ex (complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).2)) := by
  have h := period_coordinate_pairing_formula c 0
  convert h using 3
  funext i
  simp [complex_of_rooted_direction_system]

theorem scaled_theta_derivative_bound (s : Multiset (Fin g)) (c : Der_100 g M) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (Multiset.card s + 2 * g) fun ξ =>
      (M : ℂ) ^ Multiset.card s * theta_partial_derivative s M (exists_pos_period_on M ξ) 0 c := by
  have key := lattice_fiber_weight_bound (A := Multiset.card s) c (p := fun v => (s.map v).prod)
    (w := fun l => (s.map fun j => (M : ℂ) * exists_uniform_model_threshold (field_range_le_of_ratios_generate c) l j).prod) (fun v n h => ?_) (fun v l h => ?_)
    fun Ω h => ?_
  · refine (key.mul_mem_add_filtration (phase_is_of_finite_order c)).congr fun ξ _ => ?_
    rw [theta_term_multiset_prod]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_assoc, tsum_mul_left]
    ring
  · induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Int.natAbs_mul, Multiset.card_cons, pow_succ, mul_comm]
      exact Nat.mul_le_mul ih ((h a).trans (Nat.le_add_right n 2))
  · rw [Int.cast_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [h j])
  · refine ((summable_norm_weighted_term h.2 (field_range_le_of_ratios_generate c) s.toList).of_norm.mul_left ((M : ℂ) ^ Multiset.card s)).congr
      fun l => ?_
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    ring

theorem norm_multiset_prod_le_pow {ι : Type} {s : Multiset ι} {f : ι → ℂ} {T : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ T) :
    ‖(s.map f).prod‖ ≤ T ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    have ha := h a (Multiset.mem_cons_self a s)
    exact mul_le_mul ha (ih fun i hi => h i (Multiset.mem_cons_of_mem hi)) (norm_nonneg _)
      ((norm_nonneg _).trans ha)

theorem prod_normalized_coordinates (s : Multiset (Fin g)) :
    analytic_weight_condition_2 fun x : Fin g → ℝ => (((Multiset.card s : ℕ) : ℂ) ^ Multiset.card s)⁻¹ *
      (s.map fun j => ((x j : ℝ) : ℂ)).prod := by
  intro x
  set k := Multiset.card s
  set T := ∑ i, |x i|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖(s.map fun j => ((x j : ℝ) : ℂ)).prod‖ ≤ T ^ k := norm_multiset_prod_le_pow fun j _ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg (x i)) (Finset.mem_univ j)
  have matrix_comparison_of_local_data : (0 : ℝ) < (k : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · positivity
  have h2 : T ^ k ≤ (k : ℝ) ^ k * Real.exp T := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simpa [h0] using Real.one_le_exp hT
    · have hk : (0 : ℝ) < k := by exact_mod_cast h0
      have h3 : T / k ≤ Real.exp (T / k) := by linarith [Real.add_one_le_exp (T / k)]
      calc T ^ k = (k : ℝ) ^ k * (T / k) ^ k := by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hk.ne')]
        _ ≤ (k : ℝ) ^ k * Real.exp (T / k) ^ k := by gcongr
        _ = (k : ℝ) ^ k * Real.exp T := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk.ne']
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ matrix_comparison_of_local_data]
  exact h1.trans h2

theorem norm_theta_derivative_le_1 {K : ℕ} (hK : 0 < K) (s : Multiset (Fin g)) (c : Der_100 g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : matrix_tolerance_condition (1 / (K : ℝ)) Ω) :
    ‖theta_partial_derivative s M Ω 0 c‖ ≤ (Multiset.card s : ℝ) ^ Multiset.card s * 12 ^ (K * g) := by
  set k := Multiset.card s
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hA : UniformSectionFrameBounds K Ω := fun x => by
    have h := mul_le_mul_of_nonneg_left (h_mem_2487 x) hK'.le
    rw [← mul_assoc, mul_one_div_cancel hK'.ne', one_mul] at h
    have e : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
    rw [e]
    exact h
  have hm : ∀ l : Fin g → ℤ, (0 : ℝ) ≤ period_quadratic_value Ω fun i => (field_range_le_of_ratios_generate c).1 i + l i := fun l => by
    refine le_trans ?_ (h_mem_2487 fun i => (field_range_le_of_ratios_generate c).1 i + l i)
    refine mul_nonneg (by positivity) ?_
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hb := hA.norm_theta_summand_le (prod_normalized_coordinates s) (field_range_le_of_ratios_generate c) hm
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, Fintype.card_fin] at hb
  have hk : ((k : ℂ)) ^ k ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ (by exact_mod_cast h0.ne')
  have e : theta_partial_derivative s M Ω 0 c = ex (complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).2) * (((k : ℂ)) ^ k *
      plane_curve_coordinates Ω (field_range_le_of_ratios_generate c) fun x => (((k : ℕ) : ℂ) ^ k)⁻¹ * (s.map fun j => ((x j : ℝ) : ℂ)).prod) := by
    rw [theta_term_multiset_prod, plane_curve_coordinates_eq_tsum]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [exists_uniform_model_threshold])
  have h0 : ‖ex (complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).1 ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate c).2)‖ = 1 := by simp [norm_ex_2, complexify_dot_product_1]
  rw [e, norm_mul, h0, one_mul, norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem norm_det_le_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ n ! * B ^ n := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hp : ∀ σ : Equiv.Perm (Fin n), ‖∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rw [norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin n, B := by gcongr with i; exact h _ _
      _ = B ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_loc_5629 : ∀ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · rw [one_smul]
      exact hp σ
    · rw [Units.neg_smul, one_smul, norm_neg]
      exact hp σ
  calc ∑ σ, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n :=
        Finset.sum_le_sum fun σ _ => h_loc_5629 σ
    _ = n ! * B ^ n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

def rank_matrix_coordinate (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → rank_condition_space g M) × Fin g) (l : Fin g) : ℂ :=
  (of fun i j => period_polynomial_coordinate τ (q.1 i) j)ᵀ.adjugate q.2 l

theorem linear_form_eq_sum (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → rank_condition_space g M) × Fin g) :
    theta_coordinate_polynomial τ q = ∑ l, C (rank_matrix_coordinate τ q l) * X l := by
  set A : Matrix (Fin g) (Fin g) ℂ := of fun i j => period_polynomial_coordinate τ (q.1 i) j
  have hB : (of fun i l => C (period_polynomial_coordinate τ (q.1 i) l) : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ)) =
      ((C : ℂ →+* MvPolynomial (Fin g) ℂ).mapMatrix Aᵀ)ᵀ := rfl
  rw [theta_coordinate_polynomial, hB, updateRow_transpose, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec,
    ← RingHom.map_adjugate]
  rfl

theorem period_minor_eq_update_row_det (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → rank_condition_space g M) × Fin g)
    (l : Fin g) : (M : ℂ) ^ (g - 1) * rank_matrix_coordinate τ q l =
      (((M : ℂ) • (of fun i j => period_polynomial_coordinate τ (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1)).det := by
  rw [← adjugate_apply, adjugate_smul, Fintype.card_fin]
  rfl

end w_arith.AbelianHeights_1.GradedOperatorExpansion.polynomial_degree_bound_35
