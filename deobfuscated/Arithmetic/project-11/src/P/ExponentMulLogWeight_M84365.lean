import P.InfiniteNormPos_M48049
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exponent_mul_log_weight (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) :
    (finite_place_exponent v y : ℝ) * Real.log (finite_place_weight v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * finite_place_weight v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    push_cast at h
    exact h⟩
  have hN : 0 < Real.log (finite_place_weight v) := Real.log_pos (by linarith [two_le_finite_place_weight v])
  have lie_103 : 0 < finite_place_weight v := by linarith [two_le_finite_place_weight v]
  have h_lt_791 : 0 < v y := FinitePlace.pos_iff.mpr hy
  have wed_100 : Real.log (v y) = -((m : ℝ) * Real.log (finite_place_weight v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul h_lt_791.ne' (pow_pos lie_103 m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : finite_place_exponent v y = m := by
    unfold finite_place_exponent
    rw [wed_100, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, wed_100, neg_neg]

theorem integral_rescaling_forms {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (h_arg_999 : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (h_loc_6440 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x ≠ 0) :
    adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L' T h_loc_6440 arithmetic_parameter_bound_3) (fun v i => finite_place_exponent v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (h_loc_6440 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T h_loc_6440 arithmetic_parameter_bound_3 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x) +
        n * Module.finrank ℚ K * c := by
  have h_loc_12245 : ∀ v : FinitePlace K, 0 < finite_place_vector_value v x := fun v => finite_place_vector_value_pos_1 v hx
  have h_loc_8552 : ∀ v : FinitePlace K, finite_place_vector_value v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => finite_place_le_one_of_integral v (hxi j)) zero_le_one
  have h_loc_22619 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h_loc_7661 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (h_loc_6440 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x)) - Real.log (infiniteNorm_1 w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm_1 w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (h_loc_6440 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x)) - Real.log (infiniteNorm_1 w x)) +
          (Real.log (infiniteNorm_1 w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (h_loc_6440 w i) := by exact_mod_cast hm _
      rw [h_loc_7661, map_mul, infinite_place_nat_cast_3,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (h_loc_6440 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have complex_coordinate_components : ∀ v ∈ T, -∑ i, (finite_place_exponent v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_weight v) ≤
      ∑ i, (Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) - Real.log (finite_place_vector_value v x)) := by
    intro v wed_100
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v wed_100 i)
    have hy0 : L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x ≠ 0 := by
      rw [h_loc_7661]
      exact mul_ne_zero (h_loc_22619 _) (hT v wed_100 i)
    have hy' : 0 < v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) ≤ v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) := by
      rw [h_loc_7661, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (finite_place_le_one_of_integral v (is_integral_int_nat_cast_1 _))
    have h2 := exponent_mul_log_weight v hy0 (is_integral_dot_product (fun j => h_arg_999 _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (h_loc_12245 v).le (h_loc_8552 v)
    linarith
  have ope_100 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => exists_uniform_valuation_bound_of_is_algebraic w
  have sum_mul_map_sub_sum := Finset.sum_le_sum complex_coordinate_components
  rw [Finset.sum_add_distrib] at ope_100
  rw [Finset.sum_neg_distrib] at sum_mul_map_sub_sum
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm_1 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm_1 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm_1 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have finite_prime_condition_of_max_valuation_diff := local_linear_forms_height_bound L T h_loc_6440 arithmetic_parameter_bound_3 hx hI hT
  simp only [adelic_theta_height, DerivationEmbeddingInvariance.relations_of_local_forms]
  rw [e1] at ope_100
  linarith

end ExplicitBounds_1.EffectiveSubspace_1
