import P.DerivationEmbeddingInvariance_M77914
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem two_le_finite_place_weight (v : FinitePlace K) : (2 : ℝ) ≤ finite_place_weight v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold finite_place_weight
  exact_mod_cast h2

theorem finite_place_le_one_of_integral (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

omit [NumberField K] in
theorem is_integral_dot_product {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)

theorem place_dot_product_le (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * infiniteNorm_1 w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * infiniteNorm_1 w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * infiniteNorm_1 w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * infiniteNorm_1 w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

def finite_place_exponent (v : FinitePlace K) (y : K) : ℕ := ⌊-Real.log (v y) / Real.log (finite_place_weight v)⌋₊

theorem finite_place_exponent_log_le (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (finite_place_exponent v y : ℝ) * Real.log (finite_place_weight v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (finite_place_weight v) := Real.log_pos (by linarith [two_le_finite_place_weight v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (finite_place_weight v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold finite_place_exponent
  calc (⌊-Real.log (v y) / Real.log (finite_place_weight v)⌋₊ : ℝ) * Real.log (finite_place_weight v)
      ≤ -Real.log (v y) / Real.log (finite_place_weight v) * Real.log (finite_place_weight v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'

theorem log_weight_exponent_bound (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (finite_place_weight v) ≤ (finite_place_exponent v y : ℝ) * Real.log (finite_place_weight v) := by
  have hN : 0 < Real.log (finite_place_weight v) := Real.log_pos (by linarith [two_le_finite_place_weight v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (finite_place_weight v))
  unfold finite_place_exponent
  have h2 : (-Real.log (v y) / Real.log (finite_place_weight v) - 1) * Real.log (finite_place_weight v) ≤
      (⌊-Real.log (v y) / Real.log (finite_place_weight v)⌋₊ : ℝ) * Real.log (finite_place_weight v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2

theorem place_value_le_weight_pow (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ finite_place_weight v ^ (-(finite_place_exponent v y : ℤ)) := by
  have lie_103 : 0 < finite_place_weight v := by linarith [two_le_finite_place_weight v]
  have wed_100 : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff wed_100 (zpow_pos lie_103 _), Real.log_zpow]
  have := finite_place_exponent_log_le v hy hy1
  push_cast
  linarith

theorem local_forms_apply_infinite {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w *ᵥ z) i = L (h_loc_6440 w i) ⬝ᵥ z := by
  simp [DerivationEmbeddingInvariance.relations_of_local_forms, Matrix.mulVec, dotProduct]

theorem local_forms_apply_finite {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).fin v *ᵥ z) i = L (arithmetic_parameter_bound_3 v i) ⬝ᵥ z := by
  simp [DerivationEmbeddingInvariance.relations_of_local_forms, Matrix.mulVec, dotProduct]

theorem integral_form_evaluation {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (h_loc_11844 : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x ≠ 0) :
    x ∈ exists_kernel_vector_or_bounded_multiplier (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) (fun v i => finite_place_exponent v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v wed_100 i => ?_⟩
  rw [local_forms_apply_finite]
  exact place_value_le_weight_pow v (hT v wed_100 i)
    (finite_place_le_one_of_integral v (is_integral_dot_product (h_loc_11844 _) hxi))

theorem nonzero_form_value_bound {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (h_loc_6440 w i) ⬝ᵥ x ≠ 0) :
    weighted_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3)
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x))) x = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x))) *
      w (((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (h_loc_6440 w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [local_forms_apply_infinite, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold weighted_theta_height
  simp only [key, ciSup_const]

theorem sum_injective_eq_sum_indicator {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]

theorem sum_local_weights_if {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v wed_100 => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr wed_100))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => finite_place_le_one_of_integral v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have h_ne_zero_368 : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' h_ne_zero_368.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have abv_100 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at abv_100
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith

theorem integral_frame_bound {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R)
    (hF : Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3) {x : Fin n → K} (h_loc_11844 : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) (fun v i => finite_place_exponent v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x))) ≤
        R * (Module.finrank ℚ K) * B := by
  classical
  have h_inj_45 : ∀ w, Function.Injective (h_loc_6440 w) := fun w =>
    Function.Injective.of_comp (f := L) (g := h_loc_6440 w) (hF.1 w).injective
  have h_inj_168 : ∀ v ∈ T, Function.Injective (arithmetic_parameter_bound_3 v) := fun v wed_100 =>
    Function.Injective.of_comp (f := L) (g := arithmetic_parameter_bound_3 v) (hF.2 v wed_100).injective
  have ha : ∀ v ∈ T, ∀ i, (finite_place_exponent v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_weight v) ≤
      -Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) := fun v wed_100 i =>
    finite_place_exponent_log_le v (hT v wed_100 i)
      (finite_place_le_one_of_integral v (is_integral_dot_product (h_loc_11844 _) hxi))
  have rational_function_derivation_identity : -adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) (fun v i => finite_place_exponent v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (finite_place_exponent v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_weight v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v wed_100 => Finset.sum_le_sum fun i _ => ha v wed_100 i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [adelic_theta_height, DerivationEmbeddingInvariance.relations_of_local_forms]
    linarith
  have h_loc_384 : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, h_loc_6440 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    sum_injective_eq_sum_indicator (h_loc_6440 w) (h_inj_45 w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have pol_113 : ∀ v ∈ T, ∑ i, -Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, arithmetic_parameter_bound_3 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v wed_100 =>
    sum_injective_eq_sum_indicator (arithmetic_parameter_bound_3 v) (h_inj_168 v wed_100) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => h_loc_384 w, Finset.sum_congr rfl pol_113, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at rational_function_derivation_identity
  have eve_101 : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, h_loc_6440 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, arithmetic_parameter_bound_3 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact sum_local_weights_if h0 (is_integral_dot_product (h_loc_11844 r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, h_loc_6440 w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => eve_101 r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

omit [NumberField K] in
theorem infinite_norm_pos (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm_1 w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)

theorem finite_place_vector_value_pos_1 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finite_place_vector_value v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)

theorem local_forms_nonvanishing {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_loc_6440 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x ≠ 0) :
    0 < lhs L T h_loc_6440 arithmetic_parameter_bound_3 x := by
  have h_loc_12245 : ∀ v : FinitePlace K, 0 < finite_place_vector_value v x := fun v => finite_place_vector_value_pos_1 v hx
  unfold lhs
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (infinite_norm_pos w hx)) _)
    (Finset.prod_pos fun v wed_100 => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v wed_100 i)) (h_loc_12245 v))

theorem local_linear_forms_height_bound {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_loc_6440 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T h_loc_6440 arithmetic_parameter_bound_3 x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x)) - Real.log (infiniteNorm_1 w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) - Real.log (finite_place_vector_value v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm_1 w x := fun w => infinite_norm_pos w hx
  have h_loc_12245 : ∀ v : FinitePlace K, 0 < finite_place_vector_value v x := fun v => finite_place_vector_value_pos_1 v hx
  have differential_lie_comparison_reindex : ∀ w i, 0 < (w (L (h_loc_6440 w i) ⬝ᵥ x) / infiniteNorm_1 w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have graded_generator_bound : ∀ v ∈ T, ∀ i, 0 < v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) / finite_place_vector_value v x := fun v wed_100 i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v wed_100 i)) (h_loc_12245 v)
  unfold lhs
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => differential_lie_comparison_reindex w i).ne'
      (Finset.prod_pos fun v wed_100 => Finset.prod_pos fun i _ => graded_generator_bound v wed_100 i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => differential_lie_comparison_reindex w i).ne'),
    Real.log_prod (fun v wed_100 => (Finset.prod_pos fun i _ => graded_generator_bound v wed_100 i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (differential_lie_comparison_reindex w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v wed_100 => ?_
    rw [Real.log_prod (fun i _ => (graded_generator_bound v wed_100 i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v wed_100 i)).ne' (h_loc_12245 v).ne']

omit [NumberField K] in
theorem infinite_place_nat_cast_3 (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem is_integral_int_nat_cast_1 (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))

theorem local_forms_height_estimate {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (h_loc_6440 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x ≠ 0) :
    adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L' T h_loc_6440 arithmetic_parameter_bound_3) (fun v i => finite_place_exponent v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (h_loc_6440 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T h_loc_6440 arithmetic_parameter_bound_3 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x) +
        n * Real.log (finite_place_finset_weight T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm_1 w x := fun w => infinite_norm_pos w hx
  have h_loc_12245 : ∀ v : FinitePlace K, 0 < finite_place_vector_value v x := fun v => finite_place_vector_value_pos_1 v hx
  have h_loc_8552 : ∀ v : FinitePlace K, finite_place_vector_value v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => finite_place_le_one_of_integral v (hxi j)) zero_le_one
  have h_loc_7661 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have h_loc_22619 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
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
      ∑ i, (Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) - Real.log (finite_place_vector_value v x)) + n * Real.log (finite_place_weight v) := by
    intro v wed_100
    have h1 : ∀ i, -((finite_place_exponent v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_weight v)) ≤
        (Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) - Real.log (finite_place_vector_value v x)) + Real.log (finite_place_weight v) := by
      intro i
      have hy : 0 < v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v wed_100 i)
      have hy' : 0 < v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) := by
        rw [h_loc_7661]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (h_loc_22619 _) (hT v wed_100 i))
      have hle : v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) ≤ v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) := by
        rw [h_loc_7661, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (finite_place_le_one_of_integral v (is_integral_int_nat_cast_1 _))
      have h2 := log_weight_exponent_bound v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (h_loc_12245 v).le (h_loc_8552 v)
      linarith
    calc -∑ i, (finite_place_exponent v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_weight v)
        = ∑ i, -((finite_place_exponent v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_weight v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) - Real.log (finite_place_vector_value v x)) + Real.log (finite_place_weight v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) - Real.log (finite_place_vector_value v x)) + n * Real.log (finite_place_weight v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have ope_100 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => exists_uniform_valuation_bound_of_is_algebraic w
  have sum_mul_map_sub_sum := Finset.sum_le_sum complex_coordinate_components
  rw [Finset.sum_add_distrib] at ope_100 sum_mul_map_sub_sum
  rw [Finset.sum_neg_distrib] at sum_mul_map_sub_sum
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm_1 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm_1 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm_1 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have spe_100 : ∑ v ∈ T, (n : ℝ) * Real.log (finite_place_weight v) = n * Real.log (finite_place_finset_weight T) := by
    have integral_polynomial_hypothesis_of_aux_conditions : finite_place_finset_weight T = ∏ v ∈ T, finite_place_weight v := rfl
    rw [← Finset.mul_sum, integral_polynomial_hypothesis_of_aux_conditions,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (two_le_finite_place_weight v)).ne']
  have finite_prime_condition_of_max_valuation_diff := local_linear_forms_height_bound L T h_loc_6440 arithmetic_parameter_bound_3 hx hI hT
  simp only [adelic_theta_height, DerivationEmbeddingInvariance.relations_of_local_forms]
  rw [e1] at ope_100
  rw [spe_100] at sum_mul_map_sub_sum
  linarith

end ExplicitBounds_1.EffectiveSubspace_1
