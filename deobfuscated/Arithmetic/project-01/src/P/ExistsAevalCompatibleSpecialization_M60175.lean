import P.ExistsDiscriminantLogBound_M75318
import P.DifferentialFamilyEstimate_M60089

set_option autoImplicit false

noncomputable section
namespace ArithmeticPolynomial_2
open NumberFieldPolynomials_1 NumberFieldPolynomials_1.SchemeSetting_1 Finset Real NumberField Height Module MvPolynomial

def bounded_arithmetic_system (m t B : ℕ) : Prop :=
  ∃ H : MvPolynomial (Fin m) ℤ, H ≠ 0 ∧ H.totalDegree ≤ t ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : Fin (m + 3) → F),
    z 0 = 0 → z 1 = 0 → z 2 = 1 → aeval (fun k => z (exists_embedding_transcendental_image k)) H ≠ 0 →
    ∀ (a : InfinitePlace F → Fin m → Fin (m + 3)) (b : FinitePlace F → Fin m → Fin (m + 3)),
      (∀ v k, a v k < exists_embedding_transcendental_image k ∧ z (exists_embedding_transcendental_image k) - z (a v k) ≠ 0) → (∀ w k, b w k < exists_embedding_transcendental_image k ∧ z (exists_embedding_transcendental_image k) - z (b w k) ≠ 0) →
      local_place_height z a b ≤ 1 / (2 * m + 1) * ∑ k, logHeight₁ (z (exists_embedding_transcendental_image k)) +
        finrank ℚ F * (B * ((1 + log (finrank ℚ F)) ^ B + log |(discr F : ℝ)| / finrank ℚ F))

variable {m : ℕ}

theorem exists_cleared_numerator {t : ℕ} (H : MvPolynomial (Fin m) ℤ) (ht : H.totalDegree ≤ t) :
    ∃ Θ : MvPolynomial (Fin (m + 3)) ℤ, Θ.totalDegree ≤ m * (t * 2) ∧
      ∀ (K : Type) [Field K] (y : Fin (m + 3) → K), aeval y (den m) ≠ 0 →
        aeval y Θ = aeval y (den m) ^ t * aeval (fun k => product_expansion_of_local_factors y (exists_embedding_transcendental_image k)) H := by
  have le : ∀ a ∈ H.support, ∀ k, a k ≤ t := fun a ha k =>
    (Finsupp.le_degree k a).trans ((le_totalDegree ha).trans ht)
  have two : ∀ i j k l : Fin (m + 3), ((X i - X j) * (X k - X l) : MvPolynomial _ ℤ).totalDegree ≤ 2 := fun i j k l =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (b := 1) (d := 1) ((totalDegree_sub _ _).trans (by simp))
      ((totalDegree_sub _ _).trans (by simp)))
  refine ⟨∑ a ∈ H.support, C (H.coeff a) * ∏ k, (((X (exists_embedding_transcendental_image k) - X 1) * (X 2 - X 0)) ^ a k *
    ((X (exists_embedding_transcendental_image k) - X 0) * (X 2 - X 1)) ^ (t - a k)), ?_, fun K _ y hy => ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => (totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ (t * 2) fun k _ => ?_).trans (by simp))
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (two _ _ _ _)))
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (two _ _ _ _)))).trans ?_)
    have := le a ha k
    omega
  · rw [aeval_den] at hy ⊢
    rw [aeval_def (f := fun k => product_expansion_of_local_factors y (exists_embedding_transcendental_image k)), eval₂_eq', mul_sum, map_sum]
    refine sum_congr rfl fun a ha => ?_
    simp only [map_mul, map_prod, map_pow, map_sub, aeval_X, aeval_C]
    rw [mul_left_comm, ← prod_pow, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun k _ => ?_)
    have hk := prod_ne_zero_iff.1 hy k (mem_univ k)
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (le a ha k)
    rw [hs, Nat.add_sub_cancel_left, product_expansion_of_local_factors, div_pow, pow_add, mul_right_comm, mul_div_cancel₀ _ (pow_ne_zero _ hk)]

theorem exists_aeval_compatible_specialization {t : ℕ} {H : MvPolynomial (Fin m) ℤ} (hH : H ≠ 0) (ht : H.totalDegree ≤ t) :
    ∃ Θ : MvPolynomial (Fin (m + 3)) ℤ, Θ ≠ 0 ∧ Θ.totalDegree ≤ m * (t * 2) ∧
      ∀ (K : Type) [Field K] (y : Fin (m + 3) → K), Function.Injective y → aeval y Θ ≠ 0 →
        aeval (fun k => product_expansion_of_local_factors y (exists_embedding_transcendental_image k)) H ≠ 0 := by
  obtain ⟨Θ, hd, h⟩ := exists_cleared_numerator H ht
  refine ⟨Θ, fun h0 => ?_, hd, fun K _ y hy hΘ => ?_⟩
  · obtain ⟨K, _, ι, hinj⟩ : ∃ (K : Type) (_ : Field K) (ι : MvPolynomial (Fin m) ℤ →+* K), Function.Injective ι :=
      ⟨FractionRing (MvPolynomial (Fin m) ℤ), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
    have hι : ∀ p, p ≠ 0 → ι p ≠ 0 := fun p hp h => hp (hinj (h.trans (map_zero _).symm))
    have exi_115 : ∀ p, aeval (fun k => ι (X k)) p = ι p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    have h1 : ∀ k, ι (X k) + 1 ≠ 0 := fun k => by
      rw [← map_one ι, ← map_add]
      exact hι _ fun h => by simpa using congrArg constantCoeff h
    have h2 : (2 : K) ≠ 0 := by
      rw [← map_ofNat ι 2]
      exact hι _ two_ne_zero
    let y : Fin (m + 3) → K := Fin.cons 0 (Fin.cons 2 (Fin.cons 1 fun k => 2 / (ι (X k) + 1)))
    have frame_residual : y 0 = 0 := rfl
    have mixed_anticommutator_eq_scaled_delta : y 1 = 2 := rfl
    have y2 : y 2 = 1 := rfl
    have h_le_4472 : ∀ k, y (exists_embedding_transcendental_image k) = 2 / (ι (X k) + 1) := fun k => rfl
    have h12 : (1 : K) - 2 = -1 := by ring
    have hden : aeval y (den m) ≠ 0 := by
      rw [aeval_den]
      refine prod_ne_zero_iff.2 fun k _ => ?_
      rw [frame_residual, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, sub_zero, h12]
      exact mul_ne_zero (div_ne_zero h2 (h1 k)) (neg_ne_zero.2 one_ne_zero)
    have hc : (fun k => product_expansion_of_local_factors y (exists_embedding_transcendental_image k)) = fun k => ι (X k) := funext fun k => by
      have := h1 k
      rw [product_expansion_of_local_factors, frame_residual, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, sub_zero, sub_zero, h12]
      field_simp
      ring
    have := h K y hden
    rw [h0, map_zero, hc, exi_115] at this
    exact mul_ne_zero (pow_ne_zero _ hden) (hι H hH) this.symm
  · rw [h K y] at hΘ
    · exact right_ne_zero_of_mul hΘ
    · rw [aeval_den]
      exact prod_ne_zero_iff.2 fun k _ =>
        mul_ne_zero (sub_ne_zero_of_distinct_indices hy (Fin.succ_ne_zero k.succ.succ)) (sub_ne_zero_of_distinct_indices hy fin_two_ne_one)

theorem height_bound_of_polynomial_bound {r t B : ℕ} (hr : 13 ≤ r) (hm : r + r = m + 3) (hT : bounded_arithmetic_system m t B) :
    uniform_arithmetic_bound_1 r (m * (t * 2)) (2 * ((B + 32 * r ^ 4) * 2 ^ B)) B := by
  let τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3) := finSumFinEquiv.trans (finCongr hm)
  obtain ⟨H, hH, ht, hT⟩ := hT
  obtain ⟨Θ, h_le_3767, exists_weighted_homogeneous_monic_relation, hΘ⟩ := exists_aeval_compatible_specialization hH ht
  refine ⟨rename τ₁.symm Θ, fun h => h_le_3767 (rename_injective _ τ₁.symm.injective (h.trans (map_zero _).symm)),
    (totalDegree_rename_le _ _).trans exists_weighted_homogeneous_monic_relation, fun K _ _ y hy h_le_1453 => ?_⟩
  rw [aeval_rename] at h_le_1453
  have hy' := hy.comp τ₁.symm.injective
  let e : Equiv.Perm (Fin r ⊕ Fin r) ≃ (Fin r ⊕ Fin r ≃ Fin (m + 3)) := Equiv.equivCongr (Equiv.refl _) τ₁
  have hM : permuted_pair_value y = paired_coordinate_value_3 (y ∘ τ₁.symm) ∘ e := funext fun σ => by simp [permuted_pair_value, paired_coordinate_value_3, e]
  have h_le_7456 : permuted_coordinate_product_1 y = paired_coordinate_value (y ∘ τ₁.symm) ∘ e := funext fun σ => by simp [permuted_coordinate_product_1, paired_coordinate_value, e]
  rw [hM, h_le_7456, logHeight_comp_equiv, logHeight_comp_equiv]
  obtain ⟨a, b, ha, hb, h1⟩ := exists_separating_indices_at_infinity hy' (by omega) τ₁
  have h2 := hT K _ local_factor_expansion_zero local_factor_expansion_one (local_factor_expansion_two hy') (hΘ K _ hy' h_le_1453) a b ha hb
  have h3 := sum_le_card_nsmul univ _ _ fun k _ => log_height_product_difference_le hy' (by omega) τ₁ k
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have first_period_eq := logHeight_nonneg (paired_coordinate_value_3 (r := r) (y ∘ τ₁.symm))
  have h_ne_zero_173 := logHeight_nonneg (paired_coordinate_value (r := r) (y ∘ τ₁.symm))
  have hℓ : 0 ≤ log |(discr K : ℝ)| / finrank ℚ K :=
    div_nonneg (log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))) (Nat.cast_nonneg _)
  have h4 := exists_discriminant_log_bound (B := B) (C := 32 * r ^ 4) (Module.finrank_pos (R := ℚ) (M := K)) (by positivity) hℓ
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hr' : (13 : ℝ) ≤ r := by exact_mod_cast hr
  have h5 : 1 / (2 * (m : ℝ) + 1) * ∑ k, logHeight₁ (product_expansion_of_local_factors (y ∘ τ₁.symm) (exists_embedding_transcendental_image k)) ≤
      logHeight (paired_coordinate_value_3 (r := r) (y ∘ τ₁.symm)) / 2 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  rw [mul_assoc 2, mul_assoc 2]
  generalize ((B : ℝ) + 32 * r ^ 4) * 2 ^ B * log (2 * finrank ℚ K) ^ B * (1 + log |(discr K : ℝ)| / finrank ℚ K) = E at h4 ⊢
  generalize (B : ℝ) * ((1 + log (finrank ℚ K)) ^ B + log |(discr K : ℝ)| / finrank ℚ K) = E₀ at h2 h4
  generalize logHeight (paired_coordinate_value_3 (r := r) (y ∘ τ₁.symm)) = M at h1 h5 first_period_eq ⊢
  generalize logHeight (paired_coordinate_value (r := r) (y ∘ τ₁.symm)) = Y at h1 h_ne_zero_173 ⊢
  generalize (finrank ℚ K : ℝ) = d at h1 h2 hd ⊢
  have hC : (0 : ℝ) ≤ d * (32 * r ^ 4) := by positivity
  have abv_100 : local_place_height (product_expansion_of_local_factors (y ∘ τ₁.symm)) a b ≤ M / 2 + d * E₀ := by linarith
  have h7 := mul_le_mul_of_nonneg_left abv_100 (show (0 : ℝ) ≤ r - 1 by linarith)
  have h_loc_9582 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hd.le) (show (0 : ℝ) ≤ r - 1 by linarith)
  have h_loc_102 : 6 * Y ≤ (r - 1) * (13 / (2 * r) * Y) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h_ne_zero_173
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hlo_156 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ r - 1 by linarith) hC
  have h_loc_5274 : M ≤ 13 / (2 * r) * Y + 2 * E * d :=
    le_of_mul_le_mul_left (a := (r : ℝ) - 1) (by linarith) (by linarith)
  rw [div_le_iff₀ hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
  exact h_loc_5274

end ArithmeticPolynomial_2
