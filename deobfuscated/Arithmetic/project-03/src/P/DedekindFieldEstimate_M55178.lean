module
public import P.PairedIntegralsEqDiagonal_M70680
import P.PrimeWeight_M64143

public section

noncomputable section

namespace Corollaries_1.DedekindExtensions_1

open NumberField Height IsDedekindDomain Real AbcStatement_1 Corollaries_1.is_local_equation_pair NumberFieldHeight

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma local_factor_eq_translate_ratio {M : ℕ} [NeZero M] {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    {k : Fin M} (hk : e k ≠ e (k + 1)) :
    product_expansion_of_local_factors (e k) (e (k + 1)) (e (k + 2)) x = (translate_family e x k - translate_family e x (k + 2)) /
      (translate_family e x k - translate_family e x (k + 1)) := by
  have h0 := sub_ne_zero.mpr (hx k)
  have h1 := sub_ne_zero.mpr (hx (k + 1))
  have h2 := sub_ne_zero.mpr (hx (k + 2))
  have hei_103 := sub_ne_zero.mpr hk
  simp only [translate_family]
  rw [inv_sub_inv_factor (hx k) (hx (k + 2)), inv_sub_inv_factor (hx k) (hx (k + 1)), product_expansion_of_local_factors]
  field_simp

theorem dedekind_field_estimate_7 : dedekind_ideal_condition_1 := by
  intro K _ _ M e e' x hM he hx
  have : NeZero M := ⟨by omega⟩
  set d : ℕ := Module.finrank ℚ K
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  set u := translate_family e x
  set P := ∏ᶠ v : FinitePlace K, prime_weight (coordinate_families_condition_at_prime e e' x) (FinitePlace.maximalIdeal v)
  set S := ∏ᶠ v : FinitePlace K, prime_weight (local_vector_congruence e e' x) (FinitePlace.maximalIdeal v)
  have hP1 : 1 ≤ P := one_le_finprod fun _ ↦ one_le_prime_weight _ _
  have hS1 : 1 ≤ S := one_le_finprod fun _ ↦ one_le_prime_weight _ _
  have hk := three_consecutive_indices_distinct (by omega) (M := M)
  have hu : u ≠ 0 := fun h ↦ inv_ne_zero (sub_ne_zero.mpr (hx 0)) (congrFun h 0)
  have hW : ∀ k, coordinate_pair e x k ≠ 0 := fun k h ↦ by
    have h1 := congrFun h 1
    simp only [coordinate_pair, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply,
      sub_eq_zero, translate_family, inv_inj, sub_right_inj] at h1
    exact (hk k).1 (he.1 h1)
  have hI0 : ∀ y : Fin 2 → K, ∀ v : InfinitePlace K, 0 ≤ ⨆ j, v (y j) :=
    fun y v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hinf : ∏ k, ∏ v : InfinitePlace K, (⨆ j, v (coordinate_pair e x k j)) ^ v.mult ≤
      (2 ^ d * ∏ v : InfinitePlace K, (⨆ a, v (u a)) ^ v.mult) ^ M := by
    have h2 : (2 : ℝ) ^ d = ∏ v : InfinitePlace K, (2 : ℝ) ^ v.mult := by
      rw [Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
        NumberField.totalWeight_eq_finrank]
    rw [Finset.prod_comm, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun k _ ↦ pow_nonneg (hI0 _ v) _)
      fun v _ ↦ ?_
    rw [← mul_pow]
    refine (Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (hI0 _ v) _) fun k _ ↦
      pow_le_pow_left₀ (hI0 _ v) (sup_difference_le_twice_sup e x v k) _).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfin : (∏ k, ∏ᶠ v : FinitePlace K, ⨆ j, v (coordinate_pair e x k j)) * P ^ M ≤
      (∏ᶠ v : FinitePlace K, ⨆ a, v (u a)) ^ M * S ^ 3 := by
    have h_ne_zero_245 : ∀ k, (fun v : FinitePlace K ↦ ⨆ j, v (coordinate_pair e x k j)).HasFiniteMulSupport :=
      fun k ↦ finite_support_sup_finite_places (hW k)
    have finite_family_of_valuation_bound := finite_support_sup_finite_places hu
    have hsP := prime_weight_has_finite_mul_support hx (coordinate_families_condition_at_prime e e' x) fun Q ⟨hg, _, h⟩ ↦
      h.elim (fun hp ↦ ⟨0, by
        rw [Valuation.map_sub_eq_of_lt_left _ (by rw [(hg 0).1]; exact hp)]
        exact hp.ne'⟩) fun ⟨a, ha⟩ ↦ ⟨a, ha.ne⟩
    have hsS := prime_weight_has_finite_mul_support hx (local_vector_congruence e e' x) fun Q ⟨_, _, a, ha⟩ ↦
      ⟨a, by simp [ha]⟩
    have h_loc_8608 : (fun v : FinitePlace K ↦ ∏ k, ⨆ j, v (coordinate_pair e x k j)).HasFiniteMulSupport :=
      Function.HasFiniteMulSupport.prod h_ne_zero_245 _
    have h_loc_16781 : (fun v : FinitePlace K ↦
        prime_weight (coordinate_families_condition_at_prime e e' x) (FinitePlace.maximalIdeal v) ^ M).HasFiniteMulSupport :=
      hsP.pow M
    have h_loc_15586 : (fun v : FinitePlace K ↦ (⨆ a, v (u a)) ^ M).HasFiniteMulSupport := finite_family_of_valuation_bound.pow M
    have h_loc_1290 : (fun v : FinitePlace K ↦
        prime_weight (local_vector_congruence e e' x) (FinitePlace.maximalIdeal v) ^ 3).HasFiniteMulSupport :=
      hsS.pow 3
    rw [prod_finprod_comm _ _ fun k _ ↦ h_ne_zero_245 k, finprod_pow hsP, finprod_pow finite_family_of_valuation_bound, finprod_pow hsS,
      ← finprod_mul_distrib h_loc_8608 h_loc_16781, ← finprod_mul_distrib h_loc_15586 h_loc_1290]
    refine finprod_le_finprod₀ (h_loc_8608.mul h_loc_16781)
      (fun v ↦ mul_nonneg (Finset.prod_nonneg fun k _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
        (pow_nonneg (zero_le_one.trans (one_le_prime_weight _ _)) _))
      (h_loc_15586.mul h_loc_1290) fun v ↦ ?_
    obtain ⟨Q, rfl⟩ : ∃ Q, v = FinitePlace.mk Q := ⟨_, (FinitePlace.mk_maximalIdeal v).symm⟩
    simpa only [FinitePlace.maximalIdeal_mk] using weighted_sup_difference_le hM hx Q
  have key : (∏ k, mulHeight (coordinate_pair e x k)) * P ^ M ≤ (2 ^ d * mulHeight u) ^ M * S ^ 3 := by
    rw [Finset.prod_congr rfl fun k _ ↦ NumberField.mulHeight_eq (hW k), Finset.prod_mul_distrib,
      NumberField.mulHeight_eq hu, mul_assoc]
    calc _ ≤ (2 ^ d * ∏ v : InfinitePlace K, (⨆ a, v (u a)) ^ v.mult) ^ M *
          ((∏ᶠ v : FinitePlace K, ⨆ a, v (u a)) ^ M * S ^ 3) :=
          mul_le_mul hinf hfin (mul_nonneg (Finset.prod_nonneg fun k _ ↦ finprod_nonneg
            fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _) (by positivity))
            (pow_nonneg (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun _ ↦
                apply_nonneg _ _) _)) _)
      _ = _ := by ring
  have exh_100 : ∑ k, logHeight (coordinate_pair e x k) + M * log P ≤
      M * (d * log 2 + logHeight u) + 3 * log S := by
    have height_bound_prod : 0 < ∏ k, mulHeight (coordinate_pair e x k) :=
      Finset.prod_pos fun k _ ↦ mulHeight_pos _
    have h := Real.log_le_log (mul_pos height_bound_prod (by positivity)) key
    rw [Real.log_mul height_bound_prod.ne' (by positivity), Real.log_prod
      fun k _ ↦ (mulHeight_pos _).ne', Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (mulHeight_pos _).ne', Real.log_pow] at h
    simpa [logHeight_eq_log_mulHeight] using h
  have h_loc_19600 : ∀ k, ht (product_expansion_of_local_factors (e k) (e (k + 1)) (e (k + 2)) x) = logHeight (coordinate_pair e x k) / d :=
    fun k ↦ by rw [local_factor_eq_translate_ratio hx (he.1.ne (hk k).1), ht, logHeight₁_div_eq_logHeight]; rfl
  have hex : exists_large_parameter_threshold e e' x = logHeight u / d - log P / d := by
    rw [← sum_log_prime_weight_eq_log_prod]
    rfl
  have eval2_smul_of_is_homogeneous : basis_comparison_height e e' x = log S / d := by
    rw [← sum_log_prime_weight_eq_log_prod]
    rfl
  have hsum : ∑ k, ht (product_expansion_of_local_factors (e k) (e (k + 1)) (e (k + 2)) x) ≤
      ∑ _k : Fin M, (exists_large_parameter_threshold e e' x + 3 * basis_comparison_height e e' x / M + log 2) := by
    have first_period_eq : (0 : ℝ) < M := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [h_loc_19600, hex, eval2_smul_of_is_homogeneous]
    rw [← Finset.sum_div, div_le_iff₀ hd]
    have local_valuation_transfer_of_variable_family : (M : ℝ) * (logHeight u / d - log P / d + 3 * (log S / d) / M + log 2) * d =
        M * (d * log 2 + logHeight u) + 3 * log S - M * log P := by
      field_simp
      ring
    linarith
  obtain ⟨k, -, hk'⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨k, k + 1, k + 2, (hk k).1, (hk k).2.1, (hk k).2.2, hk'⟩

end Corollaries_1.DedekindExtensions_1
