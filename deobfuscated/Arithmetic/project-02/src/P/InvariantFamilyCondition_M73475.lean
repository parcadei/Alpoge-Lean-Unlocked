import P.FgAdjoinAndIsTranscendenceBasis_M69339
import P.MapAevalInt_M28339
import P.NumberFieldPolynomialRelationHolds_M31113
import P.WittCoeffZeroNeZeroOfMulEqOne_M17778

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
theorem invariant_family_condition : ideal_index_criterion := by
  intro h_arg_9009 h_arg_3723 h_arg_5862 h_arg_10988 E n a B hn ha h_loc_4318
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c M0 hι hκ hΦ hΨ hak first_period_eq h_arg_8892 hθ
  have prime_measure_eq_4 : 3 ≤ k := ha.trans hak
  have h_le_98 : Fintype.card Φ ≤ k := hΦ.trans hak
  obtain ⟨H⟩ := h_arg_9009 F ι κ Φ Ψ n k c hn h_le_98
  have h_loc_21568 := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F
  obtain ⟨h_ne_zero_829, h_loc_10578, h_arg_9900, h_le_3767⟩ := H.ne
  obtain ⟨-, h_le_7638, h_loc_14393, h_le_7292, h_arg_5433⟩ := H.small
  obtain ⟨-, h_le_8031⟩ := H.place
  have h_ne_zero_1249 : 0 ≤ c.θ := by linarith
  have val_151 : (3 : ℝ) ≤ k := by exact_mod_cast prime_measure_eq_4
  have h_le_515 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have valuation_condition_of_analytic_hypotheses : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_8537 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_8605 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have h_le_5525 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_282 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set k' : ℕ := arithmetic_index_bound k with hk'
  have h_loc_16587 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by simp [hk', arithmetic_index_bound]
  have h_loc_16017 : (81000 : ℝ) ≤ k' := by rw [h_loc_16587]; nlinarith
  have h_lt_883 : (0 : ℝ) < k' := by linarith
  set J : ℝ := (k' : ℝ) * c.θ with blo_104
  have h_loc_7132 : 0 < J := mul_pos h_lt_883 (by linarith)
  set t : ℝ := c.θ / J with ht
  have htJ : t * J = c.θ := div_mul_cancel₀ _ h_loc_7132.ne'
  have ht' : t = 1 / k' := by rw [ht, blo_104]; field_simp
  have exc_101 : 0 ≤ t := by rw [ht']; positivity
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hX1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ (by linarith [Real.log_nonneg exists_normalized_moment_derivative])
  have h_loc_736 : ((sequence_bound_3 B k : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX1) hθ
  have h_le_5717 : B k' ≤ sequence_bound_3 B k := by
    have h1 : B k' + 1 ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by exact_mod_cast h_lt_883))
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow (by norm_num) _))
  have h_le_7090 : (B k' : ℝ) ≤ c.θ := le_trans (by exact_mod_cast h_le_5717) h_loc_736
  have h_loc_1391 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J :=
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (sequence_bound_3 B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_5717) (le_trans zero_le_one hX1)
      _ ≤ c.θ := hθ
      _ ≤ J := by rw [blo_104]; nlinarith
  have h_loc_15537 : Fintype.card (Ext ι Φ Ψ) ≤ 5 * a ^ 2 := by
    simp only [Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h_le_8713 : Fintype.card (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h5 : 5 * a ^ 2 ≤ k' := by
    have : a ^ 2 ≤ k ^ 4 := (Nat.pow_le_pow_left hak 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    simp only [hk', arithmetic_index_bound]; linarith
  have h1s : 1 ≤ 5 * a ^ 2 := by nlinarith
  let N : Φ → Ψ → ℕ := fun f ψ => 10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)
  have h_loc_4785 : ∀ f ψ, 1 ≤ N f ψ ∧ 4 * N f ψ ≤ k' ∧ c.E + c.lam f ≤ 10 * k ^ 3 := by
    intro f ψ
    have hE := c.size.2.1
    have hl := (c.lead f).1.2.2.2
    have hm := min_le_right (c.mu f ψ) (k ^ 2)
    simp only [N, hk', arithmetic_index_bound]
    generalize min (c.mu f ψ) (k ^ 2) = m at *
    generalize k ^ 2 = K2 at *
    generalize k ^ 3 = prime_level_subgroup_1 at *
    generalize k ^ 4 = intermediate_field_analyticity_2 at *
    omega
  let τ : Ext ι Φ Ψ → ℝ := Sum.elim (fun l => c.w l * t) (Sum.elim (fun j : Fin 4 => if j = 1 then t else 1 / 4)
    (Sum.elim (fun _ => 1 / 4) (fun x : Φ × Ψ × Bool => bif x.2.2 then 1 / 4 else (N x.1 x.2.1 : ℝ) * t)))
  let γ : ℕ → ℝ := fun _ => (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set M' : 𝓞 F := M0 * H.M * Θ * H.U with hM'
  have pairing_sub_left : number_field_bound_1 n F ≤ c.θ := c.size.1
  have h_le_2692 : 4 * number_field_bound_1 n F ≤ J := by rw [blo_104]; nlinarith
  have hq4 : number_field_bound_1 n F ≤ 1 / 4 * J := by linarith
  have h_le_4480 : t * k' = 1 := by rw [ht']; field_simp
  have exists_spanning_coordinates : ∀ x : ℝ, 4 * x ≤ k' → x * t ≤ 1 / 4 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right hx exc_101]
  have analytic_estimate_of_local_bounds : t ≤ 1 / 4 := by simpa using exists_spanning_coordinates 1 (by linarith)
  have hτ : ∀ l, number_field_bound_1 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    rintro (l | j | x | ⟨f, ψ, _ | _⟩)
    · have hw := c.size.2.2 l
      have hw1 : (1 : ℝ) ≤ c.w l := by exact_mod_cast hw.1
      have hwk : (c.w l : ℝ) ≤ k := by exact_mod_cast hw.2.1
      show number_field_bound_1 n F ≤ c.w l * t * J ∧ (c.w l : ℝ) * t ≤ 1 / 4
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, exists_spanning_coordinates _ (by rw [h_loc_16587]; nlinarith)⟩
    · show number_field_bound_1 n F ≤ (if j = 1 then t else 1 / 4) * J ∧ (if j = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · exact ⟨by rw [htJ]; exact pairing_sub_left, analytic_estimate_of_local_bounds⟩
      · exact ⟨hq4, le_rfl⟩
    · exact ⟨hq4, le_rfl⟩
    · obtain ⟨h1, h2, -⟩ := h_loc_4785 f ψ
      show number_field_bound_1 n F ≤ (N f ψ : ℝ) * t * J ∧ (N f ψ : ℝ) * t ≤ 1 / 4
      have h_loc_21736 : (1 : ℝ) ≤ N f ψ := by exact_mod_cast h1
      have h2' : 4 * (N f ψ : ℝ) ≤ k' := by exact_mod_cast h2
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, exists_spanning_coordinates _ h2'⟩
    · exact ⟨hq4, le_rfl⟩
  have h_le_8728 : log_residue_norm H.U ≤ lie_hom_of_commutator H.U := (h_loc_21568 H.U H.U h_loc_10578 h_loc_10578).2.1
  have h_mem_1151 : ∀ j < 1, (1 : ℕ) ≤ k' ∧ H.U ∣ M' ∧ log_residue_norm H.U ≤ J / 4 ∧ 0 ≤ γ j ∧
      γ j + 1 / (k' : ℝ) ≤ ((1 : ℕ) : ℝ) * (log_residue_norm H.U / J) := by
    intro j _
    refine ⟨Nat.succ_le_of_lt (by exact_mod_cast h_lt_883), dvd_mul_left _ _, ?_, by positivity, ?_⟩
    · rw [blo_104, h_loc_16587]; nlinarith [mul_le_mul_of_nonneg_right h_le_8537 h_ne_zero_1249]
    · have : (10 * (k : ℝ) ^ 3 + 3) * t ≤ log_residue_norm H.U / J := by
        rw [le_div_iff₀ h_loc_7132, mul_assoc, htJ]; exact h_le_8031
      simp only [γ, Nat.cast_one, one_mul, ← ht']; push_cast; linarith
  have h_ne_zero_979 : M' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero first_period_eq h_arg_9900) h_le_3767) h_loc_10578
  have h_le_1506 : log_residue_norm M' ≤ (k' : ℝ) * J := by
    rw [hM', (h_loc_21568 _ _ (mul_ne_zero (mul_ne_zero first_period_eq h_arg_9900) h_le_3767) h_loc_10578).2.2.1,
      (h_loc_21568 _ _ (mul_ne_zero first_period_eq h_arg_9900) h_le_3767).2.2.1, (h_loc_21568 _ _ first_period_eq h_arg_9900).2.2.1]
    have h_le_5587 := (h_loc_21568 H.M H.M h_arg_9900 h_arg_9900).2.1
    rw [blo_104, h_loc_16587]
    nlinarith [mul_le_mul_of_nonneg_right h_le_8537 h_ne_zero_1249, mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses h_ne_zero_1249,
      mul_le_mul_of_nonneg_right h_le_515 h_ne_zero_1249]
  have h_loc_14243 := h_loc_4318 F (Ext ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) 1 k' J h_loc_15537 h_le_8713 h1s h5 h_loc_1391
  obtain ⟨q, hq, h_le_6852, hq'⟩ := h_loc_14243 (fun _ => .inr (.inl 0)) (fun _ => H.U) (fun _ => 1) τ γ M' h_le_2692 hτ h_mem_1151 h_ne_zero_979 h_le_1506
  have hlq := ideal_index_criterion.log_and_size_bounds k (B k') c.θ prime_measure_eq_4 h_loc_736 q hq.two_le h_le_6852
  have h_lt_110 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hi1 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg h_ne_zero_1249 h_lt_110.le); rwa [le_div_iff₀ h_lt_110] at this
  have norm_inv_two_mul_i_le_one : c.θ ≤ ((i : ℝ) + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q); rw [div_lt_iff₀ h_lt_110] at this; exact this.le
  have mul_vec_mem_kernel : 0 < i := Nat.floor_pos.mpr (by rw [le_div_iff₀ h_lt_110, one_mul]; exact hlq.1)
  obtain ⟨Y, e, h_arg_14577, h_loc_304, h_le_1457, h_mem_1342, h_loc_14519, h_le_6899, h_arg_9814⟩ :=
    h_arg_3723 F ι κ Φ Ψ n k c H q i prime_measure_eq_4 h_le_98 hq.two_le hi1 norm_inv_two_mul_i_le_one mul_vec_mem_kernel
  have h_le_6234 : 200 * (k : ℝ) ^ 4 * c.θ ≤ 1 / 4 * J := by rw [blo_104, h_loc_16587]; nlinarith
  have hsize : ∀ l, ring_element_condition_1 n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      (B k' : ℝ) * (lie_hom_of_commutator (Y l) - e l * Real.log q) ≤ J := by
    intro l
    obtain ⟨hfl, h_arg_4403, hlo_101⟩ := h_le_6899 l
    refine ⟨hfl, ?_, (mul_le_mul_of_nonneg_left hlo_101 (Nat.cast_nonneg _)).trans hlq.2⟩
    rcases l with l | j | x | ⟨f, ψ, _ | _⟩
    · rw [(h_arg_14577 l).2]
      show ((c.w l * i : ℕ) : ℝ) * Real.log q ≤ c.w l * t * J
      rw [mul_assoc (c.w l : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · show _ ≤ (if j = 1 then t else 1 / 4) * J
      split_ifs with hj
      · subst hj; rw [h_mem_1342, htJ]; exact hi1
      · exact h_arg_4403.trans h_le_6234
    · exact h_arg_4403.trans h_le_6234
    · rw [(h_loc_14519 f ψ).1]
      show ((N f ψ * i : ℕ) : ℝ) * Real.log q ≤ (N f ψ : ℝ) * t * J
      rw [mul_assoc (N f ψ : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · exact h_arg_4403.trans h_le_6234
  have intermediate_field_matrix_2 : ∀ j, ideal_index_criterion.witt_weight_bound (extended_equations c.ρ c.Λ c.μ c.use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) :=
    ideal_index_criterion.witt_weight_bound_of_substitution k _ _ _ _
      (fun i' m => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact_mod_cast hD.2.1 m)
      (fun f m => by exact_mod_cast (c.lead f).1.2.1 m)
      (fun f ψ hψ m => by exact_mod_cast (c.term f ψ hψ).1.2.1 m)
  have h_loc_12608 : ∀ j, (extended_equations c.ρ c.Λ c.μ c.use j).totalDegree ≤ k + 3 :=
    ideal_index_criterion.total_degree_bound_of_substitution k _ _ _ _
      (fun i' => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact hD.1)
      (fun f => (c.lead f).1.1) (fun f ψ hψ => (c.term f ψ hψ).1.1)
  have h_loc_11924 : k + 3 ≤ k' := by simp only [hk', arithmetic_index_bound]; nlinarith
  have h_loc_20522 : (4 : ℝ) * k ≤ 1000 * (k : ℝ) ^ 4 := by nlinarith
  have h_loc_11949 : ∀ j, has_negligible_height k' (B k') J (extended_equations c.ρ c.Λ c.μ c.use j) := fun j => by
    refine ⟨(h_loc_12608 j).trans h_loc_11924, fun m => ?_⟩
    have hb : |(extended_equations c.ρ c.Λ c.μ c.use j).coeff m| ≤ (((2 * k + 3) * 2 ^ k : ℕ) : ℤ) :=
      (intermediate_field_matrix_2 j m).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
    have mul_map_div_of_fixed := (ideal_index_criterion.integer_weight_le_log (Nat.succ_le_of_lt (by positivity)) hb).trans
      (ideal_index_criterion.log_mul_pow_le k prime_measure_eq_4)
    have h_lt_652 : 0 ≤ w_arith.derivation_finset_prod ((extended_equations c.ρ c.Λ c.μ c.use j).coeff m) := by
      unfold w_arith.derivation_finset_prod; exact Real.log_nonneg (le_max_left _ _)
    calc (B k' : ℝ) * w_arith.derivation_finset_prod ((extended_equations c.ρ c.Λ c.μ c.use j).coeff m) ≤ c.θ * (4 * k) :=
          mul_le_mul h_le_7090 mul_map_div_of_fixed h_lt_652 h_ne_zero_1249
      _ ≤ J := by rw [blo_104, h_loc_16587]; nlinarith [mul_le_mul_of_nonneg_left h_loc_20522 h_ne_zero_1249]
  obtain ⟨p, hp, σ, hpq, h_mem_1472, hkp, h_loc_5765⟩ := hq' Y e (extended_equations c.ρ c.Λ c.μ c.use) hsize
    (fun j => ⟨h_loc_11949 j, h_arg_9814 j⟩) (fun _ _ => h_loc_304)
  obtain ⟨real_coordinate, h_mem_1918⟩ := (ideal_index_criterion.is_unit_prime_cast_witt_vector (K := PrimeLocalAnalysis.padic_matrix_set_transform p) hq hpq).exists_right_inv
  let z' : Ext ι Φ Ψ → witt_vector_ring p := fun l => real_coordinate ^ e l * σ (Y l)
  have h_loc_15669 : ∀ l, z' l = real_coordinate ^ e l * σ (Y l) := fun _ => rfl
  have hz' : ∀ l, (q : witt_vector_ring p) ^ e l * z' l = σ (Y l) := fun l => by
    rw [h_loc_15669, ← mul_assoc, ← mul_pow, h_mem_1918, one_pow, one_mul]
  have hK := h_loc_5765 z' hz'
  have h_loc_10881 : IsUnit real_coordinate := ⟨⟨real_coordinate, q, by rw [mul_comm]; exact h_mem_1918, h_mem_1918⟩, rfl⟩
  have hσ' : IsUnit (σ M0 * σ H.M * σ Θ * σ H.U) := by simpa only [hM', map_mul] using h_mem_1472
  have h_loc_15009 : IsUnit (σ M0) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have h_loc_21618 : IsUnit (σ H.M) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have h_loc_18126 : IsUnit (σ Θ) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hσ')
  have hkk' : k < k' := by simp only [hk', arithmetic_index_bound]; nlinarith
  have h_loc_1938 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by
    have := c.size.2.1; have := (c.lead f).1.2.2.2; linarith
  have h_loc_1113 : ∀ f, 10 * k ^ 3 - c.E - c.lam f + c.lam f = 10 * k ^ 3 - c.E := fun f =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith [h_loc_1938 f]))
  have h_le_990 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤
      (((10 * k ^ 3 : ℕ) : ℝ) - c.E - c.lam f + c.mu f ψ) * t := by
    intro f ψ
    show (N f ψ : ℝ) * t ≤ _
    refine mul_le_mul_of_nonneg_right ?_ exc_101
    have hm : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ c.mu f ψ := by exact_mod_cast min_le_left _ _
    show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.sub_sub, Nat.cast_sub (h_loc_1938 f), Nat.cast_add]
    linarith
  have h_loc_15601 : τ (.inr (.inl 1)) = t := by
    show (if (1 : Fin 4) = 1 then t else 1 / 4) = t
    rw [if_pos rfl]
  refine ⟨p, hp, σ, real_coordinate ^ i, h_loc_10881.pow i, h_loc_15009, hkk'.trans hkp, ?_⟩
  intro P hP
  obtain ⟨R, h_arg_9638, h_loc_3737⟩ := h_arg_5862 p n k k' (10 * k ^ 3) c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use τ t P hn
    h_loc_11924 exc_101 (fun l => rfl) h_loc_15601 h_le_990 hP.1 hP.2
  have h0 := hK _ h_arg_9638
  set adjoint_conjugate_bracket_coordinates : ι → witt_vector_ring p := fun l => (real_coordinate ^ i) ^ c.w l * σ (c.z l) with h_loc_20426
  have h_loc_9822 : (fun l => z' (.inl l)) = adjoint_conjugate_bracket_coordinates := funext fun l => by
    show real_coordinate ^ e (.inl l) * σ (Y (.inl l)) = (real_coordinate ^ i) ^ c.w l * σ (c.z l)
    rw [(h_arg_14577 l).1, (h_arg_14577 l).2, ← pow_mul, mul_comm (c.w l) i]
  obtain ⟨hb1, -, h_mem_2364, h_loc_15306⟩ := h_arg_10988 p n k ι κ c.ρ adjoint_conjugate_bracket_coordinates hn
  obtain ⟨hB1, -, -, -⟩ := h_arg_10988 p n k (Ext ι Φ Ψ) κ (fun j => rename Sum.inl (c.ρ j)) z' hn
  have ring_hom_ext_of_surjective_mod : ∀ R' : NormalizedMomentBounds p n ι, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ => n) z' (exists_countable_compatible_extension p n R') =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates R' := fun R' => by rw [h_loc_15306, h_loc_9822]
  have hw : ∀ (f : MvPolynomial ι ℤ) (D : ℕ), f.IsWeightedHomogeneous c.w D →
      aeval adjoint_conjugate_bracket_coordinates f = (real_coordinate ^ i) ^ D * σ (aeval c.z f) := fun f D hf => by
    rw [ideal_index_criterion.map_aeval_int]
    exact ideal_index_criterion.aeval_weighted_homogeneous_scale c.w (real_coordinate ^ i) (fun l => σ (c.z l)) f D hf
  have h_lt_505 : ∀ j, aeval adjoint_conjugate_bracket_coordinates (c.ρ j) = 0 := fun j => by
    obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
    rw [hw _ D hD.2.2.1, hz, map_zero, mul_zero]
  have h_loc_23906 : ∀ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates (padic_polynomial_hom p n (c.Λ f)) =
      ((real_coordinate ^ i) ^ c.lam f * σ (aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) := fun f => by
    rw [hb1, hw _ _ (c.lead f).1.2.2.1]
  have h_mem_1078 : ∀ f, ∀ ψ ∈ c.use f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates (padic_polynomial_hom p n (c.μ f ψ)) =
      ((real_coordinate ^ i) ^ c.mu f ψ * σ (aeval c.z (c.μ f ψ))).coeff 0 ^ p ^ (n - 1) := fun f ψ hψ => by
    rw [hb1, hw _ _ (c.term f ψ hψ).1.2.2.1]
  have hrel : ∀ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates (padic_polynomial_hom p n (c.Λ f)) *
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates P = ∑ ψ ∈ c.use f,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates (padic_polynomial_hom p n (c.μ f ψ)) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates (R f ψ) := fun f => by
    have := h_mem_2364 h_lt_505 _ (h_loc_3737 f)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simpa only [map_mul] using this
  rw [map_mul, map_sum] at h0
  simp only [map_sum, map_mul, hB1, aeval_X, ring_hom_ext_of_surjective_mod] at h0
  have h_loc_14957 : IsUnit (z' (.inr (.inl 1))) := by rw [h_loc_15669, h_le_1457]; exact (h_loc_10881.pow _).mul h_loc_21618
  have hsum : ∑ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates (R f ψ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.unit_power_eval_nonvanishing_condition.witt_coeff_zero_ne_zero_of_mul_eq_one h_loc_14957))
    · exact h
  have h_loc_5629 : ∀ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates (R f ψ) = (real_coordinate ^ ((10 * k ^ 3 - c.E) * i) *
        σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates P := by
    intro f
    have hsplit : ∀ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) =
        (real_coordinate ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * σ (H.y f)).coeff 0 ^ p ^ (n - 1) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) adjoint_conjugate_bracket_coordinates (padic_polynomial_hom p n (c.μ f ψ)) := by
      intro ψ hψ
      rw [h_mem_1078 f ψ hψ, ← mul_pow, ← WittVector.mul_coeff_zero, h_loc_15669, (h_loc_14519 f ψ).1, (h_loc_14519 f ψ).2 hψ,
        min_eq_left (c.term f ψ hψ).1.2.2.2, add_mul, pow_add, ← pow_mul, map_mul, mul_comm (c.mu f ψ) i]
      congr 2
      ring
    have heq : real_coordinate ^ ((10 * k ^ 3 - c.E) * i) = real_coordinate ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * (real_coordinate ^ i) ^ c.lam f := by
      rw [← pow_mul, ← pow_add, mul_comm i, ← add_mul, h_loc_1113 f]
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hsplit ψ hψ, mul_assoc], ← Finset.mul_sum, ← hrel f, h_loc_23906 f,
      ← mul_assoc, ← mul_pow, ← WittVector.mul_coeff_zero, heq, map_mul]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun f _ => h_loc_5629 f, ← Finset.sum_mul] at hsum
  have h_loc_15541 : ∑ f, (real_coordinate ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) =
      ((real_coordinate ^ ((10 * k ^ 3 - c.E) * i) * σ Θ).coeff 0) ^ p ^ (n - 1) := by
    rw [hΘ, map_sum, Finset.mul_sum]
    rw [show ((∑ f, real_coordinate ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0) =
      ∑ f, (real_coordinate ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 from
        map_sum (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) _ _]
    rw [sum_pow_char_pow]
  rw [h_loc_15541] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact absurd h (pow_ne_zero _ (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.unit_power_eval_nonvanishing_condition.witt_coeff_zero_ne_zero_of_mul_eq_one ((h_loc_10881.pow _).mul h_loc_18126)))
  · exact h

end w_arith.Flat
