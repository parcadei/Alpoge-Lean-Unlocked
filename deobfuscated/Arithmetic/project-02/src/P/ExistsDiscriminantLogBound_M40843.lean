import P.CoordinateDerivationData_M72587
import P.FgAdjoinAndIsTranscendenceBasis_M69339
import P.NumberFieldPolynomialRelationHolds_M31113

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module

namespace coefficient_height_bound_3

theorem exists_discriminant_log_bound (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * arithmetic_index_bound k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (h_le_6852 : (q : ℝ) ≤ 2 * ((arithmetic_index_bound k : ℝ) * θ) ^ 10) :
    (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) ≤ arithmetic_index_bound k * θ := by
  set K : ℝ := ((arithmetic_index_bound k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, arithmetic_index_bound]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_13761 : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hθs : s ^ 2 * L ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have det_eq_weight_two_minor : 0 ≤ s ^ 2 := sq_nonneg _
  have h_loc_10794 : s ^ 2 ≤ θ := le_trans (le_mul_of_one_le_right det_eq_weight_two_minor hL) hθs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have h_ne_zero_1249 : 0 ≤ θ := le_trans (sq_nonneg _) h_loc_10794
  have rea_104 : r ^ 2 = θ := Real.sq_sqrt h_ne_zero_1249
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le h_loc_10794
  have hr0 : 0 < r := by linarith
  have h_le_1331 : K * θ ≤ r ^ 3 := by rw [← rea_104]; nlinarith
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have exh_100 : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log tan_101 h_le_6852
    have h_lt_489 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left h_loc_10794 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log h_lt_489 h_le_1331
    rw [Real.log_pow] at e2
    have spe_100 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  have h_loc_16921 : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
  have h_loc_24262 : (620 : ℝ) * (k : ℝ) ^ 4 ≤ K := by rw [← hK1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ k by linarith) 4]
  have A : (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ θ / 100 := by
    calc (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ Q * (20 * k ^ 4 * (31 * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exh_100 (by positivity)) hQ
      _ = (620 * (k : ℝ) ^ 4) * (Q * r) := by ring
      _ ≤ K * (Q * r) := mul_le_mul_of_nonneg_right h_loc_24262 (by positivity)
      _ = (Q * (100 * K)) * r / 100 := by ring
      _ ≤ r * r / 100 := by gcongr
      _ = θ / 100 := by rw [← rea_104]; ring
  have hQs : (Q : ℝ) ≤ s ^ 2 := by nlinarith
  have B : (Q : ℝ) * L ≤ θ := le_trans (mul_le_mul_of_nonneg_right hQs (by linarith)) hθs
  have : (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) = Q * (20 * k ^ 4 * Real.log q) + 2 * (Q * L) := by ring
  rw [this]
  nlinarith

theorem eval_weighted_homogeneous_smul {σ' R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {w : σ' → ℕ}
    {P : MvPolynomial σ' ℤ} {D : ℕ} (hP : P.IsWeightedHomogeneous w D) (u : S) (s : σ' → R) :
    aeval (fun l => u ^ w l * φ (s l)) P = u ^ D * φ (aeval s P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = D := hP (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, eq_intCast, map_intCast, ← hw, smul_eq_mul]
  simp only [mul_comm (m _) (w _)]
  ring

theorem witt_weight_bound_nat_cast_mul_var {σ' : Type} (j : ℕ) (s : σ') :
    ideal_index_criterion.witt_weight_bound ((j : MvPolynomial σ' ℤ) * X s) j := fun m => by
  classical
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ' ℤ), coeff_C_mul, coeff_X']
  split_ifs <;> simp

theorem witt_weight_bound_family {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι)
    (hρ : ∀ i, ideal_index_criterion.witt_weight_bound (ρ i) (2 ^ k)) (hΛ : ∀ f, ideal_index_criterion.witt_weight_bound (Λ f) (2 ^ k))
    (hμ : ∀ f, ∀ ψ ∈ use f, ideal_index_criterion.witt_weight_bound (μ f ψ) (2 ^ k)) (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) :
    ideal_index_criterion.witt_weight_bound (universal_coordinate_substitution ρ Λ μ use x j r) ((2 * Fintype.card Φ + 3) * 2 ^ k * (j + 3)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases r with i | b | ⟨f, ψ⟩
  · exact ((ideal_index_criterion.witt_weight_bound_of_substitution k ρ Λ μ use hρ hΛ hμ i).rename Sum.inl_injective).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  · cases b
    · exact (((ideal_index_criterion.witt_weight_bound_variable_1 _).fg_adjoin_and_is_transcendence_basis (ideal_index_criterion.witt_weight_bound_variable_1 _)).fg_adjoin_and_is_transcendence_basis
        (witt_weight_bound_nat_cast_mul_var j _)).mono (by nlinarith)
    · exact (((ideal_index_criterion.witt_weight_bound_variable_1 _).fg_adjoin_and_is_transcendence_basis ((ideal_index_criterion.witt_weight_bound_variable_1 _).filtered_taylor_x_mul _)).fg_adjoin_and_is_transcendence_basis
        ((ideal_index_criterion.witt_weight_bound_variable_1 _).filtered_taylor_x_mul _)).mono (by nlinarith)
  · simp only [universal_coordinate_substitution]
    split_ifs with hψ
    · exact (((ideal_index_criterion.witt_weight_bound_variable_1 _).filtered_taylor_x_mul _).fg_adjoin_and_is_transcendence_basis
        (((hμ f ψ hψ).rename (Sum.inl_injective.comp Sum.inl_injective)).filtered_taylor_x_mul _)).mono (by nlinarith)
    · exact fun m => by simp; positivity

theorem total_degree_bound_family {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) : (universal_coordinate_substitution ρ Λ μ use x j r).totalDegree ≤ k + 3 := by
  have h_loc_12064 : ∀ s t : combined_index_type ι Φ Ψ, (X s * X t : MvPolynomial (combined_index_type ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    ideal_index_criterion.total_degree_variable_mul_le s (by rw [totalDegree_X])
  have hX : ∀ s : combined_index_type ι Φ Ψ, (X s : MvPolynomial (combined_index_type ι Φ Ψ) ℤ).totalDegree ≤ 1 := fun s => by rw [totalDegree_X]
  have h_loc_15354 : ∀ s : combined_index_type ι Φ Ψ, ((j : MvPolynomial (combined_index_type ι Φ Ψ) ℤ) * X s).totalDegree ≤ 1 := fun s => by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (combined_index_type ι Φ Ψ) ℤ)]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  rcases r with i | b | ⟨f, ψ⟩
  · exact (totalDegree_rename_le _ _).trans (ideal_index_criterion.total_degree_bound_of_substitution k ρ Λ μ use hρ hΛ hμ i)
  · cases b
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hX _).trans (by omega)))) ((h_loc_15354 _).trans (by omega)))
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((h_loc_12064 _ _).trans (by omega)))) ((h_loc_12064 _ _).trans (by omega)))
  · simp only [universal_coordinate_substitution]
    split_ifs with hψ
    · exact (totalDegree_sub _ _).trans (max_le ((h_loc_12064 _ _).trans (by omega))
        ((ideal_index_criterion.total_degree_variable_mul_le _ ((totalDegree_rename_le _ _).trans (hμ f ψ hψ))).trans (by omega)))
    · simp

theorem mul_le_arithmetic_index_mul (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * arithmetic_index_bound k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ) (y : ℝ) (hy : y ≤ 4 * k + 3 * L) :
    (Q : ℝ) * y ≤ arithmetic_index_bound k * θ := by
  have h_le_313 : Q * (4 * k + 3) ≤ 100 * arithmetic_index_bound k * (Q + 1) := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : arithmetic_index_bound k = 1000 * k ^ 4 := rfl
    rw [this]; nlinarith
  have hs1 : 1 ≤ 100 * arithmetic_index_bound k * (Q + 1) := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < arithmetic_index_bound k := by show 0 < 1000 * k ^ 4; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)
    positivity)
  set s : ℕ := 100 * arithmetic_index_bound k * (Q + 1) with hs
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hQs : ((Q * (4 * k + 3) : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast h_le_313.trans hss
  push_cast at hQs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_ne_zero_1249 : 0 ≤ θ := le_trans (by positivity) hθ
  have hK : (1 : ℝ) ≤ arithmetic_index_bound k := by exact_mod_cast (show 1 ≤ arithmetic_index_bound k from Nat.one_le_iff_ne_zero.2 (by
    show 1000 * k ^ 4 ≠ 0; positivity))
  calc (Q : ℝ) * y ≤ Q * (4 * k + 3 * L) := mul_le_mul_of_nonneg_left hy hQ
    _ ≤ Q * ((4 * k + 3) * L) := mul_le_mul_of_nonneg_left (by nlinarith) hQ
    _ = (Q * (4 * k + 3)) * L := by ring
    _ ≤ ((s ^ 2 : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right (by push_cast; exact hQs) (by linarith)
    _ ≤ θ := hθ
    _ ≤ arithmetic_index_bound k * θ := le_mul_of_one_le_left h_ne_zero_1249 hK

end coefficient_height_bound_3

set_option maxHeartbeats 1000000 in
theorem coefficient_height_le : coefficient_height_bound_3 := by
  intro h_arg_9009 h_arg_10988 h_loc_3106 h_arg_11005 h_arg_267 E n a B hE hn ha h_loc_4318
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c x hι hκ h_loc_1375 hak hx complex_function_pairing
  by_contra hlt
  push_neg at hlt
  have prime_measure_eq_4 : 3 ≤ k := ha.trans hak
  have h_le_98 : Fintype.card Φ ≤ k := by
    have : Fintype.card Φ ≤ Fintype.card Φ * (Fintype.card Ψ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨H⟩ := h_arg_9009 F ι κ Φ Ψ n k c hn h_le_98
  obtain ⟨j, a₁, M₁, β, hj, ha₁, hM₁, hβ, h_arg_7355, h_arg_7093, h_arg_2085, h_le_4283, com_102⟩ := h_loc_3106 F ι κ Φ Ψ n k c H x hn prime_measure_eq_4 h_le_98 hx
  set k' : ℕ := arithmetic_index_bound k with hk'
  set J : ℝ := (k' : ℝ) * c.θ with blo_104
  set t : ℝ := c.θ / J with ht
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg this]
  have hLE : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ exists_normalized_moment_derivative
  have h_loc_22416 : ((sequence_bound_3 B k : ℕ) : ℝ) * (1 + Real.log (finrank ℚ F)) ≤ c.θ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ exists_normalized_moment_derivative (by omega)) (by positivity)) hlt
  have h_loc_14261 : (((100 * arithmetic_index_bound k * (B (arithmetic_index_bound k) + 1)) ^ 2 : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (by positivity) hLE) hlt
  have h_loc_4498 : (1 : ℝ) ≤ k' := by
    have : 1 ≤ k' := by
      have h4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      show 1 ≤ 1000 * k ^ 4; omega
    exact_mod_cast this
  have h_le_5931 : (1 : ℝ) ≤ c.θ := le_trans (by
    have : 1 ≤ (100 * arithmetic_index_bound k * (B (arithmetic_index_bound k) + 1)) ^ 2 := Nat.one_le_pow _ _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
        (Nat.succ_pos _))
    exact_mod_cast this) h_loc_14261
  have h_ne_zero_1249 : 0 < c.θ := by linarith
  have h_loc_16021 : 0 < J := by positivity
  have mem_base_of_mem_dvr_localizations : t = 1 / k' := by rw [ht, blo_104]; field_simp
  have exc_101 : 0 ≤ t := by rw [mem_base_of_mem_dvr_localizations]; positivity
  let τ : combined_index_type ι Φ Ψ → ℝ := Sum.elim
    (Sum.elim (fun l => c.w l * t) (Sum.elim (fun i : Fin 4 => if i = 1 then t else 1 / 4)
      (Sum.elim (fun _ => 1 / 4) (fun y : Φ × Ψ × Bool => bif y.2.2 then 1 / 4 else
        ((10 * k ^ 3 - c.E - c.lam y.1 + min (c.mu y.1 y.2.1) (k ^ 2) : ℕ) : ℝ) * t))))
    (Sum.elim (fun i : Fin 5 => if i = 0 then t else if i = 3 then t / 2 else 1 / 4)
      (fun f => ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t))
  let pl : ℕ → combined_index_type ι Φ Ψ := fun i => if i = 0 then .inl (.inr (.inl 0)) else .inr (.inl 0)
  let stable_under_fiber_extension : ℕ → 𝓞 F := fun i => if i = 0 then H.U else a₁
  let g : ℕ → ℕ := fun i => if i = 0 then 1 else 60 * k ^ 4
  let γ : ℕ → ℝ := fun i => if i = 0 then (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t else
    (((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set analytic_polynomial_bound_3 : 𝓞 F := H.M * Θ * H.U * a₁ * M₁ * β with hMb
  have h_loc_21568 := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F
  have h_loc_1938 : ∀ f, c.E + c.lam f + 1 ≤ 10 * k ^ 3 := fun f => by
    have h1 := c.size.2.1
    have h2 := (c.lead f).1.2.2.2
    have h3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_le_8537 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
  have h_loc_6550 : k' = 1000 * k ^ 4 := rfl
  have hk12 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have h_le_7185 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_5910 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_loc_1285 : (3 : ℝ) ≤ k := by exact_mod_cast prime_measure_eq_4
  have h_loc_1992 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by rw [h_loc_6550]; push_cast; ring
  have h_loc_22152 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have htJ : t * J = c.θ := by rw [ht]; field_simp
  have h_le_456 : c.θ ≤ J := by rw [blo_104]; exact le_mul_of_one_le_left h_ne_zero_1249.le h_loc_4498
  have h_loc_15505 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have ten_101 : ∀ m : ℕ, 3 * (k : ℝ) ^ m * c.θ ≤ (k : ℝ) ^ (m + 1) * c.θ := fun m => by
    apply mul_le_mul_of_nonneg_right _ h_ne_zero_1249.le
    rw [pow_succ, mul_comm 3]; exact mul_le_mul_of_nonneg_left h_loc_1285 (by positivity)
  have hp0 := ten_101 0
  have hp1 := ten_101 1
  have hp2 := ten_101 2
  have hp3 := ten_101 3
  norm_num at hp0 hp1 hp2 hp3
  have pairing_sub_left : number_field_bound_1 n F ≤ c.θ / 8 := by linarith [hx.2.1]
  have h_le_5071 : Fintype.card (combined_index_type ι Φ Ψ) ≤ 7 * a := by
    simp only [combined_index_type, Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [h_loc_1375]
  have h_le_1152 : Fintype.card ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) ≤ 7 * a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit]
    nlinarith [h_loc_1375]
  have h_le_3745 : B k' ≤ sequence_bound_3 B k := by
    unfold sequence_bound_3
    calc B k' ≤ B k' + 1 := Nat.le_succ _
      _ ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h_loc_13168 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J := by
    have := (Nat.cast_le (α := ℝ)).2 h_le_3745
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (sequence_bound_3 B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ c.θ := hlt
      _ ≤ J := h_le_456
  have key : ∀ r : ℝ, 1 / 8 ≤ r → r ≤ k' / 4 → number_field_bound_1 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    constructor
    · rw [mul_assoc, htJ]; have := mul_le_mul_of_nonneg_right h1 h_ne_zero_1249.le; linarith
    · rw [mem_base_of_mem_dvr_localizations, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have h_loc_15900 : ∀ r : ℕ, 1 ≤ r → r ≤ 250 * k ^ 4 → number_field_bound_1 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    refine key r (by have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                     linarith) ?_
    have : (r : ℝ) ≤ 250 * (k : ℝ) ^ 4 := by exact_mod_cast h2
    rw [h_loc_1992]; linarith
  have h_lt_1010 : (k' : ℝ) / 4 * t = 1 / 4 := by rw [mem_base_of_mem_dvr_localizations]; field_simp
  have hτ : ∀ l, number_field_bound_1 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    have h_le_3817 : number_field_bound_1 n F ≤ 1 / 4 * J ∧ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have := key (k' / 4) (by rw [h_loc_1992]; linarith) le_rfl
      rwa [h_lt_1010] at this
    rintro ((l | i | y | ⟨f, ψ, b⟩) | i | f)
    · have h1 := (c.size.2.2 l).1
      have h2 := (c.size.2.2 l).2.1
      exact h_loc_15900 (c.w l) h1 (by omega)
    · show number_field_bound_1 n F ≤ (if i = 1 then t else 1 / 4) * J ∧ (if i = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using h_loc_15900 1 le_rfl (by omega)
      · exact h_le_3817
    · exact h_le_3817
    · cases b
      · have h_loc_19097 := h_loc_1938 f
        exact h_loc_15900 (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) (by omega)
          (by have := Nat.min_le_right (c.mu f ψ) (k ^ 2); omega)
      · exact h_le_3817
    · show number_field_bound_1 n F ≤ (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) * J ∧
        (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using h_loc_15900 1 le_rfl (by omega)
      · have := key (1 / 2) (by norm_num) (by rw [h_loc_1992]; linarith)
        rwa [one_div_mul_eq_div] at this
      · exact h_le_3817
    · have h_loc_19097 := h_loc_1938 f
      exact h_loc_15900 (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) (by omega) (by omega)
  have eva_108 := H.ne
  have h_ne_zero_762 : analytic_polynomial_bound_3 ≠ 0 := by
    simp only [hMb]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero eva_108.2.2.1 eva_108.2.2.2) eva_108.2.1) ha₁) hM₁) hβ
  have h_loc_21248 : ∀ y : 𝓞 F, y ≠ 0 → log_residue_norm y ≤ lie_hom_of_commutator y := fun y hy => (h_loc_21568 y y hy hy).2.1
  have h_le_8031 : log_residue_norm H.U ≤ 14 * k ^ 3 * c.θ := (h_loc_21248 _ eva_108.2.1).trans H.small.2.2.2.1
  have h_le_8430 : log_residue_norm a₁ ≤ 2 * c.θ := (h_loc_21248 _ ha₁).trans h_arg_7093
  have h_mem_1151 : ∀ sec_103 < 2, g sec_103 ≤ k' ∧ stable_under_fiber_extension sec_103 ∣ analytic_polynomial_bound_3 ∧ log_residue_norm (stable_under_fiber_extension sec_103) ≤ J / 4 ∧ 0 ≤ γ sec_103 ∧
      γ sec_103 + 1 / k' ≤ g sec_103 * (log_residue_norm (stable_under_fiber_extension sec_103) / J) := by
    intro sec_103 h_loc_15441
    have h_le_4501 : J = k' * c.θ := blo_104
    have h_loc_12961 : (1 : ℝ) / k' = c.θ / J := by rw [h_le_4501]; field_simp
    interval_cases sec_103
    · simp only [g, stable_under_fiber_extension, γ, if_pos rfl]
      refine ⟨by omega, ⟨H.M * Θ * a₁ * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [h_le_4501, h_loc_1992]; linarith
      · have hp := H.place.2
        rw [← mem_base_of_mem_dvr_localizations, ht, Nat.cast_one, one_mul]
        rw [show (((10 * k ^ 3 : ℕ) : ℝ) + 1) * (c.θ / J) + c.θ / J = (((10 * k ^ 3 : ℕ) : ℝ) + 2) * c.θ / J by ring]
        apply div_le_div_of_nonneg_right _ h_loc_16021.le
        push_cast at hp ⊢; linarith
    · simp only [g, stable_under_fiber_extension, γ, if_neg one_ne_zero]
      refine ⟨by omega, ⟨H.M * Θ * H.U * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [h_le_4501, h_loc_1992]; linarith
      · rw [h_loc_12961, ht]
        rw [show ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * (c.θ / J) + c.θ / J)
          = ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 2 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * c.θ) / J by ring]
        rw [show ((60 * k ^ 4 : ℕ) : ℝ) * (log_residue_norm a₁ / J) = (((60 * k ^ 4 : ℕ) : ℝ) * log_residue_norm a₁) / J by ring]
        apply div_le_div_of_nonneg_right _ h_loc_16021.le
        push_cast
        have := mul_le_mul_of_nonneg_left h_arg_7355 (show (0 : ℝ) ≤ 60 * (k : ℝ) ^ 4 by positivity)
        linarith
  have h_le_8197 : log_residue_norm analytic_polynomial_bound_3 ≤ k' * J := by
    have e1 := (h_loc_21568 _ _ eva_108.2.2.1 eva_108.2.2.2).2.2.1
    have n1 := mul_ne_zero eva_108.2.2.1 eva_108.2.2.2
    have e2 := (h_loc_21568 _ _ n1 eva_108.2.1).2.2.1
    have power_growth_estimate_of_le_pow := mul_ne_zero n1 eva_108.2.1
    have spe_100 := (h_loc_21568 _ _ power_growth_estimate_of_le_pow ha₁).2.2.1
    have polynomial_bound_by_sixth_power := mul_ne_zero power_growth_estimate_of_le_pow ha₁
    have finite_prime_condition_of_max_valuation_diff := (h_loc_21568 _ _ polynomial_bound_by_sixth_power hM₁).2.2.1
    have eight_mul_sq_le_add_three_cube := mul_ne_zero polynomial_bound_by_sixth_power hM₁
    have integral_polynomial_hypothesis_of_aux_conditions := (h_loc_21568 _ _ eight_mul_sq_le_add_three_cube hβ).2.2.1
    have evr_100 := (h_loc_21248 _ eva_108.2.2.1).trans H.small.2.2.1
    have blm_100 := H.small.2.2.2.2
    have par_102 := (h_loc_21248 _ hM₁).trans h_arg_2085
    have auxiliary_height_bound := (h_loc_21248 _ hβ).trans h_le_4283
    rw [hMb, integral_polynomial_hypothesis_of_aux_conditions, finite_prime_condition_of_max_valuation_diff, spe_100, e2, e1]
    have : (k' : ℝ) * J = 1000 * (k : ℝ) ^ 4 * (1000 * (k : ℝ) ^ 4 * c.θ) := by rw [blo_104, h_loc_1992]
    rw [this]
    have hsum : log_residue_norm H.M + log_residue_norm Θ + log_residue_norm H.U + log_residue_norm a₁ + log_residue_norm M₁ + log_residue_norm β ≤
        1000 * (k : ℝ) ^ 4 * c.θ := by linarith
    refine hsum.trans ?_
    have h_loc_23187 : 0 ≤ 1000 * (k : ℝ) ^ 4 * c.θ := by positivity
    exact le_mul_of_one_le_left h_loc_23187 (by linarith)
  have h_loc_14243 := h_loc_4318 F (combined_index_type ι Φ Ψ) ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) 2 k' J h_le_5071 h_le_1152 (by omega)
    (by omega) h_loc_13168
  obtain ⟨q, hq, h_le_6852, hq'⟩ := h_loc_14243 pl stable_under_fiber_extension g τ γ analytic_polynomial_bound_3 (by linarith) hτ h_mem_1151 h_ne_zero_762 h_le_8197
  obtain ⟨hlq, h_arg_8516⟩ := ideal_index_criterion.log_and_size_bounds k (B (arithmetic_index_bound k)) c.θ prime_measure_eq_4 h_loc_14261 q hq.two_le h_le_6852
  have h_lt_1202 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have h_le_91 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg h_ne_zero_1249.le h_lt_1202.le)
    rw [← hi] at this
    exact (le_div_iff₀ h_lt_1202).1 this
  have h_le_3835 : c.θ ≤ (i + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q)
    rw [← hi] at this
    exact ((div_le_iff₀ h_lt_1202).1 this.le)
  have mul_vec_mem_kernel : 0 < i := Nat.floor_pos.2 ((one_le_div h_lt_1202).2 hlq)
  obtain ⟨Y, e, h_arg_14577, h_loc_304, ⟨h_le_1457, h_mem_1342⟩, h_loc_7458, ⟨h_loc_20638, h_loc_7203⟩, ⟨h_arg_14442, h_arg_8364⟩, h_loc_8393, h_le_6899, h_arg_9814⟩ :=
    com_102 q i hq.two_le h_le_91 h_le_3835 mul_vec_mem_kernel
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ l, ring_element_condition_1 n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      ((B k' : ℕ) : ℝ) * (lie_hom_of_commutator (Y l) - e l * Real.log q) ≤ J := by
    have hlo_101 := coefficient_height_bound_3.exists_discriminant_log_bound k (B k') c.θ (1 + Real.log (finrank ℚ F)) prime_measure_eq_4 exists_normalized_moment_derivative h_loc_22416 q hq.two_le h_le_6852
    have h_le_6844 : ∀ l, e l * Real.log q ≤ 1 / 4 * J := fun l => by
      have := (h_le_6899 l).2.1
      have h_le_6623 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
      rw [blo_104, h_loc_1992]; linarith
    have h_loc_16958 : ∀ (r : ℕ) l, e l = r * i → e l * Real.log q ≤ r * t * J := fun r l hr => by
      rw [hr, mul_assoc, htJ]; push_cast
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_91 (by positivity)
    intro l
    obtain ⟨hf, h_le_2620, hlh⟩ := h_le_6899 l
    refine ⟨hf, ?_, ?_⟩
    · rcases l with ((l | i' | y | ⟨f, ψ, b⟩) | i' | f)
      · exact h_loc_16958 (c.w l) _ (h_arg_14577 l).2
      · show _ ≤ (if i' = 1 then t else 1 / 4) * J
        split_ifs with h1
        · subst h1; simpa using h_loc_16958 1 _ (by rw [h_mem_1342, one_mul])
        · exact h_le_6844 _
      · exact h_le_6844 _
      · cases b
        · exact h_loc_16958 _ _ (h_loc_7458 f ψ)
        · exact h_le_6844 _
      · show _ ≤ (if i' = 0 then t else if i' = 3 then t / 2 else 1 / 4) * J
        split_ifs with h0 h3
        · subst h0; simpa using h_loc_16958 1 _ (by rw [h_loc_7203, one_mul])
        · subst h3
          rw [h_arg_8364]
          have h2 : ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) / 2 := Nat.cast_div_le
          have : t / 2 * J = c.θ / 2 := by rw [div_mul_eq_mul_div, htJ]
          rw [this]
          nlinarith
        · exact h_le_6844 _
      · exact h_loc_16958 _ _ (h_loc_8393 f).2
    · calc ((B k' : ℕ) : ℝ) * (lie_hom_of_commutator (Y l) - e l * Real.log q)
          ≤ (B k' : ℝ) * (20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) :=
            mul_le_mul_of_nonneg_left hlh (by positivity)
        _ ≤ k' * c.θ := hlo_101
  have h_loc_11949 : ∀ r, has_negligible_height k' (B k') J (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j r) := by
    intro r
    have h_loc_19504 : ∀ i, ideal_index_criterion.witt_weight_bound (c.ρ i) (2 ^ k) := fun i m => by
      obtain ⟨D, hD⟩ := (c.rel i).1
      have := hD.2.1 m; push_cast; exact this
    have h_cont_85 : ∀ f, ideal_index_criterion.witt_weight_bound (c.Λ f) (2 ^ k) := fun f m => by
      have := (c.lead f).1.2.1 m; push_cast; exact this
    have h_loc_2581 : ∀ f, ∀ ψ ∈ c.use f, ideal_index_criterion.witt_weight_bound (c.μ f ψ) (2 ^ k) := fun f ψ hψ m => by
      have := (c.term f ψ hψ).1.2.1 m; push_cast; exact this
    refine ⟨(coefficient_height_bound_3.total_degree_bound_family k j _ _ _ _ x (fun i => ?_) (fun f => (c.lead f).1.1)
      (fun f ψ hψ => (c.term f ψ hψ).1.1) r).trans (by omega), fun m => ?_⟩
    · obtain ⟨D, hD⟩ := (c.rel i).1; exact hD.1
    have hc := coefficient_height_bound_3.witt_weight_bound_family k j _ _ _ _ x h_loc_19504 h_cont_85 h_loc_2581 r m
    have hA : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have mul_map_div_of_fixed := ideal_index_criterion.integer_weight_le_log (by nlinarith) hc
    refine le_trans (mul_le_mul_of_nonneg_left mul_map_div_of_fixed (Nat.cast_nonneg _)) ?_
    apply coefficient_height_bound_3.mul_le_arithmetic_index_mul k (B k') c.θ (1 + Real.log (finrank ℚ F)) prime_measure_eq_4 exists_normalized_moment_derivative h_loc_22416
    have has_matrix_derivative_at_ratio : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hA' : (1 : ℝ) ≤ ((2 * Fintype.card Φ + 3) * 2 ^ k : ℕ) := by exact_mod_cast hA
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log ((2 * Fintype.card Φ + 3) * 2 ^ k) ≤ 4 * k := by
      refine le_trans (Real.log_le_log (by positivity) ?_) (ideal_index_criterion.log_mul_pow_le k prime_measure_eq_4)
      push_cast
      have : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast h_le_98
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 : Real.log ((j : ℝ) + 3) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      have h_loc_9582 : Real.log ((j : ℝ) + 3) ≤ Real.log (8 * finrank ℚ F) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h_loc_9582
      have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
      have hlo_200 := Real.log_nonneg has_matrix_derivative_at_ratio
      push_cast at h_loc_9582
      linarith
    linarith
  obtain ⟨p, hp, σ, hpq, h_mem_1472, hkp, h_loc_5765⟩ := hq' Y e (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j) exists_ad_nilpotent_eigenvector_of_row_pairings
    (fun r => ⟨h_loc_11949 r, h_arg_9814 r⟩) (fun sec_103 h_loc_15441 => by interval_cases sec_103 <;> simp [pl, stable_under_fiber_extension, h_loc_304, h_loc_20638])
  obtain ⟨real_coordinate, h_mem_1918⟩ : ∃ real_coordinate : witt_vector_ring p, (q : witt_vector_ring p) * real_coordinate = 1 := by
    have eva_108 : ((q : ℕ) : PrimeLocalAnalysis.padic_matrix_set_transform p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p q]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 hd)
    have hu : IsUnit (q : witt_vector_ring p) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
      have := map_natCast (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) q
      rw [show (q : witt_vector_ring p).coeff 0 = WittVector.constantCoeff (q : witt_vector_ring p) from rfl, this]
      exact eva_108)
    exact hu.exists_right_inv
  let z' : combined_index_type ι Φ Ψ → witt_vector_ring p := fun l => real_coordinate ^ e l * σ (Y l)
  have hz' : ∀ l, (q : witt_vector_ring p) ^ e l * z' l = σ (Y l) := fun l => by
    simp only [z', ← mul_assoc, ← mul_pow, h_mem_1918, one_pow, one_mul]
  have hK := h_loc_5765 z' hz'
  obtain ⟨h, δ, log_height_linear_family, hhom, hδ, hmem⟩ := complex_function_pairing p (by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : arithmetic_index_bound k = 1000 * k ^ 4 := rfl
    omega)
  have hkk' : k + 3 ≤ k' := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : arithmetic_index_bound k = 1000 * k ^ 4 := rfl
    omega
  obtain ⟨h_loc_5753, h_arg_7501⟩ := h_arg_11005 F ι κ Φ Ψ p n k k' (10 * k ^ 3) (13 * k ^ 4 + 10 * k ^ 3) j c x pl g τ γ t h hn hkk' exc_101
    (by simp [pl]) (by simp [g]) (by simp [γ]) (fun l => rfl) (by simp [τ])
    (fun f ψ => by
      have hle : (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) + c.E + c.lam f ≤ 10 * k ^ 3 + c.mu f ψ := by
        have := h_loc_1938 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) exc_101)
    (fun f => by
      have hle : (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) + c.lam f ≤ 13 * k ^ 4 + 10 * k ^ 3 := by
        have := h_loc_1938 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) exc_101)
    hmem
  let index_le_threshold : Fin 6 → combined_index_type ι Φ Ψ :=
    ![.inl (.inl (x 0)), .inl (.inl (x 1)), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]
  have h2 := h_arg_267 p n k (2 * k + 2) k' (60 * k ^ 4) j δ (combined_index_type ι Φ Ψ) _ index_le_threshold (.inr (.inl false)) (.inr (.inl true))
    (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j) pl g τ γ (omega c.Λ) ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1) * t) h hn log_height_linear_family hhom
    hδ (by
      have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      have : arithmetic_index_bound k = 1000 * k ^ 4 := rfl
      omega) rfl rfl (by simp [pl, index_le_threshold]) (by simp [g]) h_loc_5753 (by
      apply le_of_eq
      simp [τ, γ, index_le_threshold]
      ring) h_arg_7501
  have h0 := hK _ h2
  rw [(h_arg_10988 p n k' (combined_index_type ι Φ Ψ) _ (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j) z' hn).1] at h0
  have hu : IsUnit (aeval z' (omega c.Λ * X (index_le_threshold 2) ^ k * X (index_le_threshold 5) ^ (60 * k ^ 4 + k))) := by
    have h_loc_10881 : IsUnit real_coordinate := ⟨⟨real_coordinate, q, by rw [mul_comm]; exact h_mem_1918, h_mem_1918⟩, rfl⟩
    have h_loc_25244 := h_mem_1472
    simp only [hMb, map_mul] at h_loc_25244
    have uβ := isUnit_of_mul_isUnit_right h_loc_25244
    have r1 := isUnit_of_mul_isUnit_left h_loc_25244
    have h_loc_423 := isUnit_of_mul_isUnit_right r1
    have r2 := isUnit_of_mul_isUnit_left r1
    have transform_germ_index := isUnit_of_mul_isUnit_right r2
    have add_le_mul_add_div := isUnit_of_mul_isUnit_left r2
    have mul_pow_add_sq_le := isUnit_of_mul_isUnit_left add_le_mul_add_div
    have matrix_sequence_hom := isUnit_of_mul_isUnit_left mul_pow_add_sq_le
    have h_loc_13277 := isUnit_of_mul_isUnit_right mul_pow_add_sq_le
    have h_loc_5629 : ∀ f, z' (.inr (.inr f)) * aeval (z' ∘ Sum.inl ∘ Sum.inl) (c.Λ f) =
        real_coordinate ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * (H.y f * aeval c.z (c.Λ f))) := by
      intro f
      have hcomp : (z' ∘ Sum.inl ∘ Sum.inl) = fun l => (real_coordinate ^ i) ^ c.w l * σ (c.z l) := by
        funext l
        simp only [Function.comp, z', (h_arg_14577 l).1, (h_arg_14577 l).2, ← pow_mul, mul_comm i]
      rw [hcomp, coefficient_height_bound_3.eval_weighted_homogeneous_smul σ (c.lead f).1.2.2.1]
      simp only [z', (h_loc_8393 f).1, (h_loc_8393 f).2, map_mul]
      have h_loc_19097 := h_loc_1938 f
      have hsplit : (13 * k ^ 4 + 10 * k ^ 3 - c.E) * i = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + i * c.lam f := by
        rw [mul_comm i, ← add_mul]; congr 1; omega
      rw [hsplit, pow_add, pow_mul real_coordinate i]
      ring
    have h_mem_2487 : aeval z' (omega c.Λ) =
        z' (.inl (.inr (.inl 1))) * (real_coordinate ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * Θ)) := by
      simp only [omega, map_mul, map_sum, aeval_X, aeval_rename, h_loc_5629]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [map_sum, Finset.mul_sum]
      simp only [map_mul]
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, h_mem_2487]
    refine ((IsUnit.mul ?_ (h_loc_10881.pow _ |>.mul ?_)).mul ?_).mul ?_
    · exact (h_loc_10881.pow _).mul (by rw [h_le_1457]; exact matrix_sequence_hom)
    · rw [map_mul]; exact uβ.mul h_loc_13277
    · exact ((h_loc_10881.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 0)))); rw [h_loc_20638]; exact transform_germ_index)).pow _
    · exact ((h_loc_10881.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 3)))); rw [h_arg_14442]; exact h_loc_423)).pow _
  have hc := (hu.map (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p))).ne_zero
  exact pow_ne_zero _ hc h0

end w_arith.Flat
