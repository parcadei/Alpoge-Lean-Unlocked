module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.CombineResidueCoordinatesBijective_M33401
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SiegelUniformizationFstOfProd_M67785
public import P.CardPiZmod_M77798
public import P.SubgradientEstimateOfAntitone_M53434
public import P.UltrascaleSqrtBound_M63919
public import P.UniformUpperTailLe_M62115

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem combine_residue_coordinates_bijective {Q₀ q' : σ → ℕ} (d : ∀ α, ZMod (q' α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => combine_residue_families_1 a d := by
  have e : (fun a : (∀ α, ZMod (Q₀ α)) => combine_residue_families_1 a d) =
      ⇑(Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))) := by
    funext a; rfl
  rw [e]; exact Equiv.bijective _


private theorem large_modulus_family_estimate (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q' : σ → ℕ} [∀ α, NeZero (q' α)] (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (y : Inv_100 w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (h_monic_37 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (h_loc_20828 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α) (h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (p α)) (J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α))
    (h₀ : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) y (δ * √(Fintype.card σ))) :
    Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (exists_algebraically_closed_lift 1 q' y)
      ((δ + neg_mul_error_bound sc 1) * √(Fintype.card σ)) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have polynomial_relation_iff : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ pol_110 (by norm_num))
  have first_period_eq : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_le_4732 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ := by positivity
  have h_le_944 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) polynomial_relation_iff
  have h_loc_1783 : ∀ α, (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := fun α => by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h_monic_37 α
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_mem_1226 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_lt_460 : ∀ α, (0 : ℝ) < Q₀ α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₀ α))
  have h_loc_17165 : ∀ α, Real.log (q α) ≤ sc.T := fun α => by
    have h_loc_17997 : (q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (h_mem_1226 α).le (one_le_pow₀ pol_110)) (h_monic_37 α)
    exact le_trans (Real.log_le_log (h_mem_1226 α) h_loc_17997) (le_trans (h_le_32 α) h_loc_22993)
  have h₁ := ModularMeasure_11.coordinate_product_comparison (sc := sc) q' J₀ y h₀ h_le_944 h_le_4732 h_loc_1783 h_loc_17165
  have hn := ModularMeasure_11.invariant_family_modulus_comparison hT hσ hQ h_le_32 J₀ J
  have hMod := ModularMeasure_11.invariant_pair_scale_estimate hT hσ h_le_32 J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl
  have hw := ModularMeasure_11.exists_injective_residue_lift (Q₀ := Q₀) pol_110 hq h_loc_20828
  have h_le_4907 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ pol_110 (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 adj_101.le
        _ = sc.T ^ 4 := by ring
    have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ h_loc_22993
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have h₂ := FiniteIndexData.comparison_of_bijective_action (act' := fun B (V : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => combine_residue_families_1 B V.1)
    (fun d => combine_residue_coordinates_bijective (Q₀ := Q) d.1) (ModularMeasure_11.combine_residues_padic_condition (Q₀ := Q₀) (Q := Q)) 1 hn hMod h_le_4907 hτ1
    (by simpa only using hw) h₁
  have h₃ := le_push_of_le (h_loc_16278 := combine_residue_families_1) (fun _ _ => rfl) h₂
  refine family_le_mono h₃ ?_
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_le_32 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add adj_101 _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
          _ = sc.T := Real.rpow_one _
  have hb := ModularMeasure_11.ultrascale_sqrt_bound hT first_period_eq hσ h_le_4907 (by rw [mul_assoc]) hS0 hS
  nlinarith [hb]

theorem separated_moduli_estimate (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (h_mem_2319 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : Inv_100 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)))
    (h : siegel_scale_bounds sc p y lo U δ) : siegel_scale_bounds sc p (exists_algebraically_closed_lift 1 q' y) lo (U - 10 * Real.log sc.T) (δ + neg_mul_error_bound sc 2) := by
  intro Q _ hQq h_loc_3196 J
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_4601 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_mem_1226 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_lt_421 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  set Q₀ : σ → ℕ := fun α => ⌈max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4)⌉₊ with h_arg_1155
  have h_loc_16925 : ∀ α, max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) ≤ Q₀ α := fun α => Nat.le_ceil _
  have h_lt_460 : ∀ α, (0 : ℝ) < Q₀ α := fun α =>
    lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (h_mem_1226 α) (pow_pos adj_101 10)) (le_max_left _ _)) (h_loc_16925 α)
  have h_loc_19587 : ∀ α, NeZero (Q₀ α) := fun α => ⟨by exact_mod_cast (h_lt_460 α).ne'⟩
  have h_ne_zero_646 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => le_trans (le_max_left _ _) (h_loc_16925 α)
  have h_le_8379 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => le_trans (le_max_right _ _) (h_loc_16925 α)
  have matrix_tuple_value : ∀ k : ℕ, sc.T ^ k = Real.exp (k * Real.log sc.T) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log adj_101]
  have h_le_8665 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have hlq : 0 ≤ Real.log (q α) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α)))
    have e1 : (q α : ℝ) ≤ Real.exp (U - 30 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (h_mem_1226 α)).mp (by linarith [h_mem_2319 α])
    have e2 : (Q α : ℝ) ≤ Real.exp (U - 10 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (h_lt_421 α)).mp (by linarith [(h_loc_3196 α).2])
    have hm1 : (q α : ℝ) * sc.T ^ 10 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [matrix_tuple_value 10]
      calc (q α : ℝ) * Real.exp ((10 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 30 * Real.log sc.T) * Real.exp ((10 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
        _ = Real.exp (U - 20 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (U - 6 * Real.log sc.T) := Real.exp_le_exp.mpr (by linarith)
    have par_101 : (Q α : ℝ) * sc.T ^ 4 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [matrix_tuple_value 4]
      calc (Q α : ℝ) * Real.exp ((4 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 10 * Real.log sc.T) * Real.exp ((4 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
        _ = Real.exp (U - 6 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have number_field_polynomial_4 : 1 ≤ Real.exp (U - 6 * Real.log sc.T) := Real.one_le_exp (by linarith [h_mem_2319 α])
    have polynomial_relation_iff : (2 : ℝ) ≤ sc.T ^ 6 :=
      le_trans (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ pol_110 (by norm_num))
    have h_le_374 : Real.exp U = Real.exp (U - 6 * Real.log sc.T) * sc.T ^ 6 := by
      rw [matrix_tuple_value 6, ← Real.exp_add]; congr 1; push_cast; ring
    have hlt : (Q₀ α : ℝ) < max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) + 1 :=
      Nat.ceil_lt_add_one (le_trans (mul_pos (h_mem_1226 α) (pow_pos adj_101 10)).le (le_max_left _ _))
    have hmax := max_le hm1 par_101
    refine (Real.log_le_iff_le_exp (h_lt_460 α)).mpr ?_
    rw [h_le_374]
    nlinarith
  have h_le_6869 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    refine le_trans (h_loc_3196 α).1 (Real.log_le_log (h_lt_421 α) ?_)
    refine le_trans ?_ (h_le_8379 α)
    exact le_mul_of_one_le_right (h_lt_421 α).le (one_le_pow₀ pol_110)
  have h_loc_15574 := hex Q₀ h_ne_zero_646 (fun α => ⟨h_le_6869 α, by linarith [h_le_8665 α]⟩)
  let J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (p α) := fun α => (h_loc_15574 α).some
  have h₀ := h Q₀ h_ne_zero_646 (fun α => ⟨h_le_6869 α, h_le_8665 α⟩) J₀
  have h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_le_8665 α]
  have h_loc_20828 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α => by
    have h_loc_12463 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
    calc (q' α : ℝ) * sc.T ^ 4 ≤ (q' α : ℝ) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) h_loc_12463
      _ ≤ Q α := hQq α
  have he : neg_mul_error_bound sc 1 ≤ neg_mul_error_bound sc 2 := by
    unfold neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  exact family_le_mono (large_modulus_family_estimate hT hσ hq y h_ne_zero_646 h_le_8379 h_loc_20828 h_le_32 J₀ J h₀)
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
