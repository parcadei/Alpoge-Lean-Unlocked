module
public import P.RankOneModulusNeZero_M25680
public import P.WeightedFiberComparison_M05796
public import P.PrimePowerLiftConditionReindex_M74183
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace FieldMeasureEstimates

theorem sum_coordinate_modulus_change (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0]
    [NeZero M] [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : mem_of_coordinate_extension D q => (change_coordinate_modulus m0 M x, split_witt_coordinates m0 M v x)) := by
  subst hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_mem_2487 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => Nat.div_lt_of_lt_mul (Nat.mod_lt a h_mem_2487)
  have hc : ∀ z : ZMod (m0 * M * v), z.val / (m0 * M) < v := fun z => Nat.div_lt_of_lt_mul (ZMod.val_lt z)
  have key : ∀ a : ℕ, a = m0 * M * (a / (m0 * M)) + (m0 * (a % (m0 * M) / m0) + a % m0) := by
    intro a
    have h1 := Nat.div_add_mod a (m0 * M)
    have h2 := Nat.div_add_mod (a % (m0 * M)) m0
    rw [Nat.mod_mul_right_mod] at h2
    linarith
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    have e1 := congrFun (congrArg Prod.fst h) j
    have e2 := congrFun (congrArg (fun r => r.2.1) h) j
    have spe_100 := congrFun (congrArg (fun r => r.2.2) h) j
    simp only [change_coordinate_modulus, split_witt_coordinates] at e1 e2 spe_100
    rw [ZMod.natCast_eq_natCast_iff'] at e1 e2 spe_100
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    apply ZMod.val_injective
    rw [key (x j).val, key (y j).val, e1, e2, spe_100]
  · simp only [mem_of_coordinate_extension, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    ring

end FieldMeasureEstimates

namespace PlaceIntegration_2

open Classical in
theorem rank_one_comparison_bound_1 (h_arg_4541 : galois_number_field_condition_6 L) :
    ∃ tot_100 : ℕ, ∀ {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ}
      [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] [NeZero w.m0] (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair), tot_100 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : RationalUltrascale, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.ultrascale.T → w.ball_scale_condition tot_100 s D.g →
    ∀ (J : ∀ α, w.scaled_measure_family s (D.M α) (fun τ' => (conjugate_bound_family D.σ (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) τ').concatenate_intervals)) (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair), siegel_uniformization_1 (fun o i => X i o) →
    ∃ (scale_eq_1 : Type) (_ : Fintype scale_eq_1) (Z : characteristic_locus → scale_eq_1) (Adj_101 : w.W.M.F),
      siegel_uniformization_1 (fun o => ((fun i => X i o), Z o)) ∧ siegel_uniformization_1 (fun o i => (coordinate_restriction D X i o, D.coordinate_system_data X i o)) ∧
      Indep (fun o i => (coordinate_restriction D X i o, D.coordinate_system_data X i o)) Z ∧
      mem_polar_cone_1 Adj_101 ∧ Adj_101.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 Z Adj_101 ∧ isi_100 Adj_101 ≤ D.ultrascale.T ^ 4 ∧
      (∀ c', tot_100 ≤ c' → w.WeightedFiberEstimate Adj_101 (D.ultrascale.T ^ c') (D.g.β * D.ultrascale.T ^ c') (D.ultrascale.T ^ 20)⁻¹) ∧
      ∀ p ∈ D.Ps, (w.exists_alg_closed_valuation_extension p).b ((w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X) ⊞₂ Adj_101) ⊞₂ witt_lift_matrix_condition w.W (fun o i => D.coordinate_system_data X i o)) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.ultrascale.T := by
  obtain ⟨cc, hcap⟩ := h_arg_4541
  refine ⟨cc, ?_⟩
  intro w c c₁ k κ _ _ add_le_pow_add_succ _ representation_mem_of_pair _ _ D h_loc_19548 hk hc s hsn hsY h_loc_23778 h_loc_2028 J X hX
  have h_loc_22210 : 100 ≤ D.sc.T := D.sc.hundred_le_thirtieth_power
  have adj_101 : 0 ≤ D.sc.T := by linarith
  have pol_110 : 1 ≤ D.sc.T := by linarith
  have matrix_comparison_of_local_data : k ≠ 0 := by omega
  have h_loc_7426 : s.T = D.sc.T ^ k := h_loc_23778.trans D.local_valuation_condition_30.2.2.2.2.1
  have hTs : D.sc.T ≤ s.T := by rw [h_loc_7426]; exact le_self_pow₀ pol_110 matrix_comparison_of_local_data
  have h_le_7105 : 1 ≤ s.T := pol_110.trans hTs
  have h_ne_zero_1056 : 0 < D.g.β := D.g.beta_condition
  have h_le_1699 : 1 ≤ D.g.β := (one_le_pow₀ pol_110).trans D.log_terms_le_fractional_powers.1.2.2.2.1
  have hη : s.T⁻¹ ≤ D.g.η := (inv_anti₀ (by linarith) hTs).trans D.log_bound_6
  have h_mem_1528 : 0 ≤ D.sc.Y := by
    obtain ⟨P, hP⟩ : D.sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [D.sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    exact (by positivity : (0 : ℝ) ≤ (P : ℝ)).trans (D.sc.exists_computable_growth_exponent P hP).2
  have hcard : ((Fintype.card (κ × Fin D.N) : ℕ) : ℝ) ≤ s.T := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, h_loc_7426]
    have h1 := D.card_le
    have h2 := D.period_index_le_exp
    rw [D.inner'.2.2.2.2.1, ← pow_mul] at h2
    have h3 : D.sc.T ^ (20 * c₁) + 1 ≤ D.sc.T * D.sc.T ^ (20 * c₁) := by
      have := one_le_pow₀ pol_110 (n := 20 * c₁)
      nlinarith
    calc (Fintype.card κ : ℝ) * D.N ≤ D.sc.T * (D.sc.T * D.sc.T ^ (20 * c₁)) :=
          mul_le_mul h1 (h2.trans h3) (Nat.cast_nonneg _) adj_101
      _ = D.sc.T ^ (20 * c₁ + 2) := by ring
      _ ≤ D.sc.T ^ k := pow_le_pow_right₀ pol_110 hk
  have h_loc_23393 : ∀ a : κ × Fin D.N, D.iA a.1 ≤ D.is_term_binary_apply a.1 ∧ D.is_term_binary_apply a.1 ≤ D.g.K :=
    fun a => ⟨(D.tiles a.1).2.1, (D.tiles a.1).2.2⟩
  have hf : ∀ (a : κ × Fin D.N) i, ((D.exists_common_period_mod_ideal a.1).rank_one_bounds_1 (D.iA a.1)).f i ≤ s.n := by
    intro a i
    show (if i < D.iA a.1 then (D.exists_common_period_mod_ideal a.1).linear_functional_bound_of_thresholds i else 0) ≤ s.n
    split_ifs
    · rw [hsn]
      unfold Tow_100.linear_functional_bound_of_thresholds
      exact (Nat.sub_le _ _).trans (((D.exists_common_period_mod_ideal a.1).anti (Nat.zero_le i)).trans (D.period_index_le a.1))
    · exact Nat.zero_le _
  have eq_zero_of_rat_mul_integral : ∀ (a : κ × Fin D.N) i, D.iA a.1 ≤ i → ((D.exists_common_period_mod_ideal a.1).rank_one_bounds_1 (D.iA a.1)).f i = 0 := by
    intro a i h
    show (if i < D.iA a.1 then (D.exists_common_period_mod_ideal a.1).linear_functional_bound_of_thresholds i else 0) = 0
    rw [if_neg (not_lt.mpr h)]
  have hM1 : ∀ α : κ, 1 ≤ (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α := fun α =>
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne (D.M α))
  have hq : ∀ a : κ × Fin D.N, s.Y ^ s.n * (D.g.β * s.T) ^ (cc * (s.n + 1)) ≤ (D.M a.1 : ℝ) := by
    intro a
    rw [hsY, hsn, h_loc_7426]
    have h_mem_2083 : 1 ≤ D.g.β * D.sc.T := by nlinarith
    have h1 : D.g.β * D.sc.T ^ k ≤ (D.g.β * D.sc.T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 matrix_comparison_of_local_data) (pow_nonneg adj_101 _)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : k * (cc * (D.sc.n + 1)) ≤ c * (D.sc.n + 2) := by
      have h : k * cc ≤ k * c₁ := Nat.mul_le_mul_left _ h_loc_19548
      calc k * (cc * (D.sc.n + 1)) = (k * cc) * (D.sc.n + 1) := by ring
        _ ≤ (k * c₁ + 1) * (D.sc.n + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ c * (D.sc.n + 2) := Nat.mul_le_mul hc (by omega)
    have h2 : (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      calc (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ ((D.g.β * D.sc.T) ^ k) ^ (cc * (D.sc.n + 1)) :=
            pow_le_pow_left₀ (mul_nonneg h_ne_zero_1056.le (pow_nonneg adj_101 _)) h1 _
        _ = (D.g.β * D.sc.T) ^ (k * (cc * (D.sc.n + 1))) := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_right₀ h_mem_2083 parabolic_lie_automorphism_exp_of_nilpotent_ad
    calc D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1))
        ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg h_mem_1528 _)
      _ ≤ ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := D.scale_le_prod
      _ ≤ (((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => by
            have := hM1 a.1; rw [h0, mul_zero] at this; omega))
  have hΘ : ∀ a : κ × Fin D.N, Real.log (Fintype.card (D.FiniteSystemHypotheses a.1)) ≤ s.T := by
    intro a
    have h_loc_14222 : Fintype.card (D.FiniteSystemHypotheses a.1) = (D.v₁ * D.v' a.1 * w.m0) ^ Fintype.card w.D := by
      simp only [RankOneComparisonData.FiniteSystemHypotheses, mem_of_coordinate_extension, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    have hle : D.v₁ * D.v' a.1 * w.m0 ≤ representation_mem_of_pair := by
      calc D.v₁ * D.v' a.1 * w.m0 = D.v₁ * D.v' a.1 * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' a.1 * w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1) := Nat.mul_le_mul_left _ (hM1 a.1)
        _ = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 * D.v₁ * D.v' a.1 := by ring
        _ = add_le_pow_add_succ a.1 * D.v' a.1 := congrArg (· * D.v' a.1) (D.factor_eq_prime_prod a.1).symm
        _ = representation_mem_of_pair := (D.eq_mul_factor a.1).symm
    have hpos : (0 : ℝ) < ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero
        (mul_ne_zero (mul_ne_zero (NeZero.ne D.v₁) (NeZero.ne (D.v' a.1))) (NeZero.ne w.m0))
    rw [h_loc_14222, Nat.cast_pow, Real.log_pow]
    calc (Fintype.card w.D : ℝ) * Real.log ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log representation_mem_of_pair :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (Nat.cast_nonneg _)
      _ ≤ D.z := D.card_mul_log_le
      _ ≤ D.sc.T := D.valuation_bound_of_transcendental_ratio
      _ ≤ s.T := hTs
  have hPs : ∀ p ∈ D.Ps, (∀ a : 𝓞 L, p.1.ι (D.σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧ w.extension_set_of_finset < ((p.1.P : ℕ) : ℝ) ∧
      (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ s.T ∧
      ∀ a : κ × Fin D.N, 16 * Real.exp (((D.is_term_binary_apply a.1 : ℝ) - D.iA a.1) * D.g.η) ≤ (p.1.P : ℕ) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, -⟩ := D.frobenius_at_places p hp
    refine ⟨h1, h2, h3.trans hTs, fun a => ?_⟩
    have hpos : 0 < D.g.β * Real.exp (D.iA a.1 * D.g.η) := mul_pos h_ne_zero_1056 (Real.exp_pos _)
    have he : Real.exp (D.is_term_binary_apply a.1 * D.g.η) = Real.exp (((D.is_term_binary_apply a.1 : ℝ) - D.iA a.1) * D.g.η) *
        Real.exp (D.iA a.1 * D.g.η) := by
      rw [← Real.exp_add]; ring_nf
    have key : 16 * Real.exp (((D.is_term_binary_apply a.1 : ℝ) - D.iA a.1) * D.g.η) * (D.g.β * Real.exp (D.iA a.1 * D.g.η)) =
        16 * (D.g.β * Real.exp (D.is_term_binary_apply a.1 * D.g.η)) := by
      rw [he]; ring
    exact le_of_mul_le_mul_right (by rw [key]; exact h4 a.1) hpos
  have hs : ∀ (a : κ × Fin D.N) (p : PadicComplexValuation L), 0 ≤ D.s a.1 p ∧ D.s a.1 p ≤ D.g.β * s.T := by
    intro a p
    rcases D.scale_eq_zero_or_bounded a.1 p with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨le_rfl, mul_nonneg h_ne_zero_1056.le (by linarith)⟩
    · exact ⟨(div_nonneg h_ne_zero_1056.le adj_101).trans h1, h2.trans (mul_le_mul_of_nonneg_left hTs h_ne_zero_1056.le)⟩
  let e : (κ × Fin D.N → mem_of_coordinate_extension w.D representation_mem_of_pair) ≃ (∀ i : κ × Fin D.N, mem_of_coordinate_extension w.D (D.M i.1) × D.FiniteSystemHypotheses i.1) :=
    Equiv.piCongrRight fun i => Equiv.ofBijective _
      (FieldMeasureEstimates.sum_coordinate_modulus_change w.D w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (q := representation_mem_of_pair)
        ((D.eq_mul_factor i.1).trans ((congrArg (· * D.v' i.1) (D.factor_eq_prime_prod i.1)).trans
          (by simp only [RankOneComparisonData.M, RankOneComparisonData.N₀]; ring))))
  have h_loc_8230 : siegel_uniformization_1 (fun o (i : κ × Fin D.N) => (coordinate_restriction D X i o, D.coordinate_system_data X i o)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hX e
  obtain ⟨scale_eq_1, h_ne_zero_973, h_loc_4668, Z, Adj_101, hU, h_arg_6778, h_loc_17295, h_loc_6445, h_arg_9487, hb⟩ :=
    hcap w s D.g h_loc_2028 hη D.σ (κ × Fin D.N) hcard (fun i => D.iA i.1) (fun i => D.is_term_binary_apply i.1) h_loc_23393
      (fun i => (D.exists_common_period_mod_ideal i.1).rank_one_bounds_1 (D.iA i.1)) (fun _ _ => rfl) hf eq_zero_of_rat_mul_integral (fun i => D.M i.1) hq
      (fun i => J i.1) (fun i => D.FiniteSystemHypotheses i.1) hΘ (coordinate_restriction D X) (D.coordinate_system_data X) h_loc_8230 D.Ps hPs
      (fun i p => D.s i.1 p) hs
  have hUX : siegel_uniformization_1 (fun o => ((fun i => X i o), Z o)) := by
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hU ((e.symm).prodCongr (Equiv.refl scale_eq_1))
    have hE : ∀ o, e.symm (fun i => (coordinate_restriction D X i o, D.coordinate_system_data X i o)) = fun i => X i o :=
      fun o => e.symm_apply_eq.mpr rfl
    simpa only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hE] using h
  refine ⟨scale_eq_1, h_ne_zero_973, Z, Adj_101, hUX, h_loc_8230, (uniform_pair_iff.mp hU).2.2, h_arg_6778, mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average h_arg_6778, h_loc_17295,
    by rw [← h_loc_23778]; exact h_loc_6445, ?_, ?_⟩
  · intro c' hc'
    rw [← h_loc_23778]
    exact FlatUltrafilterModel.WeightedFiberEstimate.mono w h_arg_9487 (pow_le_pow_right₀ h_le_7105 hc')
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_7105 hc') h_ne_zero_1056.le) le_rfl
  · intro p hp
    have hn : (D.ν X).n p = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W
        (fun (i : κ × Fin D.N) o => (p.1.ι (w.conjugate_integer_family 1 (coordinate_restriction D X i) o), D.coordinate_system_data X i o))
        (fun i => (D.s i.1 p).toNNReal)) := by
      rw [RankOneComparisonData.ν, local_component_eq _ (Finset.mem_union_left _ hp), RankOneComparisonData.padic_coordinate_value, if_pos hp]
      rfl
    rw [hn]
    refine (hb p hp).trans (le_of_eq ?_)
    rw [hsn, h_loc_23778]
    simp only [Nat.card_eq_fintype_card, mul_assoc]

end PlaceIntegration_2
end com_125.Field.Quantitative_1
