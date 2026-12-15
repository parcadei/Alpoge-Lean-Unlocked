module
public import P.FiniteUnionLeSum_M19182
public import P.InvariantPairApproximation_M30483
public import P.IntegralCoordinateLiftRelation_M04957
public import P.ConcatenateIntervalsBound_M60849
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.WeightedFiberComparison_M05796
public import P.FiniteWeightedFiberBound_M12591
public import P.ProjectionSumEqZero_M98436
public import P.VanishingOnScaledClosure_M03017
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.AdelicResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125 com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

open Classical in
theorem uniform_of_residue_approximation {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : ν → characteristic_locus → 𝓞 L} (h : w.prime_power_approximation_1 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : siegel_uniformization_1 (E i) :=
  com_125.uniformization_coord h.1 i

theorem equivariant_pair_comparison (sc : RationalUltrascale) (σ : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] {a₁ a₂ : ℕ → ℝ → ℝ≥0}
    (a : Unit × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {G₀ e₀ : ℝ}
    (J₁ : w.EquivariantApproximation sc.ω 1 q sc.n a₁ G₀ G₀ e₀ sc.τ e₀) (J₂ : w.EquivariantApproximation sc.ω σ q sc.n a₂ G₀ G₀ e₀ sc.τ e₀)
    (hcone : ∀ (P : Nat.Primes) (E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)), (∀ i, siegel_uniformization_1 (E i)) →
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i)) =
        w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₁ (E ((), 1)) ⊞₂ w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₂ (E ((), σ)))
    (hω : w.GeneratedFunctionAlgebra sc.ω) (he₀ : 0 < e₀) (he : 60 * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_arg_3695 : Real.log (G₀ / e₀) ≤ sc.T) (hG : 200 * w.extension_set_of_finset * sc.T * G₀ ≤ sc.G)
    (Y : characteristic_locus → mem_of_coordinate_extension w.D q) (hY : siegel_uniformization_1 Y) :
    w.galois_approximation_condition sc a (fun _ => w.conjugate_integer_family 1 Y) (J₁.Y Y ⊞₂ J₂.Y Y) := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hc1 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have h_le_2209 : e₀ ≤ 1 := by linarith
  have h_loc_5520 : (0 : ℝ) < G₀ := by linarith
  have h_loc_6340 : (100 : ℝ) ≤ w.extension_set_of_finset * sc.T := by nlinarith
  obtain ⟨X, h_loc_21112⟩ : ∃ X : ℝ, X = w.extension_set_of_finset * sc.T * G₀ := ⟨_, rfl⟩
  have h_loc_4101 : 100 * G₀ ≤ X := by rw [h_loc_21112]; nlinarith
  have hGX : 200 * X ≤ sc.G := by rw [h_loc_21112]; linarith [hG]
  obtain ⟨S, h_loc_17124⟩ : ∃ S : ℝ, S = ((2 : ℕ) : ℝ) * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_loc_17124]; positivity
  have h_le_1860 : S ≤ 6 * G₀ := by rw [h_loc_17124]; push_cast; linarith
  have hpos : 0 < 2 * S / e₀ := by rw [h_loc_17124]; positivity
  have h_lt_325 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, h_loc_17124]; push_cast; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_le_950 : 2 * S / e₀ ≤ 12 * (G₀ / e₀) := by
      rw [show 12 * (G₀ / e₀) = 12 * G₀ / e₀ by ring]
      exact div_le_div_of_nonneg_right (by linarith) he₀.le
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (12 * (G₀ / e₀)) := Real.log_le_log hpos h_le_950
      _ = Real.log 12 + Real.log (G₀ / e₀) := Real.log_mul (by norm_num) (div_pos h_loc_5520 he₀).ne'
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨RationalMatrixFamilyBounds, h_loc_21268⟩ : ∃ RationalMatrixFamilyBounds : ℝ, RationalMatrixFamilyBounds = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_loc_21268] at h_lt_325 hL
  obtain ⟨HeightAxioms, h_arg_4521⟩ : ∃ HeightAxioms : ℝ, HeightAxioms = ((2 : ℕ) : ℝ) * G₀ + w.extension_set_of_finset * ((2 : ℕ) : ℝ) * S * RationalMatrixFamilyBounds := ⟨_, rfl⟩
  have special_linear : S * RationalMatrixFamilyBounds ≤ (6 * G₀) * (3 * sc.T) := mul_le_mul h_le_1860 hL h_lt_325 (by positivity)
  have h_loc_18206 : w.extension_set_of_finset * (S * RationalMatrixFamilyBounds) ≤ 18 * X := by
    have h := mul_le_mul_of_nonneg_left special_linear (by linarith : (0 : ℝ) ≤ w.extension_set_of_finset)
    have e : w.extension_set_of_finset * ((6 * G₀) * (3 * sc.T)) = 18 * X := by rw [h_loc_21112]; ring
    linarith
  have h_le_6243 : 0 ≤ w.extension_set_of_finset * (S * RationalMatrixFamilyBounds) := mul_nonneg (by linarith) (mul_nonneg hS0 h_lt_325)
  have h_loc_20904 : HeightAxioms = 2 * G₀ + 2 * (w.extension_set_of_finset * (S * RationalMatrixFamilyBounds)) := by rw [h_arg_4521]; push_cast; ring
  have h_le_3381 : 0 ≤ HeightAxioms := by rw [h_loc_20904]; linarith
  have h_loc_19150 : HeightAxioms ≤ sc.G := by rw [h_loc_20904]; linarith
  have h_loc_22808 : 2 * S ≤ sc.G := by linarith
  have h_ne_zero_383 : S ≤ sc.G := by linarith
  have h_le_3399 : (Fintype.card w.D : ℝ) ≤ sc.G := by nlinarith
  have h_le_50 : (100 : ℝ) ≤ sc.G := hT.trans hle_120
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * HeightAxioms) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.bound_trans_eq
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 4 ^ 3) = sc.G ^ 20 / (64 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_le_3279 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have h_loc_19106 : (4096 : ℝ) ≤ sc.G ^ 17 :=
      calc (4096 : ℝ) ≤ 100 ^ 17 := by norm_num
        _ ≤ sc.G ^ 17 := pow_le_pow_left₀ (by norm_num) h_le_50 17
    have h_loc_3168 : S * HeightAxioms ≤ sc.G * sc.G := mul_le_mul h_ne_zero_383 h_loc_19150 h_le_3381 (by linarith)
    have h_loc_20209 : (Fintype.card w.D : ℝ) * (S * HeightAxioms) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul h_le_3399 h_loc_3168 (mul_nonneg hS0 h_le_3381) (by linarith)
    have h_loc_9582 : (Fintype.card w.D : ℝ) * (S * HeightAxioms) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G) * 1 :=
      mul_le_mul h_loc_20209 h_le_3279 (by positivity) (by positivity)
    have h_le_83 := mul_le_mul_of_nonneg_right h_loc_19106 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * HeightAxioms) * (64 * sc.e ^ 17) =
        4096 * ((Fintype.card w.D : ℝ) * (S * HeightAxioms) * sc.e ^ 17) := by push_cast; ring
    have e2 : sc.G * (sc.G * sc.G) * 1 = sc.G ^ 3 := by ring
    have spe_100 : sc.G ^ 17 * sc.G ^ 3 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h_loc_9582
    rw [spe_100] at h_le_83
    linarith
  have h_loc_20888 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * G₀ +
      w.extension_set_of_finset * ((2 : ℕ) : ℝ) * S * Real.log (2 * S / e₀))) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_loc_21268, ← h_arg_4521]; exact hΛ
  set u : Fin 2 → w.W.M.F := ![J₁.Y Y, J₂.Y Y] with hu
  have hu0 : ∀ i, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ w.WeightedFiberEstimate (u i) G₀ G₀ e₀ := by
    intro i
    fin_cases i
    exacts [⟨FlatUltrafilterModel.EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average w J₁ hY, J₁.approx Y hY⟩, ⟨FlatUltrafilterModel.EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average w J₂ hY, J₂.approx Y hY⟩]
  obtain ⟨h_loc_15843, h_loc_189⟩ := w.finite_weighted_fiber_bound (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num) u
    (fun _ => 1) sc.ω hω (fun i _ => (hu0 i).1) (fun i _ => (hu0 i).2) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_le_2209 (by positivity) h_loc_17124 h_loc_20888
  simp only [one_smul] at h_loc_15843 h_loc_189
  rw [← h_loc_21268, ← h_arg_4521] at h_loc_15843
  have hx : (prime_power_fiber_scaling_finset_sum Finset.univ u) = J₁.Y Y ⊞₂ J₂.Y Y := PrimeIndexedMeasures.sum_eq_pair_add_sum_erase u
  rw [hx] at h_loc_15843 h_loc_189
  refine ⟨hx ▸ w.projection_sum_eq_zero_1 Finset.univ u (fun i _ => (hu0 i).1),
    FlatUltrafilterModel.WeightedFiberEstimate.mono w h_loc_15843 h_loc_22808 h_loc_19150 (by push_cast; linarith), ?_⟩
  have hn₁ := J₁.names Y hY
  have hn₂ := J₂.names Y hY
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) hn₁ hn₂) h_loc_189)
    (by linarith) ?_
  rintro P _ ⟨⟨h₁, h₂⟩, hm⟩ E hE
  have h_loc_10509 : ∀ i, siegel_uniformization_1 (E i) := uniform_of_residue_approximation w hE
  convert_to dist (w.dist_le_of_rare_residue_error P (J₁.Y Y ⊞₂ J₂.Y Y))
      (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₁ (E ((), 1)) ⊞₂ w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₂ (E ((), σ))) ≤ sc.e using 2
  · exact hcone P E h_loc_10509
  have hh₁ : w.prime_power_lift_condition_1 P sc.n sc.τ (E ((), 1)) (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (Y o)) :=
    ⟨h_loc_10509 _, by simpa only [one_smul] using hE.2 () 1⟩
  have hh₂ : w.prime_power_lift_condition_1 P sc.n sc.τ (E ((), σ)) (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim σ) (Y o)) := by
    refine ⟨h_loc_10509 _, ?_⟩
    have h := hE.2 () σ
    convert h using 4 with o
    exact congrArg (w.pow_100 P sc.n) (w.conjugate_integer_family_eq_smul σ Y o)
  have wed_100 : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.dist_le_of_rare_residue_error P (u i)) = w.dist_le_of_rare_residue_error P (J₁.Y Y) ⊞₂ w.dist_le_of_rare_residue_error P (J₂.Y Y) :=
    PrimeIndexedMeasures.sum_eq_pair_add_sum_erase _
  have hlip := dist_finset_sum_le_sum_dist_1 (Finset.univ : Finset (Fin 2)) (fun i => w.dist_le_of_rare_residue_error P (u i))
    ![w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₁ (E ((), 1)), w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₂ (E ((), σ))]
  rw [wed_100, PrimeIndexedMeasures.sum_eq_pair_add_sum_erase, Fin.sum_univ_two] at hlip
  have hd₁ : dist (w.dist_le_of_rare_residue_error P (J₁.Y Y)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₁ (E ((), 1))) ≤ e₀ := h₁ _ hh₁
  have hd₂ : dist (w.dist_le_of_rare_residue_error P (J₂.Y Y)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₂ (E ((), σ))) ≤ e₀ := h₂ _ hh₂
  rw [wed_100] at hm
  calc dist (w.dist_le_of_rare_residue_error P (J₁.Y Y ⊞₂ J₂.Y Y))
        (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₁ (E ((), 1)) ⊞₂ w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₂ (E ((), σ)))
      ≤ dist (w.dist_le_of_rare_residue_error P (J₁.Y Y ⊞₂ J₂.Y Y)) (w.dist_le_of_rare_residue_error P (J₁.Y Y) ⊞₂ w.dist_le_of_rare_residue_error P (J₂.Y Y)) +
          dist (w.dist_le_of_rare_residue_error P (J₁.Y Y) ⊞₂ w.dist_le_of_rare_residue_error P (J₂.Y Y))
            (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₁ (E ((), 1)) ⊞₂ w.exists_derivation_over_algebraic_extension.con_100 P sc.n a₂ (E ((), σ))) := dist_triangle _ _ _
    _ ≤ (20 * ((2 : ℕ) : ℝ) * e₀ + sc.e / 4) + (e₀ + e₀) := by
        refine add_le_add hm (hlip.trans ?_)
        exact add_le_add (by simpa [hu] using hd₁) (by simpa [hu] using hd₂)
    _ ≤ sc.e := by push_cast; linarith

theorem transfer_ultrascale_bounds (sc sc₁ sc' : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.extension_set_of_finset ≤ sc.T) (h_loc_10516 : sc.T ≤ sc'.T) (h_loc_10146 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (h_loc_22453 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (lie_bracket_eq_zero_of_ne : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_le_734 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (exh_100 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (exists_common_period_mod_ideal : Tow_100 g Lp) (iA is_term_binary_apply : ℕ) (h_loc_1265 : iA ≤ is_term_binary_apply) (htA : is_term_binary_apply ≤ g.K) {add_le_pow_add_succ : ℕ} [NeZero add_le_pow_add_succ]
    (height_bound_scaled_monomial : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * add_le_pow_add_succ)
    (unit_scale_pair_approx : w.InvariantPairApproximation sc₁ 1 add_le_pow_add_succ (g.ball_pair_weight iA is_term_binary_apply)) (h_arg_2516 : w.InvariantPairApproximation sc σ add_le_pow_add_succ (exists_common_period_mod_ideal.measure_profile iA))
    (Y : characteristic_locus → mem_of_coordinate_extension w.D add_le_pow_add_succ) (h_mem_1021 : siegel_uniformization_1 Y) :
    w.galois_approximation_condition sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) i.2).concatenate_intervals)
      (fun _ => w.conjugate_integer_family 1 Y) (unit_scale_pair_approx.Y Y ⊞₂ h_arg_2516.Y Y) := by
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hc1 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans w.card_domain_le_bound
  have h_lt_1250 : (0 : ℝ) < sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have hA1 : nonnegative_function_family_bound 1 (g.ball_pair_weight iA is_term_binary_apply) := h1 ▸ unit_scale_pair_approx.concatenate_intervals
  have hAn : nonnegative_function_family_bound sc'.n (g.ball_pair_weight iA is_term_binary_apply) :=
    ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm => hA1.2.2.2 m (le_trans sc'.one_le_parameter hm)⟩
  have h_le_952 : nonnegative_function_family_bound sc'.n (exists_common_period_mod_ideal.measure_profile iA) := hn' ▸ h_arg_2516.concatenate_intervals
  have key : ∀ {ω₁ : indexed_polynomial_family_parameter_condition} {n₁ : ℕ} {G₁ e₁ τ₁ : ℝ}
      (J : w.EquivariantApproximation ω₁ 1 add_le_pow_add_succ n₁ (g.ball_pair_weight iA is_term_binary_apply) G₁ G₁ e₁ τ₁ e₁), ω₁ = sc.ω → n₁ = 1 → G₁ = sc.G →
      e₁ = sc.e → τ₁ = sc.τ →
      ∃ J' : w.EquivariantApproximation sc.ω 1 add_le_pow_add_succ 1 (g.ball_pair_weight iA is_term_binary_apply) sc.G sc.G sc.e sc.τ sc.e, J'.Y = J.Y := by
    intro ω₁ n₁ G₁ e₁ τ₁ J h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄ h₅
    exact ⟨J, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := key unit_scale_pair_approx.toEquivariantApproximation hω h1 hG he hτ
  obtain ⟨J₁', h_ne_zero_1108⟩ := FlatUltrafilterModel.EquivariantApproximation.scale_data_of_finite_set w hA1 J₀ sc.one_le_parameter
  obtain ⟨h_arg_2529, h_arg_2853⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w J₁' le_rfl le_rfl le_rfl hτ' le_rfl
  obtain ⟨h_arg_3655, h_arg_9630⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w h_arg_2516.toEquivariantApproximation le_rfl le_rfl le_rfl hτ' le_rfl
  have hJ₁ : ∃ J : w.EquivariantApproximation sc'.ω 1 add_le_pow_add_succ sc'.n (g.ball_pair_weight iA is_term_binary_apply) sc.G sc.G sc.e sc'.τ sc.e, J.Y = unit_scale_pair_approx.Y := by
    rw [h_loc_10146, hn']
    exact ⟨h_arg_2529, by rw [h_arg_2853, h_ne_zero_1108, hJ₀]⟩
  have h_le_2898 : ∃ J : w.EquivariantApproximation sc'.ω σ add_le_pow_add_succ sc'.n (exists_common_period_mod_ideal.measure_profile iA) sc.G sc.G sc.e sc'.τ sc.e, J.Y = h_arg_2516.Y := by
    rw [h_loc_10146, hn']
    exact ⟨h_arg_3655, h_arg_9630⟩
  obtain ⟨K₁, hK₁⟩ := hJ₁
  obtain ⟨K₂, hK₂⟩ := h_le_2898
  have h_ne_zero_1075 : w.GeneratedFunctionAlgebra sc'.ω := h_loc_10146 ▸ hω ▸ unit_scale_pair_approx.generated_algebra_of_ideal_bounds
  have h_le_1898 : 60 * sc.e ≤ sc'.e := by nlinarith [sc.ramification_index_pos]
  have has_deriv_at_linear_mul_difference : (4 : ℝ) ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have h_le_3499 : 200 * w.extension_set_of_finset * sc'.T * sc.G ≤ sc'.G := by
    have h0 : 0 ≤ 50 * w.extension_set_of_finset * sc'.T * sc.G := by
      have := sc'.hundred_le_thirtieth_power
      positivity
    nlinarith
  have hres := equivariant_pair_comparison w sc' σ
    (fun i : Unit × (L ≃ₐ[ℚ] L) => (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) i.2).concatenate_intervals) K₁ K₂
    (fun P E hE => NumberFieldMeasure_22.period_family_comparison w P sc'.n g σ exists_common_period_mod_ideal iA is_term_binary_apply h_loc_1265 htA hAn h_le_952 E hE) h_ne_zero_1075 sc.ramification_index_pos h_le_1898
    (by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]) exh_100 h_le_3499 Y h_mem_1021
  rw [hK₁, hK₂] at hres
  exact hres

end com_125.Field.Quantitative_1.AdelicResidues
