module
public import P.GaloisApproximationFamily_M32276
public import P.FiltrationEstimateOfIndep_M42752
public import P.CardCoordinateExtension_M32419
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PolarConeSmulAdd_M19620
public import P.ProfileComparisonSelfLe_M45505
public import P.EntropyLeLogCardOfLoc_M03106
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators


@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.GaloisGroupOrder
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals}
  {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}

theorem cone_sum_le_add {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := dist_translate_scaled_sum x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem le_of_card_mul_le (w : FlatUltrafilterModel L) {x z : ℝ} (hx : 0 ≤ x) (h : (Fintype.card w.D : ℝ) * x ≤ z) :
    x ≤ z := by
  have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  nlinarith


theorem one_le_log_modulus (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_3732 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ (by linarith)).trans ST.scale_pow_le_2
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have combined_bound_eq : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
  have h_loc_6554 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (100 : ℝ) ≤ q α := by
    have := ST.scale_mul_degree_le α
    have height_bound_prod : (1 : ℝ) * 1 * 1 * 100 ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem rank_one_scale_comparison (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    profile_comparison ST.ultrascale.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
        (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.ultrascale.e * ST.ultrascale.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hspec := exists_compatible_ball_bound sc.n g p.1.P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.ultrascale.n = sc.n := ST.doubled_scale_spec.2.1
  have hg : profile_comparison ST.ultrascale.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.ultrascale.n * (g.K * g.η) := profile_comparison_self_le_2 hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.scale_mul_eta_le_log_q α
  have he : 100 * ST.ultrascale.e * ST.ultrascale.T ≤ 1 := by
    rw [ST.e'', ST.doubled_scale_spec.2.2.2.2]
    have combined_bound_eq : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact combined_bound_eq
  have := one_le_log_modulus ST α
  linarith

theorem profile_comparison_transfer (w : FlatUltrafilterModel L) {sc₁ : RationalUltrascale} {qq : σ → ℕ} [∀ α, NeZero (qq α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (theta_pair_condition : ∀ α, w.InvariantPairApproximation sc₁ scaled_pair_sum (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s' α ≤ s₀) {z : ℝ} (hg : ∀ α, profile_comparison sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z)
    (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (qq α)) (hY : siegel_uniformization_1 fun ω α => Y α ω) :
    isi_100 (w.weighted_approximation_family theta_pair_condition s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := FlatUltrafilterModel.weighted_approximation_norm_sq_le w theta_pair_condition hs hY
  have hsum : ∑ α, (profile_comparison sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (profile_comparison sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : isi_100 (w.weighted_approximation_family theta_pair_condition s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc isi_100 (w.weighted_approximation_family theta_pair_condition s' Y) = √(isi_100 (w.weighted_approximation_family theta_pair_condition s' Y) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem valuation_norm_le_sqrt (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) {G : characteristic_locus → ST.invariant_pair_family} (hG : Loc G) :
    isi_100 (witt_lift_matrix_condition w.W G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hpos : ∀ α, (0 : ℝ) < (ST.exponents α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) := fun α => by
    have h_loc_10578 : (0 : ℝ) < ST.exponents α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have log_height_linear_family : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hD0 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hloc : ∀ α, Real.log ((ST.exponents α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ≤
      4 * Real.log (q α) := by
    intro α
    have h_loc_11711 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have h_loc_6554 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have combined_bound_eq : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have log_height_linear_family : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have h_loc_10578 : (0 : ℝ) ≤ ST.exponents α := Nat.cast_nonneg _
    have h_mem_2319 : (ST.exponents α : ℝ) ≤ q α := by nlinarith [ST.mul_scale_pow_le α]
    have h_diff_29 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.scale_mul_degree_le α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    have hle : (ST.exponents α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ (q α : ℝ) ^ 4 := by
      calc (ST.exponents α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
            gcongr
        _ = (q α : ℝ) ^ 4 := by ring
    calc _ ≤ Real.log ((q α : ℝ) ^ 4) := Real.log_le_log (hpos α) hle
      _ = 4 * Real.log (q α) := by rw [Real.log_pow]; norm_num
  have hcard : (Fintype.card ST.invariant_pair_family : ℝ) =
      ∏ α, ((ST.exponents α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ^ Fintype.card w.D := by
    simp only [GaloisApproximationFamily.invariant_pair_family, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
    push_cast
    ring
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.invariant_pair_family) := entropy_le_log_card_of_loc hG
      _ = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.exponents α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) := by
          rw [hcard, Real.log_prod fun α _ => (pow_pos (hpos α) _).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by nlinarith [hq α, hloc α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : isi_100 (witt_lift_matrix_condition w.W G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [local_value_sq_eq hG]; exact hH
  calc isi_100 (witt_lift_matrix_condition w.W G) = √(isi_100 (witt_lift_matrix_condition w.W G) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem galois_encoding_card_bound (w : FlatUltrafilterModel L) {z : ℝ} {h_loc_1304 : σ → Type} [∀ α, Fintype (h_loc_1304 α)]
    [∀ α, Nonempty (h_loc_1304 α)] [∀ α, DecidableEq (h_loc_1304 α)] (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (wed_100 : ∀ α, Real.log (Fintype.card (h_loc_1304 α)) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀)
    {Γ : σ → Type} (F : ∀ α, mem_of_coordinate_extension w.D (q α) × h_loc_1304 α → Γ α) (X : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α))
    (Rx : characteristic_locus → ∀ α, h_loc_1304 α) (hU : siegel_uniformization_1 (exi_114 X Rx)) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => s' α • witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α) × h_loc_1304 α := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, mem_of_coordinate_extension w.D (q α)) × (∀ α, h_loc_1304 α)) ≃ (∀ α, mem_of_coordinate_extension w.D (q α) × h_loc_1304 α) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_loc_8499 : siegel_uniformization_1 fun ω α => Z α ω := FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
  have hI : joint_observable_condition Z := (joint_iff_marginals_and_independence.mp h_loc_8499).2
  have hL : ∀ α, Loc (Z α) := fun α => ((joint_iff_marginals_and_independence.mp h_loc_8499).1 α).1
  have h_loc_24996 : ∀ α, observable_relation (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have h_le_8086 : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.smooth_curve_pair_function (hL α) (h_loc_24996 α)
  have hC := w.toMaskedCoefficientBounds.toExt.polar_cone_smul_add
  have hc : ∀ α, mem_polar_cone_1 (s' α • witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) ∧
      bou_100 (Z α) (s' α • witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) := fun α =>
    ⟨hC.2.2 _ _ (mem_polar_cone_of_local (h_le_8086 α)), (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc (h_le_8086 α)).mono (h_loc_24996 α))⟩
  obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) hI hc hc
  have hper : ∀ α, isi_100 (s' α • witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have hle_101 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := entropy_le_of_observable (hL α) (h_loc_24996 α)
    have hle_122 : H (Z α) ≤ Real.log (Fintype.card (mem_of_coordinate_extension w.D (q α) × h_loc_1304 α)) := entropy_le_log_card_of_loc (hL α)
    have tan_101 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have height_cons_one_le_sum : (0 : ℝ) < Fintype.card (h_loc_1304 α) := by exact_mod_cast Fintype.card_pos
    have nor_101 : Real.log (Fintype.card (mem_of_coordinate_extension w.D (q α) × h_loc_1304 α)) =
        (Fintype.card w.D : ℝ) * Real.log (q α) + Real.log (Fintype.card (h_loc_1304 α)) := by
      rw [Fintype.card_prod, w.card_coordinate_extension_1, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (pow_pos tan_101 _).ne' height_cons_one_le_sum.ne', Real.log_pow]
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have det_eq_weight_two_minor : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have h_loc_9833 : isi_100 (witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [local_value_sq_eq (h_le_8086 α)]; linarith [hq α, wed_100 α]
    rw [gauss_valuation_smul, mul_pow]
    have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right det_eq_weight_two_minor h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left h_loc_9833 (sq_nonneg _)
  have h2 : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => s' α • witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => s' α • witt_lift_matrix_condition w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (matrix_norm_nonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

end com_125.Field.Quantitative_1.GaloisGroupOrder
