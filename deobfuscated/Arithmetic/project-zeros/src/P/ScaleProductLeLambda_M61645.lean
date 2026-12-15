module
public import P.SiegelScaleEstimate_M48164
public import P.CardCarryPairsLe_M93660
public import P.WeightedFiberEstimateAdd_M61051
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.FinsetSumMemCone_M52545
public import P.FrameMatrixMulApplyMono_M48652
public import P.FiltrationEstimateOfIndep_M23301
public import P.FinitePolynomialSystemEstimate_M26091
public import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.configuration_space
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

private theorem scale_product_le_lambda (sc : RationalUltrascale) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : sc.G ^ 20 * sc.T ^ 400 ≤ sc.ω.Λ := by
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hne_106 : 0 < sc.G := lt_of_lt_of_le adj_101 sc.cubic_splitting_bound
  have he : sc.e ≤ (sc.T ^ 20)⁻¹ := by
    have := hT.2.2
    rwa [Real.rpow_neg adj_101.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h1 : sc.G * sc.T ^ 20 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ sc.ramification_index_pos]
    have : sc.e * sc.T ^ 20 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 20
  calc sc.G ^ 20 * sc.T ^ 400 = (sc.G * sc.T ^ 20) ^ 20 := by ring
    _ ≤ (sc.G / sc.e) ^ 20 := h2
    _ ≤ sc.ω.Λ := sc.bound_trans_eq


private theorem subgradient_estimate_of_antitone {S B B' T Λ : ℝ} (hS : 1 ≤ S) (hT : 100 ≤ T) (h_loc_20404 : B + B' ≤ 10 ^ 6 * S ^ 2) (hΛ : 10 ^ 8 * S ^ 3 * T ^ 8 ≤ Λ) :
    (B + B' + 2000 * S * (2 * S / (1 / T ^ 2))) / (1 / (8 * S * T ^ 4) * Λ) ≤ 1 / T ^ 2 := by
  have adj_101 : 0 < T := by linarith
  have hS0 : 0 < S := by linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2000 * S * (2 * S / (1 / T ^ 2)) = 4000 * S ^ 2 * T ^ 2 := by field_simp; ring
  have e2 : 1 / (8 * S * T ^ 4) * Λ = Λ / (8 * S * T ^ 4) := by ring
  rw [e1, e2, div_div_eq_mul_div, div_le_div_iff₀ h_le_3902 (by positivity)]
  have polynomial_relation_iff : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have matrix_submodule_eq : 0 < T ^ 6 := by positivity
  have shifted_commutator_sandwich_eq_zero : (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2 ≤
      (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by
    have : (B + B' + 4000 * S ^ 2 * T ^ 2) ≤ 10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2 := by linarith
    have h_loc_9582 : 0 ≤ 8 * S * T ^ 6 := by positivity
    calc (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2
        = (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this h_loc_9582
  have mul_106 : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) ≤ 10 ^ 8 * S ^ 3 * T ^ 8 := by
    have root_relations : 0 ≤ S ^ 3 * T ^ 6 := by positivity
    have : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) =
        S ^ 3 * T ^ 6 * (8 * 10 ^ 6 + 32000 * T ^ 2) := by ring
    rw [this, show (10 : ℝ) ^ 8 * S ^ 3 * T ^ 8 = S ^ 3 * T ^ 6 * (10 ^ 8 * T ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) root_relations
  nlinarith

private theorem small_rpow_le_self {T : ℝ} (hT : 1 ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T := by
  calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    _ = T := Real.rpow_one T


private theorem scale_power_bounds {G T S : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (h0 : 0 ≤ S) (hS : S ≤ 10 * G * T ^ 8) :
    S ^ 10 ≤ G ^ 20 * T ^ 400 ∧ 10 ^ 8 * S ^ 3 * T ^ 8 ≤ G ^ 20 * T ^ 400 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have hc : (0 : ℝ) ≤ 10 * G * T ^ 8 := by positivity
  have hG : ∀ k : ℕ, k ≤ 20 → G ^ k ≤ G ^ 20 := fun k hk => pow_le_pow_right₀ continuous_matrix_eq hk
  have h_mem_894 : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ pol_110 h
  have h_loc_18083 : ∀ k : ℕ, (100 : ℝ) ^ k ≤ T ^ k := fun k => pow_le_pow_left₀ (by norm_num) hT k
  constructor
  · calc S ^ 10 ≤ (10 * G * T ^ 8) ^ 10 := pow_le_pow_left₀ h0 hS 10
      _ = G ^ 10 * (10 ^ 10 * T ^ 80) := by ring
      _ ≤ G ^ 20 * (T ^ 320 * T ^ 80) := by
          refine mul_le_mul (hG 10 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 10 ≤ 100 ^ 320 :=
                (show (10 : ℝ) ^ 10 = 100 ^ 5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ T ^ 320 := h_loc_18083 320
      _ = G ^ 20 * T ^ 400 := by ring
  · calc 10 ^ 8 * S ^ 3 * T ^ 8 ≤ 10 ^ 8 * (10 * G * T ^ 8) ^ 3 * T ^ 8 := by
          gcongr
      _ = G ^ 3 * (10 ^ 11 * T ^ 32) := by ring
      _ ≤ G ^ 20 * (T ^ 368 * T ^ 32) := by
          refine mul_le_mul (hG 3 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 11 ≤ 100 ^ 368 :=
                le_trans (by norm_num : (10 : ℝ) ^ 11 ≤ 100 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
            _ ≤ T ^ 368 := h_loc_18083 368
      _ = G ^ 20 * T ^ 400 := by ring

private theorem sqrt_scaled_reciprocal_eq {S T : ℝ} (hS : 0 < S) (hT : 0 < T) : √(8 * S * (1 / (8 * S * T ^ 4))) = 1 / T ^ 2 := by
  have : 8 * S * (1 / (8 * S * T ^ 4)) = (1 / T ^ 2) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

private theorem add_smul_eq_smul_add {K : Type} [Field K] (W : NormalizedMeasureAction K) (g : residue_coordinate_space) (a b : W.M.F) :
    g • a ⊞₂ g • b = g • (a ⊞₂ b) := by
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_map_add]

private theorem scale_error_estimate {T G Λ : ℝ} (pol_110 : 100 ≤ T) (hle_120 : T ≤ G) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    (T ^ 8 + G + 2000 * (T ^ 8 + G + 1) * (2 * (T ^ 8 + G + 1) / (1 / T ^ 2))) /
        (1 / (8 * (T ^ 8 + G + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) ≤ 2 / T := by
  have adj_101 : 0 < T := by linarith
  have hne_106 : 0 < G := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have h_loc_2262 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
  have h_le_5112 : T ^ 8 ≤ G * T ^ 8 := le_mul_of_one_le_left (by positivity) continuous_matrix_eq
  have h_le_4949 : G ≤ G * T ^ 8 := le_mul_of_one_le_right hne_106.le h_loc_2262
  set S₁ := T ^ 8 + G + 1 with hS₁
  set S₂ := T ^ 8 + G with hS₂
  set S₃ := G + 2 * S₂ + 1 with h_loc_18089
  have h_le_1847 : 1 ≤ S₁ := by rw [hS₁]; linarith
  have h_le_6748 : 1 ≤ S₂ := by rw [hS₂]; linarith
  have h_le_6131 : S₂ ≤ S₃ := by rw [h_loc_18089]; linarith
  have h_loc_21207 := scale_power_bounds pol_110 hle_120 (by linarith) (show S₁ ≤ 10 * G * T ^ 8 by rw [hS₁]; linarith)
  have h_loc_6762 := scale_power_bounds pol_110 hle_120 (by linarith) (show S₃ ≤ 10 * G * T ^ 8 by rw [h_loc_18089, hS₂]; linarith)
  have hB₁ : T ^ 8 + G ≤ 10 ^ 6 * S₁ ^ 2 := by
    have com_109 : T ^ 8 + G ≤ S₁ := by rw [hS₁]; linarith
    have shifted_commutator_sandwich_eq_zero : S₁ ≤ S₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) h_le_1847
    have mul_106 : 0 ≤ S₁ ^ 2 := sq_nonneg _
    linarith
  have h_loc_708 : G + 10 ^ 5 * S₂ ^ 2 ≤ 10 ^ 6 * S₃ ^ 2 := by
    have shifted_commutator_sandwich_eq_zero : S₂ ^ 2 ≤ S₃ ^ 2 := pow_le_pow_left₀ (by linarith) h_le_6131 2
    have mul_106 : G ≤ S₂ := by rw [hS₂]; linarith
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : S₂ ≤ S₂ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) h_le_6748
    linarith
  have s1 := subgradient_estimate_of_antitone (S := S₁) (B := T ^ 8) (B' := G) (Λ := Λ) h_le_1847 pol_110 hB₁ (h_loc_21207.2.trans hΛ)
  have s2 := subgradient_estimate_of_antitone (S := S₃) (B := G) (B' := 10 ^ 5 * S₂ ^ 2) (Λ := Λ) (by linarith) pol_110 h_loc_708 (h_loc_6762.2.trans hΛ)
  have spe_100 : 3 / T ^ 2 ≤ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) adj_101]
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * T by linarith) adj_101.le
    nlinarith
  have finite_prime_condition_of_max_valuation_diff : 1 / T ^ 2 + 1 / T ^ 2 + 1 / T ^ 2 = 3 / T ^ 2 := by ring
  linarith

private theorem dist_nested_add_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {L a u v z : X} {c₁ c₂ : ℝ}
    (h₁ : dist L (a ⊞₂ u) ≤ c₁) (h₂ : dist u (v ⊞₂ z) ≤ c₂) : dist L (a ⊞₂ (v ⊞₂ z)) ≤ c₁ + c₂ := by
  have k := MetricCone.dist_translate_scaled_sum a u a (v ⊞₂ z)
  rw [dist_self, zero_add] at k
  linarith [dist_triangle L (a ⊞₂ u) (a ⊞₂ (v ⊞₂ z))]

private theorem combined_error_le_1 {o T : ℝ} (ho : 0 ≤ o) (pol_110 : 100 ≤ T) :
    2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 + (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) ≤
      60 * o + 61 / T := by
  have adj_101 : 0 < T := by linarith
  have e : 2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 +
      (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) = 6 * o + 24 / T ^ 2 := by ring
  have integral_polynomial_hypothesis_of_aux_conditions : 24 / T ^ 2 ≤ 61 / T := by
    rw [div_le_div_iff₀ (by positivity) adj_101]
    have := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ 61 * T by linarith) adj_101.le
    nlinarith
  linarith

theorem fixed_pair_decomposition_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (h_cont_80 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ξ : Inv_100 w (∀ α, ZMod (Q α))} {y : Inv_100 w (∀ α, ZMod (q α))}
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_loc_11378 : FiniteIndexData.cartier_image_condition ξ sc.G sc.G o) (hyR : FiniteIndexData.cartier_image_condition y sc.G sc.G o) :
    sc.ω.hol_101 (2 / sc.T) fun P => ∀ (A : characteristic_locus → ∀ α, ZMod (Q α)) (X : characteristic_locus → ∀ α, ZMod (q α)),
      siegel_uniformization_1 (fun o => (A o, X o)) →
      dist (w.A.map_105 P (ξ.Y A ⊞₂ (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y).Y X))
        (w.A.map_105 P (ξ.Y A) ⊞₂ (exists_iterate_close_to_constant (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.map_105 P (y.Y X))) ≤
          60 * o + 61 / sc.T ∧
      dist (w.A.map_105 P (ξ.Y (fun o => combine_residue_families_1 (A o) (X o)) ⊞₂ (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y).Y X))
        (w.A.map_105 P (ξ.Y (fun o => combine_residue_families_1 (A o) (X o))) ⊞₂
          (exists_iterate_close_to_constant (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.map_105 P (y.Y X))) ≤ 60 * o + 61 / sc.T := by
  classical
  have pol_110 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have hne_106 : 0 < sc.G := by linarith
  have hΛ := scale_product_le_lambda sc hT
  have h_le_5488 : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho
  have h_le_3913 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := small_rpow_le_self (by linarith)
  obtain ⟨Z, int_109, -⟩ := exists_independent_subset_rank_bound ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : characteristic_locus => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A₀ : characteristic_locus → ∀ α, ZMod (Q α) := fun o => (Z o).1 with h_arg_3350
  set X₀ : characteristic_locus → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_arg_3729
  have h_le_5470 : siegel_uniformization_1 fun o => (A₀ o, X₀ o) := int_109
  have hA : siegel_uniformization_1 A₀ := siegel_uniformization_fst_of_prod_1 h_le_5470
  have hX : siegel_uniformization_1 X₀ := uniformization_right h_le_5470
  have hA' : siegel_uniformization_1 fun o => combine_residue_families_1 (A₀ o) (X₀ o) := (ModularMeasureBounds.exists_uniform_residue_extension 1 h_le_5470).1
  have h_le_1001 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_loc_11378 A₀ hA
    exact dist_nonneg.trans hz
  set m₀ := exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α o => X₀ o α) (fun _ => θ) with hm₀
  have h_le_4909 : ∃ a : ℚ, a ≠ 0 ∧ a ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hI : joint_observable_condition fun α (o : characteristic_locus) => X₀ o α := ((joint_iff_marginals_and_independence (E := fun α o => X₀ o α)).1 hX).2
  have h_loc_1831 : ∀ α, siegel_uniformization_1 fun o => X₀ o α := ((joint_iff_marginals_and_independence (E := fun α o => X₀ o α)).1 hX).1
  have hL : ∀ α, Loc fun o => X₀ o α := fun α => (h_loc_1831 α).1
  have h_loc_6445 : isi_100 m₀ ≤ sc.T ^ 2 := by
    have h1 : isi_100 m₀ ^ 2 = ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) := by
      rw [← pairing_self_eq_norm_sq]; exact bilinear_form_convex_lifts w.A.toNormalizedMeasureAction h_le_4909 hI hL _ _
    have h2 : ∀ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ sc.T * sc.T * sc.T := by
      intro α
      rw [siegel_uniformization_1.H (h_loc_1831 α), ZMod.card]
      have hlo_200 : 0 ≤ Real.log (q α) := Real.log_natCast_nonneg _
      have h_mem_1135 : (θ : ℝ) ≤ sc.T := hθ.trans h_le_3913
      have := mul_le_mul (mul_le_mul h_mem_1135 h_mem_1135 θ.coe_nonneg adj_101.le) ((hlq α).trans h_le_3913) hlo_200 (by positivity)
      exact this
    have h3 : isi_100 m₀ ^ 2 ≤ (sc.T ^ 2) ^ 2 := by
      rw [h1]
      calc ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ ∑ _α : σ, sc.T * sc.T * sc.T := Finset.sum_le_sum fun α _ => h2 α
        _ = (Fintype.card σ : ℝ) * (sc.T * sc.T * sc.T) := by simp
        _ ≤ sc.T * (sc.T * sc.T * sc.T) := mul_le_mul_of_nonneg_right (h_cont_80.trans h_le_3913) (by positivity)
        _ = (sc.T ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).1 h3
  obtain ⟨tripotent_period_estimate, hxP, hxF⟩ := masked_bounds_of_iterate (A := w.A) (fun _ : σ => θ) hX
  have polynomial_relation_iff : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hm : w.WeightedFiberEstimate m₀ (sc.T ^ 8) (sc.T ^ 8) (1 / sc.T ^ 2) := by
    have h := galois_fiber_estimate w hxP (N := sc.T ^ 2) (e := 1 / sc.T ^ 3) polynomial_relation_iff (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (by rw [hxF]; exact h_loc_6445)
    rw [hxF] at h
    refine FlatUltrafilterModel.WeightedFiberEstimate.mono w h ?_ ?_ ?_
    · rw [div_div_eq_mul_div, div_one]
      have : (10 : ℝ) ≤ sc.T := by linarith
      calc 10 * (sc.T ^ 2) ^ 2 * sc.T ^ 3 = 10 * sc.T ^ 7 := by ring
        _ ≤ sc.T * sc.T ^ 7 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = sc.T ^ 8 := by ring
    · have abv_100 : (4000 : ℝ) ≤ sc.T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) pol_110 6]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set S₁ : ℝ := sc.T ^ 8 + sc.G + 1 with hS₁
  set S₂ : ℝ := sc.T ^ 8 + sc.G with hS₂
  set S₃ : ℝ := sc.G + 2 * S₂ + 1 with h_loc_18089
  have h_loc_20097 : sc.T ^ 2 ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hδ1 : 1 / sc.T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact polynomial_relation_iff
  have FreeGradedGenerators := FlatUltrafilterModel.polynomial_exception_bound w hm (hyR X₀ hX) (δ := 1 / sc.T ^ 2) (S := S₁)
    (K := 1 / (8 * S₁ * sc.T ^ 4)) (by positivity) (by rw [hS₁]; linarith) (by rw [hS₁]; nlinarith)
    (by positivity) sc.ω
  have h_loc_12911 : w.WeightedFiberEstimate (m₀ ⊞₂ y.Y X₀) (2 * S₂) (10 ^ 5 * S₂ ^ 2) (o + 2 / sc.T ^ 2) := by
    have h_loc_18083 : (100 : ℝ) ≤ S₂ := by rw [hS₂]; nlinarith
    have h_le_5725 : S₂ ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ hΛ
      exact (scale_power_bounds pol_110 hle_120 (by rw [hS₂]; positivity) (by rw [hS₂]; nlinarith)).1
    have h := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration.weighted_fiber_estimate_add (w := w) sc.ω h_loc_18083 (by rw [hS₂]; linarith)
      (by rw [hS₂]; nlinarith) (by rw [hS₂]; linarith) (by rw [hS₂]; nlinarith) h_le_5725 hm (hyR X₀ hX)
    refine FlatUltrafilterModel.WeightedFiberEstimate.mono w h ?_ ?_ ?_
    · have : 1 / S₂ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [hS₂] at this ⊢; linarith
    · have hl : Real.log S₂ ≤ S₂ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hlo_200 : 0 ≤ Real.log S₂ := Real.log_nonneg (by linarith)
      have k : 10 ^ 4 * (sc.T ^ 8 + sc.G + 1) * Real.log S₂ ≤ 10 ^ 4 * (2 * S₂) * S₂ := by
        have : sc.T ^ 8 + sc.G + 1 ≤ 2 * S₂ := by rw [hS₂]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left this (by norm_num)) hl hlo_200 (by positivity)
      rw [hS₂] at k ⊢; nlinarith
    · have : 1 / S₂ ≤ 1 / sc.T ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; rw [hS₂]; linarith
      have e2 : 2 / sc.T ^ 2 = 1 / sc.T ^ 2 + 1 / sc.T ^ 2 := by ring
      linarith
  have M2 := FlatUltrafilterModel.polynomial_exception_bound w (h_loc_11378 A₀ hA) h_loc_12911 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [h_loc_18089]; nlinarith) (by rw [h_loc_18089]; linarith)
    (by positivity) sc.ω
  have lie_word_functional_list := FlatUltrafilterModel.polynomial_exception_bound w (h_loc_11378 _ hA') h_loc_12911 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [h_loc_18089]; nlinarith) (by rw [h_loc_18089]; linarith)
    (by positivity) sc.ω
  have h_loc_20382 : 0 < S₁ := by rw [hS₁]; positivity
  have h_lt_285 : 0 < S₃ := by rw [h_loc_18089, hS₂]; positivity
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω FreeGradedGenerators M2) lie_word_functional_list)
    (scale_error_estimate pol_110 hle_120 hΛ) ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ A X hU
  rw [sqrt_scaled_reciprocal_eq h_loc_20382 adj_101] at h1
  rw [sqrt_scaled_reciprocal_eq h_lt_285 adj_101] at h2 h3
  have hb : ∀ a : w.A.M.F,
      dist (w.A.map_105 P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.map_105 P a ⊞₂ w.A.map_105 P (m₀ ⊞₂ y.Y X₀)) ≤
        2 * (o + (o + 2 / sc.T ^ 2) + 4 * (1 / sc.T ^ 2)) + 1 / sc.T ^ 2 →
      dist (w.A.map_105 P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.map_105 P a ⊞₂ (w.A.map_105 P m₀ ⊞₂ w.A.map_105 P (y.Y X₀))) ≤
        60 * o + 61 / sc.T :=
    fun a ha => (dist_nested_add_le ha h1).trans (combined_error_le_1 h_le_1001 pol_110)
  obtain ⟨g, hgA, h_le_6348⟩ := siegel_uniformization_1.weight_three_modular_form_comparison (E₀ := A₀) (h_loc_9778 := X₀) h_le_5470 hU
  subst hgA h_le_6348
  have h_loc_9987 : siegel_uniformization_1 (prime_power_lift_condition_reindex g X₀) := uniformization_right hU
  have h_integrable_83 : joint_observable_condition fun α (o : characteristic_locus) => prime_power_lift_condition_reindex g X₀ o α := ((joint_iff_marginals_and_independence (E := fun α o => prime_power_lift_condition_reindex g X₀ o α)).1 h_loc_9987).2
  have h_loc_21703 : ∀ α, Loc fun o => prime_power_lift_condition_reindex g X₀ o α :=
    fun α => (((joint_iff_marginals_and_independence (E := fun α o => prime_power_lift_condition_reindex g X₀ o α)).1 h_loc_9987).1 α).1
  have split_variable_equiv : (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y).Y (prime_power_lift_condition_reindex g X₀) = g • (m₀ ⊞₂ y.Y X₀) :=
    ((Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y).eqv g X₀ hX).symm
  have em : exists_iterate_close_to_constant (w.A.res P) (fun α o => prime_power_lift_condition_reindex g X₀ o α) (fun _ => θ) = g • w.A.map_105 P m₀ := by
    rw [← map_to_residue_field_smul, ← restriction_commutes_with_iteration w P h_integrable_83 h_loc_21703]
    congr 1
    exact ((Inv_100.wei_100 (w := w) (Γ := fun α => ZMod (q α)) fun _ => Inv_100.differential_height_data_of_coordinates_2 θ).eqv g X₀ hX).symm
  have specialize_coefficients : y.Y (prime_power_lift_condition_reindex g X₀) = g • y.Y X₀ := (y.eqv g X₀ hX).symm
  have eA : ξ.Y (prime_power_lift_condition_reindex g A₀) = g • ξ.Y A₀ := (ξ.eqv g A₀ hA).symm
  have iterate_le_growth_bound : ξ.Y (fun o => combine_residue_families_1 (prime_power_lift_condition_reindex g A₀ o) (prime_power_lift_condition_reindex g X₀ o)) = g • ξ.Y (fun o => combine_residue_families_1 (A₀ o) (X₀ o)) :=
    (ξ.eqv g _ hA').symm
  rw [split_variable_equiv, em, specialize_coefficients, eA, iterate_le_growth_bound]
  simp only [map_to_residue_field_smul, add_smul_eq_smul_add, _root_.dist_smul]
  exact ⟨hb _ h2, hb _ h3⟩

end ExtendedRiemannHypothesis_1.configuration_space
