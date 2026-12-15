module

public import P.SquareCornerBoundsMap_M16091
public import P.SeparatedScaleBounds_M23067
public import P.CardPiZmod_M77798
public import P.BoundedParameterSmulEstimate_M92064
public import P.FiniteMeasureScaleBounds_M81327
public import P.SiegelUniformizationCoordinate_M48199
public import P.BoundedAndZeroSmul_M44795
public import P.SumCharacterMap_M52599
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem three_le_log_of_large {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

theorem log_sqrt_billion_floor_le : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

theorem sqrt_log_estimate {c z S₁ hle_112 θ : ℝ} (hcz : 1 ≤ c * z) (h_arg_8492 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ hle_112) (h_ne_zero_1249 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / hle_112)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / hle_112)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) hδ
  have period_coordinates_2 : 3 ≤ Real.log S₁ := three_le_log_of_large hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have exc_101 : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have h_le_7863 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have h_lt_985 : 0 < √2 := by positivity
  have h_loc_5194 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt h_arg_8492
  have h_loc_6864 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log exc_101 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / hle_112 ≤ S₁ := by
    rw [div_le_iff₀ prime_bound_le]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / hle_112) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / hle_112 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / hle_112) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul h_lt_985.ne' exc_101.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) h_le_7863 h_lt_985.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have h_loc_3471 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / hle_112)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg exc_101.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_loc_4062 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have h_loc_5751 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_sqrt_billion_floor_le
      linarith
    have h_lt_325 : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu h_lt_325
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [h_loc_4062]; have := mul_le_mul_of_nonneg_left h_loc_5751 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have spe_100 : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have finite_prime_condition_of_max_valuation_diff : S₁ = u ^ 2 := hu.symm
    nlinarith


variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem separated_scale_family_estimate {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (θ : ℝ≥0) (h_le_5931 : (θ : ℝ) ≤ 1) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : Inv_100 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * s * (1 + Real.log (s / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (prime_power_residue_family_condition.square_corner_bounds_map_1 θ q' y) (R + 200 * s * (1 + Real.log (s / δ)) + 10)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * δ) := by
  have hθ : (θ : ℝ) ≤ S₁ := by linarith [hr.power_lower_bound]
  have hro : FiniteResidueWeights_1.FiniteMeasureScaleBounds S S₁ δ := ⟨hr.power_lower_bound, hr.log_identity,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.power_lower_bound]) (by linarith [hr.power_lower_bound])) hr.inv_scale_le, hr.inv_le_one_1, hr.exists_bounded_degree_coefficients⟩
  intro V hV
  obtain ⟨h1, h_loc_429, hS, prime_bound_le, hinv, level_ne_one, -⟩ := hro.exists_same_power_classes_generated
  have hδ := hr.inv_scale_le
  have hδ1 := hr.inv_le_one_1
  have exh_100 := hro.derivation_bound_of_gauss_valuation
  have h4 := hro.scaled_log_bound_le
  have hS₁ := hr.power_lower_bound
  have h_loc_20222 := uniformization_comp_1 (FiniteResidueWeights_1.combine_coordinates_pair_uniform (q := q) q') V hV
  have hV1 : siegel_uniformization_1 fun o => (V o).1 := uniformization_comp_1 fst_satisfies_prime_condition V hV
  have hV2 : siegel_uniformization_1 fun o => (V o).2 := uniformization_comp_1 snd_projection_condition V hV
  have tangent_size_one_of_height_axioms := FiniteResidueWeights_1.one_le_prod_moduli q
  have h_ne_zero_835 := FiniteResidueWeights_1.one_le_prod_moduli q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_le_5284 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg tangent_size_one_of_height_axioms
  have h_loc_11107 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_ne_zero_835
  have map_zeta_ratio : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h_cont_93 : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [siegel_uniformization_1.H hV1, FiniteResidueWeights_1.card_pi_zmod]
    linarith
  have h_le_936 : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [siegel_uniformization_1.H hV2, FiniteResidueWeights_1.card_pi_zmod]
    linarith
  have analytic_polynomial_condition_94 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, FiniteResidueWeights_1.card_pi_zmod, FiniteResidueWeights_1.card_pi_zmod]
    exact hH
  have h_loc_9039 : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ prime_bound_le]; linarith)
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_le_8483 : 0 ≤ (θ : ℝ) * s := mul_nonneg h_ne_zero_1249 (by linarith)
  have h_le_1953 : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg h_le_8483 h_loc_9039
  have h_loc_16296 : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) h_loc_9039
  have h_le_7163 : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_ne_zero_1249 prime_bound_le.le
  have h_loc_14196 : (θ : ℝ) * s ≤ s := by nlinarith
  have h_loc_19601 : (θ : ℝ) * s * Real.log (s / δ) ≤ s * Real.log (s / δ) := mul_le_mul_of_nonneg_right h_loc_14196 h_loc_9039
  have h_loc_8625 : (θ : ℝ) * δ ≤ δ := by nlinarith
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h_le_3447 : δ / 8 ≤ 1 := by linarith
  have h_mem_2507 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_loc_429) hη
  have abv_100 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_le_950 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := FiniteResidueWeights_1.scale_comparison hro (h _ h_loc_20222) hR (by linarith) θ hθ hZ2 hs hs₁ h_le_936 h_mem_2507 h_le_3447
  have hA2 := FiniteResidueWeights_1.scale_comparison hro hA1 (by linarith) (by linarith) 2 h_le_950 map_zeta_ratio hs hs₁ h_cont_93 h_mem_2507 h_le_3447
  rw [h2] at hA2
  have complex_derivative_eq := FiniteResidueWeights_1.scale_comparison hro hA2 (by linarith) (by linarith) 2 h_le_950 hZ2 hs hs₁ h_le_936 h_mem_2507 h_le_3447
  rw [h2] at complex_derivative_eq
  have hfix := (square_corner_bounds_map 2 Prod.snd (square_corner_bounds_map 2 Prod.fst (extend_product_family θ q' y))).fix V hV
  have matrix_differential_eq := FiniteResidueWeights_1.bounded_parameter_smul_estimate hro hη h_le_3447 hV hfix 2 h_le_950 hs hs₁ analytic_polynomial_condition_94 complex_derivative_eq (by rw [h2]; linarith) (by linarith)
  rw [h2] at matrix_differential_eq
  have matrix_submodule_law := FiniteResidueWeights_1.scale_comparison hro matrix_differential_eq (by linarith) (by linarith) θ hθ map_zeta_ratio hs hs₁ h_cont_93 h_mem_2507 h_le_3447
  have h_loc_11987 := (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y))).fix V hV
  have h_le_8763 := FiniteResidueWeights_1.bounded_parameter_smul_estimate hro hη h_le_3447 hV h_loc_11987 θ hθ hs hs₁ analytic_polynomial_condition_94 matrix_submodule_law (by linarith) (by linarith)
  exact FlatUltrafilterModel.WeightedFiberEstimate.mono _ h_le_8763 (by linarith) (by linarith) (by linarith)

theorem joint_observable_of_uniformization_2 {κ : Type} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} [∀ k, NeZero (m k)]
    {X : characteristic_locus → ∀ k, ZMod (m k)} (hX : siegel_uniformization_1 X) : joint_observable_condition fun k o => X o k := by
  refine ⟨fun k => (com_125.siegel_uniformization_coordinate_3 (X := fun k o => X o k) hX k).1, fun c => ?_⟩
  have h1 : thi_100 (fun ω => ∀ k, X ω k = c k) = 1 / Fintype.card (∀ k, ZMod (m k)) := by
    rw [← hX.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ k, thi_100 (fun ω => X ω k = c k) = 1 / (m k : ℝ) := by
    intro k
    rw [(com_125.siegel_uniformization_coordinate_3 (X := fun k o => X o k) hX k).2 (c k), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun k _ => h2 k, Fintype.card_pi]
  simp [ZMod.card]

theorem square_corner_bounds_paired_product (A : ∀ α, Inv_100 w (ZMod (q α))) (B : ∀ α, Inv_100 w (ZMod (q' α))) :
    SquareCornerBounds (exi_108 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _)
        (Inv_100.box (Inv_100.wei_100 A) (Inv_100.wei_100 B)))
      (Inv_100.wei_100 fun s => Sum.rec (motive := fun s => Inv_100 w (ZMod (Sum.elim q q' s))) A B s) 0 := by
  intro X hX
  have h_loc_3096 : ∀ s, siegel_uniformization_1 fun o => X o s := fun s => com_125.siegel_uniformization_coordinate_3 (X := fun s o => X o s) hX s
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) (joint_observable_of_uniformization_2 hX)
    (x := fun s => (Sum.rec (motive := fun s => Inv_100 w (ZMod (Sum.elim q q' s))) A B s).Y fun o => X o s)
    (fun s => ⟨mem_polar_cone_of_action_eq_zero ((Sum.rec (motive := fun s => Inv_100 w (ZMod (Sum.elim q q' s))) A B s).mean _ (h_loc_3096 s)),
      (Sum.rec (motive := fun s => Inv_100 w (ZMod (Sum.elim q q' s))) A B s).fix _ (h_loc_3096 s)⟩)
  have huniv : (Finset.univ : Finset (σ ⊕ σ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have key : (Inv_100.wei_100 fun s => Sum.rec (motive := fun s => Inv_100 w (ZMod (Sum.elim q q' s))) A B s).Y X =
      (exi_108 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _)
        (Inv_100.box (Inv_100.wei_100 A) (Inv_100.wei_100 B))).Y X := by
    change prime_power_fiber_scaling_finset_sum Finset.univ (fun s => (Sum.rec (motive := fun s => Inv_100 w (ZMod (Sum.elim q q' s))) A B s).Y
        fun o => X o s) =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (A α).Y fun o => X o (Sum.inl α)) ⊞₂
        prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (B α).Y fun o => X o (Sum.inr α))
    rw [huniv, MetricCone.AdditivePairingCone.disjoint_union_character h_loc_5357 (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hmem i),
      MetricCone.AdditivePairingCone.sum_character_map h_loc_5357 _ (fun i _ => hmem (Function.Embedding.inl i)),
      MetricCone.AdditivePairingCone.sum_character_map h_loc_5357 _ (fun i _ => hmem (Function.Embedding.inr i))]
    rfl
  rw [← key, dist_self]

end ExtendedRiemannHypothesis_1.ModularAverages
