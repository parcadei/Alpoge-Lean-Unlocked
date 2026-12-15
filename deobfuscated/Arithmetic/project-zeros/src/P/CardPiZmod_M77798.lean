module
public import P.BoundedParameterSmulEstimate_M92064
import P.ExistsColumnChoiceForDetProduct_M70893
import P.PrimePowerLiftConditionReindex_M74183
import P.EntropyLeOfObservable_M67268
import P.DistResidueMapLe_M30227

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteResidueWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}
variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem combine_coordinates_pair_uniform (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    padic_coefficient_condition fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => combine_residue_families_1 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // combine_residue_families_1 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [combine_residue_families_1]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [combine_residue_families_1] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem balanced_combine_residues (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    padic_coefficient_condition fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => combine_residue_families_1 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // combine_residue_families_1 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [combine_residue_families_1]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [combine_residue_families_1] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem card_pi_zmod (q : σ' → ℕ) [∀ α, NeZero (q α)] :
    (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
  rw [Fintype.card_pi]
  push_cast
  simp [ZMod.card]

omit [DecidableEq σ'] in
theorem one_le_prod_moduli (q : σ' → ℕ) [∀ α, NeZero (q α)] : (1 : ℝ) ≤ ∏ α, (q α : ℝ) := by
  have h : 0 < ∏ α, q α := Finset.prod_pos fun α _ => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have : (1 : ℝ) ≤ ((∏ α, q α : ℕ) : ℝ) := by exact_mod_cast h
  simpa using this

namespace FiniteMeasureScaleBounds

variable {S S₁ δ : ℝ}

theorem scaled_log_bound_le (hr : FiniteMeasureScaleBounds S S₁ δ) : 2 * 10 ^ 9 * (2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, level_ne_one, -⟩ := hr.exists_same_power_classes_generated
  have hS₁ := hr.power_lower_bound
  have h2 : 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 6 := by
    have : (2 * 10 ^ 9 * (2 * 10 ^ 6) : ℝ) ≤ S₁ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
      _ = S₁ ^ 6 := by ring
  have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ Real.log S by linarith)
  linarith

theorem scale_pow_log_le (hr : FiniteMeasureScaleBounds S S₁ δ) : 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, level_ne_one, -⟩ := hr.exists_same_power_classes_generated
  have hS₁ := hr.power_lower_bound
  have h2 : 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show (2 * 10 ^ 8 : ℝ) ≤ S₁ by linarith)
      (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
    calc 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
      _ = S₁ ^ 6 := by ring
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

end FiniteMeasureScaleBounds

theorem residue_measure_entropy_bound {S S₁ δ : ℝ} (hr : FiniteMeasureScaleBounds S S₁ δ) (hδ : 1 / S₁ ≤ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁)
    (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2) {y : Inv_100 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (exists_algebraically_closed_lift ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q α)) hX.1
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.2 ⟨hX, hU, hind.symm⟩
  rw [show exists_algebraically_closed_lift ρ q' y = push (product_siegel_family_1 ρ q' y) from rfl, push_family_apply_1 _ X U h_le_5808]
  obtain ⟨h1, h_loc_429, hS, prime_bound_le, hinv, level_ne_one, -⟩ := hr.exists_same_power_classes_generated
  have hδ1 := hr.inv_le_one_1
  have exh_100 := hr.derivation_bound_of_gauss_valuation
  have h4 := hr.scaled_log_bound_le
  have h5 := hr.scale_pow_log_le
  have hS₁ := hr.power_lower_bound
  have h_loc_20222 := uniformization_comp_1 (balanced_combine_residues (q := q) q') (exi_114 X U) h_le_5808
  have int_109 : Loc fun o => (exi_114 X U o).2 := h_le_5808.1.comp Prod.snd
  have h_le_936 : H (fun o => (exi_114 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [siegel_uniformization_1.H hU, card_pi_zmod]
    exact hH
  have hη : 1 / (8 * S₁) ≤ δ := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hδ
  have hA := scale_comparison hr (h _ h_loc_20222) hR (by linarith) ρ hρ int_109 hσ h_loc_6297 h_le_936 hinv hδ1
  have h_loc_9039 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prime_bound_le]; linarith)
  have h_lt_505 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_loc_8589 : 0 ≤ (ρ : ℝ) * σ := mul_nonneg h_lt_505 (by linarith)
  have h_le_6199 : 0 ≤ (ρ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg h_loc_8589 h_loc_9039
  have h_loc_320 : 0 ≤ (ρ : ℝ) * δ := mul_nonneg h_lt_505 prime_bound_le.le
  have abv_100 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hP := local_weighted_fiber_estimate_1 hr hA (by linarith) (by linarith) hX.1 hη hδ1
  exact FlatUltrafilterModel.WeightedFiberEstimate.mono _ hP (by linarith) (by linarith) (by linarith)

theorem product_residue_measure_entropy_bound {S S₁ δ : ℝ} (hr : FiniteMeasureScaleBounds S S₁ δ) (hδ : 1 / S₁ ≤ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : Inv_100 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (square_corner_bounds_lift θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q' α)) hX.1
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.2 ⟨hX, hU, hind.symm⟩
  rw [show square_corner_bounds_lift θ q' y = push (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y)) from rfl, push_family_apply_1 _ X U h_le_5808]
  obtain ⟨h1, h_loc_429, hS, prime_bound_le, hinv, level_ne_one, -⟩ := hr.exists_same_power_classes_generated
  have hδ1 := hr.inv_le_one_1
  have exh_100 := hr.derivation_bound_of_gauss_valuation
  have h4 := hr.scaled_log_bound_le
  have h5 := hr.scale_pow_log_le
  have hS₁ := hr.power_lower_bound
  have h_loc_20222 := uniformization_comp_1 (combine_coordinates_pair_uniform (q := q) q') (exi_114 X U) h_le_5808
  have tangent_size_one_of_height_axioms := one_le_prod_moduli q
  have h_ne_zero_835 := one_le_prod_moduli q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_le_5284 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg tangent_size_one_of_height_axioms
  have h_loc_11107 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_ne_zero_835
  have map_zeta_ratio : Loc fun o => (exi_114 X U o).1 := h_le_5808.1.comp Prod.fst
  have hZ2 : Loc fun o => (exi_114 X U o).2 := h_le_5808.1.comp Prod.snd
  have h_cont_93 : H (fun o => (exi_114 X U o).1) ≤ σ ^ 2 := by
    show H X ≤ σ ^ 2
    rw [siegel_uniformization_1.H hX, card_pi_zmod]
    linarith
  have h_le_936 : H (fun o => (exi_114 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [siegel_uniformization_1.H hU, card_pi_zmod]
    linarith
  have analytic_polynomial_condition_94 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ σ ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, card_pi_zmod, card_pi_zmod]
    exact hH
  have h_loc_9039 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prime_bound_le]; linarith)
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_le_8483 : 0 ≤ (θ : ℝ) * σ := mul_nonneg h_ne_zero_1249 (by linarith)
  have h_le_1953 : 0 ≤ (θ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg h_le_8483 h_loc_9039
  have h_loc_16296 : 0 ≤ σ * Real.log (σ / δ) := mul_nonneg (by linarith) h_loc_9039
  have h_le_7163 : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_ne_zero_1249 prime_bound_le.le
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
  have hA1 := scale_comparison hr (h _ h_loc_20222) hR (by linarith) θ hθ hZ2 hσ h_loc_6297 h_le_936 h_mem_2507 h_le_3447
  have hA2 := scale_comparison hr hA1 (by linarith) (by linarith) 2 h_le_950 map_zeta_ratio hσ h_loc_6297 h_cont_93 h_mem_2507 h_le_3447
  rw [h2] at hA2
  have complex_derivative_eq := scale_comparison hr hA2 (by linarith) (by linarith) 2 h_le_950 hZ2 hσ h_loc_6297 h_le_936 h_mem_2507 h_le_3447
  rw [h2] at complex_derivative_eq
  have hfix := (square_corner_bounds_map 2 Prod.snd (square_corner_bounds_map 2 Prod.fst (extend_product_family θ q' y))).fix (exi_114 X U) h_le_5808
  have matrix_differential_eq := bounded_parameter_smul_estimate hr hη h_le_3447 h_le_5808 hfix 2 h_le_950 hσ h_loc_6297 analytic_polynomial_condition_94 complex_derivative_eq (by rw [h2]; linarith) (by linarith)
  rw [h2] at matrix_differential_eq
  have matrix_submodule_law := local_weighted_fiber_estimate_1 hr matrix_differential_eq (by linarith) (by linarith) hX.1 hη h_le_3447
  exact FlatUltrafilterModel.WeightedFiberEstimate.mono _ matrix_submodule_law (by linarith) (by linarith) (by linarith)

end ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteResidueWeights_1
