module

public import P.NegMulErrorBound_M48366
public import P.SiegelScaleBounds_M04396
public import P.SquareCornerBounds_M08298
public import P.SeparatedScaleBounds_M23067
import P.ExistsBoundAfterMatrixMap_M59365
import P.AnalyticMatrixBoundsMono_M00916
import P.CardPiZmod_M77798
import P.TranslatedFiberTransform_M50375
import P.WeightedProductMap_M63307
import P.NegativePowerErrorBound_M46527

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def square_corner_bounds_map_1 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : Inv_100 w (∀ α, ZMod (q α))) :
    Inv_100 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y)))

instance ne_zero_sum_elim_1 (s : σ ⊕ σ) : NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def invariant_siegel_sum (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : Inv_100 w (∀ α, ZMod (q α))) :
    Inv_100 w (∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) :=
  exi_108 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _)
    (square_corner_bounds_map_1 θ q' y)

private theorem combine_residue_coordinates_map (θ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α))) :
    extend_product_family θ q' y = square_corner_bounds_map θ Prod.snd (exi_108 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => combine_residue_families_1 a.1 a.2)
      (FiniteResidueWeights_1.combine_coordinates_pair_uniform q') y) := rfl

theorem SquareCornerBounds.square_corner_bounds_map_1 (θ : ℝ≥0) {y y' : Inv_100 w (∀ α, ZMod (q α))} {e : ℝ} (h : SquareCornerBounds y y' e) :
    SquareCornerBounds (prime_power_residue_family_condition.square_corner_bounds_map_1 θ q' y) (prime_power_residue_family_condition.square_corner_bounds_map_1 θ q' y') e := by
  have h1 : SquareCornerBounds (extend_product_family θ q' y) (extend_product_family θ q' y') e := by
    rw [combine_residue_coordinates_map, combine_residue_coordinates_map]
    exact SquareCornerBounds.square_corner_bounds_map θ Prod.snd (SquareCornerBounds.exi_108 _ h)
  exact SquareCornerBounds.global_bound_of_projective_image θ (SquareCornerBounds.square_corner_bounds_map θ Prod.fst (SquareCornerBounds.exists_annihilator_mod_principal 2 Prod.fst Prod.snd h1))

theorem residue_log_size_bound {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : Inv_100 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (square_corner_bounds_map_1 θ q' y) (R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + (20 + 4 * θ) * δ) := by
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

theorem analytic_matrix_bounds_map {θ : ℝ≥0} (hθ : θ ≤ 1) {y : Inv_100 w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : dist_le_of_observable_family_close y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    dist_le_of_observable_family_close (square_corner_bounds_map_1 θ q' y) S (Λ + 20) e := by
  have eva_108 : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [FiniteResidueWeights_1.card_pi_zmod, Real.log_prod (eva_108 q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [FiniteResidueWeights_1.card_pi_zmod, Real.log_prod (eva_108 q')]
    exact hq'
  have h1 : dist_le_of_observable_family_close (extend_product_family θ q' y) S (Λ + 2 * θ) e := by
    rw [combine_residue_coordinates_map]
    exact analytic_matrix_bounds_corner θ Prod.snd hc' (analytic_matrix_bounds_map_1 _ h)
  have h2 : dist_le_of_observable_family_close (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y)) S (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    analytic_bounds_projection 2 (analytic_matrix_bounds_corner 2 Prod.snd hc' (analytic_matrix_bounds_corner 2 Prod.fst hc h1))
  have h3 := analytic_bounds_projection θ (analytic_matrix_bounds_corner θ Prod.fst hc h2)
  refine analytic_matrix_bounds_mono h3 ?_ le_rfl
  have h_le_5931 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

theorem ultrascale_profile_estimate_1 : ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → modular_divisibility_data_condition_1 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, ResidueCellEstimate w sc (q α) (a α)) (h_arg_13010 : ∀ α, ResidueCellEstimate w sc (q α) fun m μ => min (a α m μ) θ)
      (h_arg_11793 : ∀ α, ResidueCellEstimate w sc (q' α) fun m μ => a α m μ - θ)
      (h_arg_8863 : ∀ α, ResidueCellEstimate w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, ResidueMomentBounds (ζ α)) → (∀ α, ResidueMomentBounds (h_arg_13010 α)) → (∀ α, ResidueMomentBounds (h_arg_11793 α)) → (∀ α, ResidueMomentBounds (h_arg_8863 α)) →
    ∀ (h_arg_10522 : ∀ α, ResidueCellEstimate w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (h_arg_3883 : ∀ α, ResidueCellEstimate w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (h_arg_11529 : ∀ α, ResidueCellEstimate w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, ResidueMomentBounds (h_arg_10522 α)) → (∀ α, ResidueMomentBounds (h_arg_3883 α)) → (∀ α, ResidueMomentBounds (h_arg_11529 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (a α)) ∧ Nonempty (w.InvariantPairApproximation sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.InvariantPairApproximation sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.InvariantPairApproximation sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    SquareCornerBounds (square_corner_bounds_map_1 θ q' (Inv_100.wei_100 fun α => (ζ α).toInv_100))
      (Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100))
      (rational_ultrascale_residue_scale sc * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ h_ne_zero_1249 h_le_5931 hT hσ ζ h_arg_13010 h_arg_11793 h_arg_8863 hζ h_loc_3135 h_loc_11328 h_arg_10171 h_arg_10522 h_arg_3883 h_arg_11529 h_arg_5955 h_arg_11413 h_arg_12076 hq hQ
    h_loc_21966 blo_104 h_loc_10177 Q₂ _ hQ₂ h_le_3885 h_arg_10065
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : (0 : ℝ) ≤ neg_mul_error_bound sc 3 := Real.rpow_nonneg adj_101 _
  have key := ModularAverages.uniform_residue_distance_bound_1 (w := w) θ (F := fun α => (ζ α).toInv_100) (G := fun α => (h_arg_13010 α).toInv_100)
    (H := fun α => (h_arg_11793 α).toInv_100) (e := fun _ => neg_mul_error_bound sc 3) (fun _ => he0)
    (fun α _ _ h_loc_11117 => ModularAverages.two_moduli_scale_comparison h_ne_zero_1249 h_le_5931 hT (hQ α) (h_loc_21966 α) (hq α) (blo_104 α).1.some (blo_104 α).2.1.some
      (blo_104 α).2.2.some (h_loc_10177 α).1.some (h_loc_10177 α).2.1.some (h_loc_10177 α).2.2.some (hQ₂ α) (h_le_3885 α) (h_arg_10065 α).some
      (hζ α) (h_loc_3135 α) (h_loc_11328 α) (h_arg_10171 α) (h_arg_5955 α) (h_arg_11413 α) (h_arg_12076 α) h_loc_11117)
  have hsq : √(∑ _α : σ, neg_mul_error_bound sc 3 ^ 2) = rational_ultrascale_residue_scale sc * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he0, rational_ultrascale_residue_scale, mul_comm]
  rw [← hsq]
  exact key

theorem ultrascale_weight_estimate {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : modular_divisibility_data_condition_1 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (h_ne_zero_1249 : (sc.T)⁻¹ ≤ θ) (hp : ∀ α m μ, p α m μ ≤ 1) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (h_mem_2319 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : Inv_100 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (p α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : ResidueCellEstimate w sc (q' α) (fun m μ => p α m μ - θ), ResidueMomentBounds ζ)
    (h : siegel_scale_bounds sc p y lo U δ) :
    siegel_scale_bounds sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ) (invariant_siegel_sum θ q' y) lo
      (U - 10 * Real.log sc.T) (δ + neg_mul_error_bound sc 4) := by
  exact ResidueMeasure_15.small_card_modulus_comparison hT hσ hU hθ h_ne_zero_1249 hq h_mem_2319 y hex h

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
