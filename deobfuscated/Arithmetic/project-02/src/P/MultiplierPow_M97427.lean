import P.AdmissibleSubobjectAction_M14858
import P.ResidueCongrMul_M50120
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

namespace ValuationSubmodule_2

theorem multiplier_pow (x : ℝ≥0) (m : ℤ) : eta_100 (x ^ m) = m * eta_100 x := by
  simp [eta_100, NNReal.coe_zpow, Real.log_zpow]

end ValuationSubmodule_2

theorem modular_independence_valued_span : modular_linear_combination_bound := by
  intro hC hA hB L Ω F _ _ _ _ _ _ t hb hg C b r hr
  obtain ⟨h_loc_22780, -, ⟨r', e, hlo_136, hli, hinv, log_height_rat_cast_le_1, -⟩, -, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.field_algebra_condition_18 Ω F _
  have exists_weighted_homogeneous_monic_relation : ((2 : ℤ) • C.X.K + 0 : CartierDivisor Ω F).finrank_adjoin_le_card_of_galois_labels = 4 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 4 := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2 Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r := by
    have h1 := hC.field_algebra_condition_16 Ω F ((2 : ℤ) • C.X.K + 0) (by rw [exists_weighted_homogeneous_monic_relation]; omega)
    rw [exists_weighted_homogeneous_monic_relation] at h1
    show finrank Ω (galois_double_theta_translate Ω ((2 : ℤ) • C.X.K + 0)) = r
    omega
  have hr' : r' = r := by
    rw [← hdim, ← hlo_136, finrank_span_eq_card hli, Fintype.card_fin]
  subst hr'
  obtain ⟨g, c, h_loc_11898, hon⟩ := (hA.degree L Ω t hb F F F).exists_supported_symplectic_reduction C.N (C.ν 2) r' e b hli log_height_rat_cast_le_1
    (by rw [hlo_136]; exact h_loc_22780.1 b)
  obtain ⟨hu, ⟨w, h_le_5601, h_loc_20566⟩, -⟩ := (hA.mean L Ω t hb).eventually_norm_sub_fderiv_le_second_variable C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, ratio_multiplier_zero] at h_loc_20566; linarith
  have h_loc_4937 : ∀ k, e k ∈ C.X.R 2 0 := fun k => hlo_136 ▸ Submodule.subset_span ⟨k, rfl⟩
  set S : Fin r' → F := fun i => ∑ k, g i k • e k with hS
  have h_mem_1565 : ∀ i, S i ∈ C.X.R 2 0 := fun i =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h_loc_4937 k)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := hon.apply i
    rw [h, zero_smul, hon.map_zero_1] at h1
    exact zero_ne_one h1
  set n : Fin r' → ℤ := fun i => ⌊eta_100 (b.1 (c i)) / b.exists_adjoin_coeffs_of_valuation_cover C.N⌋ with hn
  have hcs : ∀ i, (c i * w ^ (-n i)) • (w ^ n i • S i) = c i • S i := fun i => by
    rw [smul_smul, mul_assoc, ← zpow_add₀ hw0, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨fun i => (w ^ n i) • S i, fun i => c i * w ^ (-n i), ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (h_mem_1565 i)
    · have h_linIndep_78 := hon.integral_extension_map
      have hle : Submodule.span Ω (Set.range fun i => c i • S i) ≤ C.X.R 2 0 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (h_mem_1565 i)
      have heq := Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card h_linIndep_78, Fintype.card_fin, hdim])
      rw [← heq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show c i • S i ∈ _
      rw [← hcs i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro γ i
    have hfix : ∀ a ∈ C.N.1, γ a = a := fun a ha => γ.commutes ⟨a, ha⟩
    have h_le_6177 : ∀ (a : Ω) (f : F), C.ρ γ (a • f) = γ a • C.ρ γ f := fun a f => by
      rw [Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, ← Algebra.smul_def]
    show C.ρ γ (w ^ n i • ∑ k, g i k • e k) = w ^ n i • ∑ k, g i k • e k
    rw [h_le_6177, map_zpow₀, hfix w h_le_5601, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h_le_6177, hfix _ (h_loc_11898 i k), hinv γ k]
  · have h3 : (fun i => (c i * w ^ (-n i)) • (w ^ n i • S i)) = fun i => c i • S i := funext hcs
    rw [h3]; exact hon
  · intro i
    have hbc : b.1 (c i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hc0 i)
    have hbw : b.1 w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
    rw [map_mul, map_zpow₀, val_131 hbc (zpow_ne_zero _ hbw), ValuationSubmodule_2.multiplier_pow, h_loc_20566]
    have h1 := Int.floor_le (eta_100 (b.1 (c i)) / b.exists_adjoin_coeffs_of_valuation_cover C.N)
    have h2 := Int.lt_floor_add_one (eta_100 (b.1 (c i)) / b.exists_adjoin_coeffs_of_valuation_cover C.N)
    rw [le_div_iff₀ hu] at h1
    rw [div_lt_iff₀ hu] at h2
    simp only [hn]
    push_cast
    constructor <;> nlinarith

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
