module

public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)

structure ZeroPreservingLipschitz (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  exists_eval_growth_lipschitz : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}

theorem coe_hom_of_nonneg (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  simp [hom, Real.coe_toNNReal _ hμ]

theorem nonnegative_division_coercion (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal _ hμ]

theorem hom_smul_indicator (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I <;> rcases eq_or_ne μ.toNNReal 0 with h | h <;>
    simp [hom, hI, h, h0, mul_div_cancel_right₀, mul_comm]

namespace ZeroPreservingLipschitz

variable (h : ZeroPreservingLipschitz k f)

include h

theorem continuous_of_power_perturbation_bound : Continuous f := (LipschitzWith.of_dist_le_mul fun ω ω' => by
    simpa only [NNReal.dist_eq] using h.exists_eval_growth_lipschitz ω ω').continuous

theorem eq_zero_of_eventually_val_zero (h0 : γ μ = 0) : hom f γ μ = 0 := by
  simp [hom, h0, h.zero]

theorem hom_pointwise_lipschitz (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [coe_hom_of_nonneg hμ.le, coe_hom_of_nonneg hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  have := h.exists_eval_growth_lipschitz (γ μ / μ.toNNReal) (γ' μ / μ.toNNReal)
  rw [nonnegative_division_coercion hμ.le, nonnegative_division_coercion hμ.le, ← sub_div, abs_div, abs_of_pos hμ] at this
  exact (mul_le_mul_of_nonneg_left this hμ.le).trans_eq (by field_simp)

private theorem norm_integral_kernel_le (γ : ℝ → ℝ≥0) (μ : ℝ) : hom f γ μ ≤ k * γ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hom, Real.toNNReal_of_nonpos hμ]
  simpa [h.eq_zero_of_eventually_val_zero (γ := 0) rfl, ← NNReal.coe_le_coe] using h.hom_pointwise_lipschitz (γ' := 0) hμ

omit [Fact p.Prime] in
theorem measurable_bounded_hom (hγ : measurable_bounded_on_fundamental_interval p γ) : measurable_bounded_on_fundamental_interval p (hom f γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨measurable_real_toNNReal.mul
    (h.continuous_of_power_perturbation_bound.measurable.comp (hγ.1.div measurable_real_toNNReal)), k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (norm_integral_kernel_le h γ μ).trans (by gcongr; exact hC ⟨μ, hμ, rfl⟩)

theorem hom_add_1 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.mp (h0 μ) with h0 | h0 <;> simp [hom, h0, h.zero]

theorem hom_indicator (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]

end ZeroPreservingLipschitz

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))

def exists_valuation_adapted_coordinates (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - projective_set_weight N ω) / 2

open Classical in
def field_tower_derivation_property_of_uniformity (ω : ℝ≥0) : ℝ≥0 := if exists_scaled_comparison_maps N ω s = t then projective_set_weight N ω else 0

theorem projective_weight_le_card_mul (ω : ℝ≥0) : projective_set_weight N ω ≤ N.card * ω := by
  simpa using projective_weight_sum_le_sum_1 N (fun _ => ω)

theorem projective_set_weight_zero : projective_set_weight N 0 = 0 := nonpos_iff_eq_zero.mp (by simpa using projective_weight_le_card_mul N 0)

theorem projective_weight_lipschitz (ω ω' : ℝ≥0) : |(projective_set_weight N ω : ℝ) - projective_set_weight N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using abs_weight_sum_sub_le N (fun _ => ω) (fun _ => ω')

theorem adapted_coordinate_formula (ω : ℝ≥0) : (exists_valuation_adapted_coordinates N ω : ℝ) = (N.card * ω - projective_set_weight N ω) / 2 := by
  rw [exists_valuation_adapted_coordinates, NNReal.coe_div, NNReal.coe_sub (projective_weight_le_card_mul N ω)]; push_cast; ring

theorem adapted_coordinates_spec : ZeroPreservingLipschitz N.card (exists_valuation_adapted_coordinates N) := by
  refine ⟨by rw [← NNReal.coe_eq_zero, adapted_coordinate_formula, projective_set_weight_zero]; simp, fun ω ω' => ?_⟩
  rw [adapted_coordinate_formula, adapted_coordinate_formula, NNReal.coe_natCast, abs_le]
  have hl := abs_le.mp (projective_weight_lipschitz N ω ω')
  have hc : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  constructor <;> nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_left (le_abs_self ((ω : ℝ) - ω')) hc,
    mul_le_mul_of_nonneg_left (neg_abs_le ((ω : ℝ) - ω')) hc]

theorem weight_le_card_mul_dist {ω ω' : ℝ≥0} (h : exists_scaled_comparison_maps N ω s ≠ exists_scaled_comparison_maps N ω' s) :
    (projective_set_weight N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have hl := abs_le.mp (projective_weight_lipschitz N ω ω')
  rcases weight_sum_bound_of_distinct_points N _ _ (fun e => h (congrFun e s)) with h0 | h0
  · rcases min_eq_iff.mp h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [show projective_set_weight N ω = 0 from h0, NNReal.coe_zero]; positivity
    · rw [show projective_set_weight N ω' = 0 from h0, NNReal.coe_zero] at hl; linarith [hl.2]
  · simp only [Finset.sum_const, nsmul_eq_mul] at h0
    change (projective_set_weight N ω : ℝ) + projective_set_weight N ω' ≤ _ at h0
    linarith [(projective_set_weight N ω').coe_nonneg]

theorem two_torsion_cardinality_spec : ZeroPreservingLipschitz N.card (field_tower_derivation_property_of_uniformity N s t) := by
  refine ⟨by simp [field_tower_derivation_property_of_uniformity, projective_set_weight_zero], fun ω ω' => ?_⟩
  rw [NNReal.coe_natCast]
  unfold field_tower_derivation_property_of_uniformity
  split_ifs with h h' h'
  · exact projective_weight_lipschitz N ω ω'
  · simpa using weight_le_card_mul_dist N s (h ▸ Ne.symm h')
  · simpa [abs_sub_comm] using weight_le_card_mul_dist N s (ω := ω') (ω' := ω) (h' ▸ Ne.symm h)
  · simp; positivity

theorem scaled_comparison_of_nonzero_coefficient (h : hom (field_tower_derivation_property_of_uniformity N s t) γ μ ≠ 0) :
    γ μ ≠ 0 ∧ exists_scaled_comparison_maps N (γ μ / μ.toNNReal) s = t := by
  unfold hom field_tower_derivation_property_of_uniformity at h
  exact ⟨fun h0 => h (by simp [h0, projective_set_weight_zero]), by_contra fun ht => h (by simp [ht])⟩

theorem torsion_indicator_vanishes_elsewhere {ω : ℝ≥0} (h : 0 < projective_set_weight N ω → exists_scaled_comparison_maps N ω s = t) :
    field_tower_derivation_property_of_uniformity N s t ω = projective_set_weight N ω ∧ ∀ u, u ≠ t → field_tower_derivation_property_of_uniformity N s u ω = 0 := by
  rcases eq_zero_or_pos (projective_set_weight N ω) with h0 | hpos
  · simp [field_tower_derivation_property_of_uniformity, h0]
  · exact ⟨by simp [field_tower_derivation_property_of_uniformity, h hpos], fun u hu => by simp [field_tower_derivation_property_of_uniformity, h hpos, hu.symm]⟩

theorem hom_torsion_relation (hμ : 1 ≤ μ)
    (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (exists_valuation_adapted_coordinates N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (field_tower_derivation_property_of_uniformity N s u) γ μ = 0) ∧
      hom (exists_valuation_adapted_coordinates N) γ μ + hom (field_tower_derivation_property_of_uniformity N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  rcases h with h0 | ⟨h1, h2⟩
  · simp [h0, hom, exists_valuation_adapted_coordinates, field_tower_derivation_property_of_uniformity, projective_set_weight_zero]
  set ω := γ μ / μ.toNNReal with hω
  have h_loc_13889 : (ω : ℝ) = γ μ / μ := nonnegative_division_coercion hμ0 _
  have hμp : (0 : ℝ) < μ := by linarith
  obtain ⟨hd, hφ⟩ := projective_weight_estimate N ω
    (by rw [h_loc_13889, mul_div_assoc', le_div_iff₀ hμp]; linarith)
    (by rw [← NNReal.coe_le_coe, h_loc_13889, NNReal.coe_one, div_le_one hμp]; exact h2)
  obtain ⟨hgs, hgu⟩ := torsion_indicator_vanishes_elsewhere N s s (ω := ω) fun hp => congrFun (hφ hp) s
  have hγ : γ μ ≠ 0 := fun h0 => by rw [h0, NNReal.coe_zero, mul_zero] at h1; linarith
  have hB : (hom (exists_valuation_adapted_coordinates N) γ μ : ℝ) = μ := by rw [coe_hom_of_nonneg hμ0, ← hω, adapted_coordinate_formula, hd]; ring
  refine ⟨NNReal.coe_injective (by simp [hγ, hB, Real.coe_toNNReal _ hμ0]),
    fun u hu => by simp [hom, ← hω, hgu u hu], ?_⟩
  have hle : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hμ0]; push_cast; linarith
  apply NNReal.coe_injective
  rw [NNReal.coe_add, hB, coe_hom_of_nonneg hμ0, ← hω, hgs, hd, NNReal.coe_sub hle,
    Real.coe_toNNReal _ hμ0, h_loc_13889]
  push_cast
  field_simp
  ring

section Three

variable (hp : 7 ≤ p)

include hp

theorem cast_ne_of_lt_seven {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem card_residue_set_eq_three : (projective_residues p).card = 3 := by
  have h (a b : ℕ) (hab : a ≠ b := by decide) (ha : a < 7 := by decide) (hb : b < 7 := by decide) :
      (a : ZMod p) ≠ b := cast_ne_of_lt_seven hp hab ha hb
  rw [projective_residues, Finset.card_map]
  exact Finset.card_eq_three.mpr
    ⟨0, 2, 3, by simpa using h 0 2, by simpa using h 0 3, by simpa using h 2 3, rfl⟩

theorem six_ne_two : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun h =>
  cast_ne_of_lt_seven hp (a := 6) (b := 2) (by decide) (by decide) (by decide)
    (by exact_mod_cast OnePoint.coe_injective h)

theorem projective_two_torsion_criterion (ω : ℝ≥0) :
    field_tower_derivation_property_of_uniformity (projective_residues p) (6 : ZMod p) (6 : ZMod p) ω + field_tower_derivation_property_of_uniformity (projective_residues p) (6 : ZMod p) (2 : ZMod p) ω =
            projective_set_weight (projective_residues p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) →
        field_tower_derivation_property_of_uniformity (projective_residues p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (projective_set_weight (projective_residues p) ω) with h0 | hpos
  · simp [field_tower_derivation_property_of_uniformity, h0]
  rcases projective_image_cases ω hp hpos with abv_100 | h2
  · obtain ⟨ht, hu⟩ := torsion_indicator_vanishes_elsewhere _ _ _ fun _ => abv_100
    exact ⟨by rw [ht, hu _ (Ne.symm (six_ne_two hp)), add_zero], fun u h_loc_23024 _ => hu u h_loc_23024⟩
  · obtain ⟨ht, hu⟩ := torsion_indicator_vanishes_elsewhere _ _ _ fun _ => h2
    exact ⟨by rw [ht, hu _ (six_ne_two hp), zero_add], fun u _ hu2 => hu u hu2⟩

theorem weight_sequence_bounds {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (projective_set_weight (projective_residues p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ exists_scaled_comparison_maps (projective_residues p) ω s = s := by
  have hc := card_residue_set_eq_three hp
  rcases le_total ω 1 with hω | hω
  · obtain ⟨hd, hφ⟩ := projective_weight_estimate (projective_residues p) ω (by rw [hc]; push_cast; linarith) hω
    norm_num [hc] at hd
    have h_loc_10146 : (ω : ℝ) ≤ 1 := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_left (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩
  · obtain ⟨hd, hφ⟩ := projection_formula_and_identity (projective_residues p) ω hc hω
      (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    have h_loc_10146 : (1 : ℝ) ≤ ω := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_right (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩

theorem projective_weight_le_three_fifths {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p)
    (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) : 5 * (projective_set_weight (projective_residues p) ω : ℝ) ≤ 3 * ω := by
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ p := by norm_cast; omega
  have key := projective_set_weight_upper_bound (projective_residues p) ω (card_residue_set_eq_three hp) fun i ⟨hi1, norm_inv_two_mul_i_le_one⟩ => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hle : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ tangent_size_one_of_height_axioms (by omega)
      rw [zpow_neg_one] at hle
      have : (p : ℝ)⁻¹ * (p * ω) = ω := by field_simp
      nlinarith [inv_pos.mpr (zero_lt_one.trans_le tangent_size_one_of_height_axioms)]
    · exact h (by simpa using And.intro hi1 norm_inv_two_mul_i_le_one)
    · have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ tangent_size_one_of_height_axioms (by omega)
      rw [zpow_one] at hle
      linarith
  exact_mod_cast key

end Three

end Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
