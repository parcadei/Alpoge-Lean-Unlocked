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
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
theorem nonnegative_division_coercion (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
theorem hom_smul_indicator (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]

namespace ZeroPreservingLipschitz
variable (h : ZeroPreservingLipschitz k f)
include h
theorem continuous_of_power_perturbation_bound : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.exists_eval_growth_lipschitz ω ω').continuous
theorem eq_zero_of_eventually_val_zero (h0 : γ μ = 0) : hom f γ μ = 0 := by simp [hom, h0, h.zero]
theorem hom_pointwise_lipschitz (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [coe_hom_of_nonneg hμ.le, coe_hom_of_nonneg hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.exists_eval_growth_lipschitz _ _) hμ.le).trans_eq ?_
  rw [nonnegative_division_coercion hμ.le, nonnegative_division_coercion hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
theorem measurable_bounded_hom (hγ : measurable_bounded_on_fundamental_interval p γ) : measurable_bounded_on_fundamental_interval p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.continuous_of_power_perturbation_bound.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have exists_eval_growth_lipschitz := h.hom_pointwise_lipschitz (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.eq_zero_of_eventually_val_zero (γ := 0) rfl] at exists_eval_growth_lipschitz
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at exists_eval_growth_lipschitz
  exact (NNReal.coe_le_coe.1 exists_eval_growth_lipschitz).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
theorem hom_add_1 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
theorem hom_indicator (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]
end ZeroPreservingLipschitz

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))
def exists_valuation_adapted_coordinates (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - projective_set_weight N ω) / 2
open Classical in
def field_tower_derivation_property_of_uniformity (ω : ℝ≥0) : ℝ≥0 := if exists_scaled_comparison_maps N ω s = t then projective_set_weight N ω else 0

theorem projective_weight_le_card_mul (ω : ℝ≥0) : projective_set_weight N ω ≤ N.card * ω := by simpa using projective_weight_sum_le_sum_1 N fun _ => ω
theorem projective_set_weight_zero : projective_set_weight N 0 = 0 := by simpa using projective_weight_le_card_mul N 0
theorem projective_weight_lipschitz (ω ω' : ℝ≥0) : |(projective_set_weight N ω : ℝ) - projective_set_weight N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using abs_weight_sum_sub_le N (fun _ => ω) fun _ => ω'
theorem adapted_coordinate_formula (ω : ℝ≥0) : (exists_valuation_adapted_coordinates N ω : ℝ) = (N.card * ω - projective_set_weight N ω) / 2 := by
  simp [exists_valuation_adapted_coordinates, NNReal.coe_sub (projective_weight_le_card_mul N ω)]
theorem adapted_coordinates_spec : ZeroPreservingLipschitz N.card (exists_valuation_adapted_coordinates N) where
  zero := by simp [exists_valuation_adapted_coordinates]
  exists_eval_growth_lipschitz ω ω' := by
    have h₁ := abs_le.1 (projective_weight_lipschitz N ω ω')
    have h₂ : |N.card * ((ω : ℝ) - ω')| = N.card * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [adapted_coordinate_formula, adapted_coordinate_formula, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
theorem weight_le_card_mul_dist {ω ω' : ℝ≥0} (h : exists_scaled_comparison_maps N ω s ≠ exists_scaled_comparison_maps N ω' s) : (projective_set_weight N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have exists_eval_growth_lipschitz := (abs_le.1 (projective_weight_lipschitz N ω ω')).2
  rcases weight_sum_bound_of_distinct_points N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [projective_set_weight, e]; positivity
    · rwa [show projective_set_weight N ω' = 0 from e, NNReal.coe_zero, sub_zero] at exists_eval_growth_lipschitz
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
theorem two_torsion_cardinality_spec : ZeroPreservingLipschitz N.card (field_tower_derivation_property_of_uniformity N s t) where
  zero := by simp [field_tower_derivation_property_of_uniformity, projective_set_weight_zero]
  exists_eval_growth_lipschitz ω ω' := by
    unfold field_tower_derivation_property_of_uniformity
    split_ifs with h h' h'
    · exact projective_weight_lipschitz N ω ω'
    · simpa using weight_le_card_mul_dist N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using weight_le_card_mul_dist N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
theorem scaled_comparison_of_nonzero_coefficient (h : hom (field_tower_derivation_property_of_uniformity N s t) γ μ ≠ 0) : γ μ ≠ 0 ∧ exists_scaled_comparison_maps N (γ μ / μ.toNNReal) s = t :=
  ⟨fun e => h ((two_torsion_cardinality_spec N s t).eq_zero_of_eventually_val_zero e), by_contra fun e => h (by simp [hom, field_tower_derivation_property_of_uniformity, e])⟩
theorem torsion_indicator_vanishes_elsewhere {ω : ℝ≥0} (h : 0 < projective_set_weight N ω → exists_scaled_comparison_maps N ω s = t) :
    field_tower_derivation_property_of_uniformity N s t ω = projective_set_weight N ω ∧ ∀ u, u ≠ t → field_tower_derivation_property_of_uniformity N s u ω = 0 := by
  rcases eq_zero_or_pos (projective_set_weight N ω) with e | e
  · simp [field_tower_derivation_property_of_uniformity, e]
  · exact ⟨by simp [field_tower_derivation_property_of_uniformity, h e], fun u hu => by simp [field_tower_derivation_property_of_uniformity, h e, hu.symm]⟩

theorem hom_torsion_relation (hμ : 1 ≤ μ) (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (exists_valuation_adapted_coordinates N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (field_tower_derivation_property_of_uniformity N s u) γ μ = 0) ∧
      hom (exists_valuation_adapted_coordinates N) γ μ + hom (field_tower_derivation_property_of_uniformity N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(adapted_coordinates_spec N).eq_zero_of_eventually_val_zero h, (two_torsion_cardinality_spec N s _).eq_zero_of_eventually_val_zero h, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := projective_weight_estimate N (γ μ / μ.toNNReal) (by rw [nonnegative_division_coercion pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, nonnegative_division_coercion pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := torsion_indicator_vanishes_elsewhere N s s fun e => congrFun (r.2 e) s
  have b : hom (exists_valuation_adapted_coordinates N) γ μ = μ.toNNReal := by
    have : exists_valuation_adapted_coordinates N (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [adapted_coordinate_formula, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, coe_hom_of_nonneg pos.le, g.1, r.1, nonnegative_division_coercion pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

section Three
variable (hp : 7 ≤ p)
include hp
theorem cast_ne_of_lt_seven {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
theorem card_residue_set_eq_three : (projective_residues p).card = 3 := by
  rw [projective_residues, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast cast_ne_of_lt_seven hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast cast_ne_of_lt_seven hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast cast_ne_of_lt_seven hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
theorem six_ne_two : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun e =>
  cast_ne_of_lt_seven hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
theorem projective_two_torsion_criterion (ω : ℝ≥0) :
    field_tower_derivation_property_of_uniformity (projective_residues p) (6 : ZMod p) (6 : ZMod p) ω + field_tower_derivation_property_of_uniformity (projective_residues p) (6 : ZMod p) (2 : ZMod p) ω = projective_set_weight (projective_residues p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) → field_tower_derivation_property_of_uniformity (projective_residues p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (projective_set_weight (projective_residues p) ω) with e | e
  · simp [field_tower_derivation_property_of_uniformity, e]
  rcases projective_image_cases ω hp e with h | h
  · have g := torsion_indicator_vanishes_elsewhere _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (six_ne_two hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := torsion_indicator_vanishes_elsewhere _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (six_ne_two hp), zero_add], fun u _ hu => g.2 u hu⟩
theorem weight_sequence_bounds {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (projective_set_weight (projective_residues p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ exists_scaled_comparison_maps (projective_residues p) ω s = s := by
  have card := card_residue_set_eq_three hp
  rcases le_total ω 1 with h | h
  · have r := projective_weight_estimate (projective_residues p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h' : (ω : ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := projection_formula_and_identity (projective_residues p) ω card h (by exact_mod_cast h₂.le)
    have h' : (1 : ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
theorem projective_weight_le_three_fifths {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p) (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    5 * (projective_set_weight (projective_residues p) ω : ℝ) ≤ 3 * ω := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine mod_cast projective_set_weight_upper_bound (projective_residues p) ω (card_residue_set_eq_three hp) fun i hi' => ?_
  rcases lt_trichotomy i 0 with neg | rfl | pos
  · have : (p : ℝ) ^ (i + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hp1 (by omega)
    rw [zpow_add_one₀ (by positivity)] at this
    nlinarith [hi'.2]
  · simp only [zpow_zero, mul_one] at hi'
    exact h hi'
  · have : (p : ℝ) ^ (1 : ℤ) ≤ p ^ i := zpow_le_zpow_right₀ hp1 pos
    rw [zpow_one] at this
    linarith [hi'.1]
end Three

end Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
