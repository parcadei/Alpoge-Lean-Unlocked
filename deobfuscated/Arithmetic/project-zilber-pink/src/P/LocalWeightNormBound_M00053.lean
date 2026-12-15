module
public import P.LocalWeightEqNormMul_M66192
public import P.GeneratedSublatticeRestrictScalars_M38463

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace NumberFieldScalarExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem local_weight_norm_bound (hb : ∀ j, b j = (ω j : L)) (deg : SubspaceDegree A) (ℓ : Nat.Primes) (S : chart_linear_comp_eq_transition.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (Fin_101.eta_100 S) := by
  set N : ℕ := padicValInt ℓ (Algebra.norm ℤ a) with hN
  have hfin := chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a ha S
  have h_loc_15247 : ∀ S' : chart_linear_comp_eq_transition.W.M.Sub κ, chart_linear_comp_eq_transition.W.GeneratedSublattice S' →
      (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S').toReal = (N : ℝ) * Fin_101.eta_100 S' := by
    intro S' hS'
    rw [chart_linear_comp_eq_transition.local_weight_eq_norm_mul ω hb deg ℓ S' hS' a ha, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Fin_101.subspace_measure_nonneg_1 _)]
  have hlg : ∀ S' : chart_linear_comp_eq_transition.W.M.Sub κ, |Fin_101.eta_100 S - Fin_101.eta_100 S'| ≤ Con_101.is_term_conditional_prod S S' := by
    intro S'
    have h := Con_101.abs_val_sub_le_controlled_product S S'
    simpa only [Fin_101.val_eq_ratio_multiplier] using h
  have h_le_7275 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  set C : ℝ := (N : ℝ) * Fintype.card D + N + 1 with hC
  have h_lt_213 : 0 < C := by positivity
  have key : (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S).toReal = (N : ℝ) * Fin_101.eta_100 S := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨S', hS', hdist⟩ := chart_linear_comp_eq_transition.exists_linear_map_of_period_uniformization S (ε / C) (div_pos hε h_lt_213)
    have h1 := chart_linear_comp_eq_transition.local_weight_difference_bound ω hb ℓ a ha S S'
    have h2 := hlg S'
    have h3 := h_loc_15247 S' hS'
    have exists_normalized_moment_derivative : 0 ≤ Con_101.is_term_conditional_prod S S' := Con_101.controlled_product_nonneg_1 _ _
    have h_loc_18780 : C * Con_101.is_term_conditional_prod S S' ≤ ε := by
      have := (lt_div_iff₀ h_lt_213).1 hdist
      nlinarith
    rw [Real.dist_eq]
    have h4 : |(N : ℝ) * Fin_101.eta_100 S' - (N : ℝ) * Fin_101.eta_100 S| ≤ (N : ℝ) * Con_101.is_term_conditional_prod S S' := by
      rw [← mul_sub, abs_mul, abs_of_nonneg h_le_7275, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h2 h_le_7275
    calc |(chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S).toReal - (N : ℝ) * Fin_101.eta_100 S|
        = |((chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S).toReal - (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S').toReal) +
            ((N : ℝ) * Fin_101.eta_100 S' - (N : ℝ) * Fin_101.eta_100 S)| := by rw [h3]; ring_nf
      _ ≤ |(chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S).toReal - (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S').toReal| +
            |(N : ℝ) * Fin_101.eta_100 S' - (N : ℝ) * Fin_101.eta_100 S| := abs_add_le _ _
      _ ≤ (N : ℝ) * Fintype.card D * Con_101.is_term_conditional_prod S S' + (N : ℝ) * Con_101.is_term_conditional_prod S S' := add_le_add h1 h4
      _ ≤ C * Con_101.is_term_conditional_prod S S' := by rw [hC]; nlinarith
      _ ≤ ε := h_loc_18780
  rw [← ENNReal.ofReal_toReal hfin, key, ENNReal.ofReal_mul h_le_7275, ENNReal.ofReal_natCast]

end NumberFieldScalarExtension

end com_125.Field
