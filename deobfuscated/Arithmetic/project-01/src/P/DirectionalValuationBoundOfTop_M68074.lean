module
public import P.EquivariantVectorCovectorFamily_M40813
public import P.AlgebraicSizeBound_M97784
public import P.DedekindPropertyOfRadicalSupport_M84746
public import P.IntermediateFieldValuationCondition_M06009
public import P.AlgebraMapMemAdjoin_M25356

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_arithmetic_condition
open NumberField IsDedekindDomain Module
open scoped Nat

theorem directional_valuation_bound_of_top (h1 : dedekind_place_hypothesis) (h2 : dedekind_number_field_condition_9) (h3 : arithmetic_theta_condition)
    (h4 : dedekind_number_field_prime_condition) : dedekind_domain_arithmetic_condition := by
  intro hG hC
  unfold strict_power_series_frobenius_lift PowerSeriesFrobeniusLift
  intro L K _ _ _ _ g δ l w u hl h_loc_20566 h_loc_24801 halg hind hfin exists_weighted_homogeneous_monic_relation projective_residue_value_3
  obtain ⟨L', K', _, _, _, _, _, _, w', π, t, hcomp, h_loc_11385, uniformizer_ne_zero_1, h_loc_6046, h_loc_10076, ht, hgen⟩ :=
    h1 L K w δ ! (Nat.factorial_pos δ) halg
  obtain ⟨h_inj_21, h_loc_13710, h_le_2070⟩ := h4 L K L' K' g δ u hcomp hind hfin exists_weighted_homogeneous_monic_relation
  haveI := h_loc_13710
  obtain ⟨O, h_loc_5469, hres, hrank⟩ :=
    hG L' K' g (algebraMap K K' ∘ u) w' h_inj_21 (Algebra.IsAlgebraic.of_finite _ _)
  have com_102 := h2 L K L' K' g δ l w w' u π t O hl h_loc_20566 h_loc_24801 hfin exists_weighted_homogeneous_monic_relation hcomp h_loc_11385 uniformizer_ne_zero_1 h_loc_6046 h_loc_10076 ht hgen
    h_loc_5469 hres hrank
  have h_loc_23345 : O.valuation (l : K') < 1 := by
    have hw : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_loc_20566
    have hw' : w'.valuation L' (l : L') < 1 := by
      simpa using (h_loc_11385 (l : L)).2 hw
    have hmem : (l : K') ∈ O := by
      simpa using (hres (l : L')).2 hw'.le
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hmem) fun h1 => ?_
    have hlo_200 : (l : L') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    have hinv : algebraMap L' K' (l : L')⁻¹ ∈ O := by
      rw [map_inv₀, ← O.valuation_le_one_iff, map_inv₀, map_natCast, h1, inv_one]
    have h2 := (hres _).1 hinv
    rw [map_inv₀] at h2
    have h3 :=
      one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hlo_200, hw'⟩
    exact absurd h2 (not_le.2 h3)
  have hsep := h3 L' K' (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) O δ l hl h_loc_24801 h_loc_23345 h_loc_13710
    h_le_2070
  obtain ⟨O', h_loc_12522, h_loc_84⟩ := hC L' K' g w' O (algebraMap K K' ∘ u) h_inj_21 h_loc_13710 h_loc_5469 com_102 hsep
  refine projective_residue_value_3 L' K' w' hcomp h_loc_11385 ⟨0, O', fun _ => by simp, ?_⟩
  simp only [Pi.zero_apply, map_zero, sub_zero, Nat.cast_one, div_one]
  exact h_loc_84

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_arithmetic_condition

namespace w_arith.AbelianHeights_1.Neron_1

public theorem dedekind_arithmetic_condition_holds_3 : dedekind_domain_arithmetic_condition :=
  dedekind_domain_arithmetic_condition.directional_valuation_bound_of_top dedekind_domain_arithmetic_condition.height_one_prime_extension_2 dedekind_domain_arithmetic_condition.dedekind_valuation_extension dedekind_domain_arithmetic_condition.intermediate_field_valuation_condition_18
    dedekind_domain_arithmetic_condition.intermediate_field_integral_condition_holds

end w_arith.AbelianHeights_1.Neron_1
