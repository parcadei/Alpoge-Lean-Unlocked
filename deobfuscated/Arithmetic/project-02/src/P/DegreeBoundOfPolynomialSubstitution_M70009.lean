import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem projection_condition_of_ne_zero {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}
    {B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ} (hI : SymmetricIntersectionLaws L t x B) {ι : Type} [Fintype ι] {s : ι → K} (hs : s ≠ 0) :
    bilinear_form_condition L Ω B (exists_multiple_of_eigenvalue_mem s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  rw [exists_multiple_of_eigenvalue_mem, dif_pos ⟨s i, by simp, hi⟩]
  exact hI.valued_matrix_criterion_1 _

theorem degree_bound_of_polynomial_substitution : shifted_hom_congruence_condition := by
  intro k transcendence_basis_specialization_step admissible_polynomial_family_estimate matrix_transform_bound_mono_1 m768693 hT hG hN hF hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h B z hI hn hst
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.valuation_group_data ha0
  obtain ⟨commuting_matrix_polynomial_relation, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := matrix_transform_bound_mono_1 L Ω K t x hb hK _ _ G e commuting_matrix_polynomial_relation
  obtain ⟨M', hM'⟩ := matrix_transform_bound_mono_1 L Ω K t x hb hK _ _ G e' commuting_matrix_polynomial_relation
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h B z hI hn ε e M hε he hM
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h B z hI hn 1 e' M' (by simp) lie_bracket_eq_zero_of_ne hM'
  have s1 := (hT L Ω t hb _ ν h.valuation_group_data ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.valuation_group_data 1 (by simp)).2.1
  set δ := weighted_subspace_height ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : bilinear_form_condition L Ω B (exi_113 K t) := projection_condition_of_ne_zero hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have galois_double_theta_translate := hn.galois_double_theta_translate
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have tan_101 : (0 : ℝ) < q := hδ.trans_lt tangent_size_one_of_height_axioms
  have ev : ∀ N, B (CompatibleTorsionAction + q • exi_113 K t) N = B CompatibleTorsionAction N + q * B (exi_113 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (CompatibleTorsionAction + q • exi_113 K t) (CompatibleTorsionAction + q • exi_113 K t) = B CompatibleTorsionAction CompatibleTorsionAction + 2 * q * B (exi_113 K t) CompatibleTorsionAction := by
    rw [ev, hI.symm CompatibleTorsionAction, hI.symm (exi_113 K t) (_ + _), ev, ev, hn.admissible_weight_valuation_bound_1, hI.symm CompatibleTorsionAction (exi_113 K t)]
    ring
  have Hc : B (CompatibleTorsionAction + q • exi_113 K t) (∑ i, (M i - D)) = B CompatibleTorsionAction CompatibleTorsionAction + (q + δ) * B (exi_113 K t) CompatibleTorsionAction := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (projection_eq_of_bracket_eq_zero i).1, (projection_eq_of_bracket_eq_zero i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B CompatibleTorsionAction CompatibleTorsionAction + 2 * q * B (exi_113 K t) CompatibleTorsionAction := by positivity
  have key := m768693 L Ω K t x hb hK B hI _ _ G e e' M M' D (CompatibleTorsionAction + q • exi_113 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h)
  · rw [HH, Hc] at key
    have shifted_commutator_sandwich_eq_zero : (B CompatibleTorsionAction CompatibleTorsionAction + (q + δ) * B (exi_113 K t) CompatibleTorsionAction) ^ 2 ≤ (B CompatibleTorsionAction CompatibleTorsionAction + 2 * q * B (exi_113 K t) CompatibleTorsionAction) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have mul_106 := transpose_mul_form_eq_form_mul a hg ha
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 3 * ∑ i, B (M i - D) (M i - D) ≤ B CompatibleTorsionAction CompatibleTorsionAction + 2 * q * B (exi_113 K t) CompatibleTorsionAction :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have scaled_product_le_scaled_sq := mul_lt_mul_of_pos_right rat_norm_inv_two_le_one fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at scaled_product_le_scaled_sq
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [bracket_quadratic_form_le, definable_formula_exists_arrays]
      positivity
    · rw [(eva_104 i).1, (eva_104 i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.torsion_action_independence N hN') (mul_nonneg tan_101.le (hf N hN'))

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
