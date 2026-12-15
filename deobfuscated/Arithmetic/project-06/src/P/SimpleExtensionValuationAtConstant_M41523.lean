module
public import P.TraceResidueDifference_M31688

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem adjoin_simple_gen_eq_top (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private theorem simple_extension_valuation_at_constant {x : F} (hx : valuation_tuple_condition k x) (c : k) (b : PadicComplexValuation k k⟮x⟯) :
    letI := lie_word_functional_of_finite_extension (k := k) hx;
    -1 ≤ b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.valuation_pow_degree_le_of_total_degree_le (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ≤ 1 := by
  classical
  let := lie_word_functional_of_finite_extension (k := k) hx
  obtain ⟨e, -, he⟩ := exists_generator_ratio_family (adjoin_simple_gen_eq_top (k := k) x)
  rw [← local_order_eq_valuation_exponent, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable {x : F} (hx : valuation_tuple_condition k x)
include hx

theorem adjoin_element_property (h : F) :
    letI := lie_word_functional_of_finite_extension (k := k) hx
    haveI : Nonempty (PadicComplexValuation k k⟮x⟯) := inferInstance
    ∀ b : PadicComplexValuation k k⟮x⟯, ∑ᶠ (Q : PadicComplexValuation k F) (_ : (adjoin_differential_lie_comparison x).exists_residue_specialization Q = b), exists_surjective_residue_map_1 k x Q h =
      exists_surjective_residue_map_1 k (IntermediateField.AdjoinSimple.gen k x) b (Algebra.trace k⟮x⟯ F h) := by
  let := lie_word_functional_of_finite_extension (k := k) hx
  intro b
  have hg := valuation_condition_gen hx
  set ξ := AdjoinSimple.gen k x with h_arg_10529
  have h_loc_8239 : (ξ : F) = x := AdjoinSimple.coe_gen k x
  have h_ne_zero_246 : ξ ≠ 0 := fun e => hx.1 (by
    rw [← h_loc_8239, e, ZeroMemClass.coe_zero]
    exact isAlgebraic_zero)
  rcases le_or_gt (b.1 ξ) 1 with hle | hlt
  ·
    set w := ξ - algebraMap k k⟮x⟯ (b.ev ξ) with hw
    have eva_108 : w ≠ 0 := fun e => hg.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    have hb1 : b.valuation_pow_degree_le_of_total_degree_le w = 1 :=
      le_antisymm (simple_extension_valuation_at_constant hx _ b).2 ((b.valuation_factor_pos_of_finite eva_108).2 (b.from_spec_eval_of_is_affine_open hle))
    have hwK : valuation_tuple_condition k w := (parameter_iff_derivation_ne_zero hg).2 (by
      rw [hw, map_sub, rat_func_derivation_self_1 hg, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have h_loc_10507 : (w : F) = x - algebraMap k F (b.ev ξ) := by
      rw [hw, AddSubgroupClass.coe_sub, h_loc_8239]
      rfl
    have h_loc_15996 : valuation_tuple_condition k (w : F) := (parameter_iff_derivation_ne_zero hx).2 (by
      rw [h_loc_10507, map_sub, rat_func_derivation_self_1 hx, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have transform_generated_degree : rat_func_derivation k w ξ = 1 := by
      rw [← rat_func_derivation_self_1 hwK, hw, map_sub (rat_func_derivation k (ξ - _)) ξ, Derivation.map_algebraMap, sub_zero]
    have pri_104 : rat_func_derivation k (w : F) x = 1 := by
      rw [← rat_func_derivation_self_1 h_loc_15996, h_loc_10507, map_sub (rat_func_derivation k (x - _)) x, Derivation.map_algebraMap,
        sub_zero]
    rw [residue_change_of_variable hwK hg, transform_generated_degree, mul_one,
      ← finsum_residues_eq_residue_trace hx w hwK h_loc_15996 b hb1 h]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [residue_change_of_variable h_loc_15996 hx, pri_104, mul_one]
  ·
    have hi : valuation_tuple_condition k ξ⁻¹ := (parameter_iff_derivation_ne_zero hg).2 (by
      rw [Derivation.leibniz_inv, rat_func_derivation_self_1 hg, smul_eq_mul, mul_one, neg_ne_zero]
      exact pow_ne_zero _ (inv_ne_zero h_ne_zero_246))
    have hx0 : x ≠ 0 := fun e => h_ne_zero_246 (Subtype.ext (h_loc_8239.trans e))
    have h_loc_24406 : valuation_tuple_condition k (ξ⁻¹ : k⟮x⟯).1 := by
      rw [IntermediateField.coe_inv, h_loc_8239]
      exact (parameter_iff_derivation_ne_zero hx).2 (by
        rw [Derivation.leibniz_inv, rat_func_derivation_self_1 hx, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0))
    have transform_generated_degree : rat_func_derivation k ξ⁻¹ ξ = -ξ ^ 2 := by
      have e := (rat_func_derivation k ξ⁻¹).leibniz_inv ξ
      rw [rat_func_derivation_self_1 hi, smul_eq_mul] at e
      have e' : ξ⁻¹ ^ 2 * rat_func_derivation k ξ⁻¹ ξ = -1 := by linear_combination e
      rw [← one_mul (rat_func_derivation k ξ⁻¹ ξ), ← one_pow 2, ← mul_inv_cancel₀ h_ne_zero_246, mul_pow, mul_assoc, e',
        mul_neg_one]
    have pri_104 : rat_func_derivation k (ξ⁻¹ : k⟮x⟯).1 x = -x ^ 2 := by
      have e := (rat_func_derivation k (ξ⁻¹ : k⟮x⟯).1).leibniz_inv x
      rw [show x⁻¹ = (ξ⁻¹ : k⟮x⟯).1 by rw [IntermediateField.coe_inv, h_loc_8239], rat_func_derivation_self_1 h_loc_24406,
        smul_eq_mul] at e
      have e' : (ξ⁻¹ : k⟮x⟯).1 ^ 2 * rat_func_derivation k (ξ⁻¹ : k⟮x⟯).1 x = -1 := by linear_combination e
      rw [IntermediateField.coe_inv, h_loc_8239] at e'
      rw [← one_mul (rat_func_derivation k (ξ⁻¹ : k⟮x⟯).1 x), ← one_pow 2, ← mul_inv_cancel₀ hx0, mul_pow,
        mul_assoc, IntermediateField.coe_inv, h_loc_8239, e', mul_neg_one]
    have h_loc_11950 : b.valuation_pow_degree_le_of_total_degree_le ξ < 0 := lt_of_not_ge fun h0 => (not_le.2 hlt) ((b.valuation_exponent_nonneg ξ).1 h0)
    have h_loc_1628 : b.valuation_pow_degree_le_of_total_degree_le ξ = -1 := by
      have := (simple_extension_valuation_at_constant hx 0 b).1
      rw [map_zero, sub_zero, ← h_arg_10529] at this
      omega
    have hb1 : b.valuation_pow_degree_le_of_total_degree_le ξ⁻¹ = 1 := by
      rw [← zpow_neg_one, PadicComplexValuation.valuation_exponent_zpow_1, h_loc_1628]
      norm_num
    have key := finsum_residues_eq_residue_trace hx ξ⁻¹ hi h_loc_24406 b hb1 (h * -x ^ 2)
    rw [residue_change_of_variable hi hg, transform_generated_degree]
    have trace_bound_of_entry_bounds : Algebra.trace k⟮x⟯ F (h * -x ^ 2) = Algebra.trace k⟮x⟯ F h * -ξ ^ 2 := by
      rw [show h * -x ^ 2 = (-ξ ^ 2) • h by
          rw [Algebra.smul_def, map_neg, map_pow, AdjoinSimple.algebraMap_gen, mul_comm],
        map_smul, smul_eq_mul, mul_comm]
    rw [← trace_bound_of_entry_bounds, ← key]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [residue_change_of_variable h_loc_24406 hx, pri_104]

end IntermediateFieldArithmetic
