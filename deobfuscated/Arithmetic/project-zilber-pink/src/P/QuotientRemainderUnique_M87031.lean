module

public import P.FlatUltrafilterModel_M04735
public import P.ExistsLipschitzRemainder_M12605
public import P.ExistsColumnChoiceForDetProduct_M70893

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace ModularSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def combine_coordinate_families_1 (h D : ι → ℕ) (V₀ : characteristic_locus → ∀ α, ZMod (h α ^ 2)) (Y₀ : characteristic_locus → ∀ α, ZMod (D α)) :
    characteristic_locus → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => (((V₀ ω α).val * D α + (Y₀ ω α).val : ℕ) : ZMod (D α * h α ^ 2))

def combine_coordinates_at_product_modulus (h D : ι → ℕ) (H : characteristic_locus → ∀ α, ZMod (h α)) (L : characteristic_locus → ∀ α, ZMod (D α)) (Y₀ : characteristic_locus → ∀ α, ZMod (D α)) :
    characteristic_locus → ∀ α, ZMod (h α * D α) :=
  fun ω α => (((H ω α).val * D α + (L ω α).val : ℕ) : ZMod (h α * D α)) - (((Y₀ ω α).val : ℕ) : ZMod (h α * D α))

def combine_residue_coordinates_of_basis (q exponents h D : ι → ℕ) (P : ℕ) (X : characteristic_locus → ∀ α, ZMod (q α)) (U : characteristic_locus → ∀ α, ZMod (exponents α))
    (upper_half_plane_quadruple : characteristic_locus → ∀ α, ZMod (D α * h α ^ 2)) : characteristic_locus → ∀ α, ZMod (q α) :=
  fun ω α => X ω α + ((P * (upper_half_plane_quadruple ω α).val : ℕ) : ZMod (q α)) - (((U ω α).val : ℕ) : ZMod (q α))

def residue_coordinate_transform (q exponents h D : ι → ℕ) (P : ℕ) (Z : characteristic_locus → ∀ α, ZMod (q α)) (U : characteristic_locus → ∀ α, ZMod (exponents α))
    (V₀ : characteristic_locus → ∀ α, ZMod (h α ^ 2)) : characteristic_locus → ∀ α, ZMod (q α) :=
  fun ω α => Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * D α * (V₀ ω α).val : ℕ) : ZMod (q α))

def combine_residue_coordinates_mod_n_mul_h_sq (h D : ι → ℕ) (upper_half_plane_quadruple : characteristic_locus → ∀ α, ZMod (D α * h α ^ 2)) (W : characteristic_locus → ∀ α, ZMod (h α * D α)) :
    characteristic_locus → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => upper_half_plane_quadruple ω α + (((W ω α).val : ℕ) : ZMod (D α * h α ^ 2))

theorem mixed_radix_lt_product {m D a b : ℕ} (ha : a < m) (hb : b < D) : a * D + b < D * m := by
  calc a * D + b < a * D + D := by omega
    _ = (a + 1) * D := by ring
    _ ≤ m * D := Nat.mul_le_mul_right _ ha
    _ = D * m := mul_comm _ _

theorem quotient_remainder_unique {D a a' b b' : ℕ} (hb : b < D) (hb' : b' < D) (h : a * D + b = a' * D + b') :
    a = a' ∧ b = b' := by
  have hD : 0 < D := by omega
  have e : b + D * a = b' + D * a' := by linarith
  have bracket_quadratic_form_le : (b + D * a) / D = a := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb, zero_add]
  have definable_formula_exists_arrays : (b' + D * a') / D = a' := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb', zero_add]
  have r1 : (b + D * a) % D = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have r2 : (b' + D * a') % D = b' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
  exact ⟨by rw [← bracket_quadratic_form_le, ← definable_formula_exists_arrays, e], by rw [← r1, ← r2, e]⟩

theorem zmod_mixed_radix_val {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (D * m)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mixed_radix_lt_product (ZMod.val_lt a) (ZMod.val_lt b))]

theorem val_mixed_radix_cast {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (m * D)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (mixed_radix_lt_product (ZMod.val_lt a) (ZMod.val_lt b)) (mul_comm D m))]

theorem mixed_radix_injective_rev {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (D * m)) = (((a'.val * D + b'.val : ℕ)) : ZMod (D * m))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [zmod_mixed_radix_val, zmod_mixed_radix_val] at h'
  obtain ⟨h1, h2⟩ := quotient_remainder_unique (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem mixed_radix_injective_1 {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (m * D)) = (((a'.val * D + b'.val : ℕ)) : ZMod (m * D))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [val_mixed_radix_cast, val_mixed_radix_cast] at h'
  obtain ⟨h1, h2⟩ := quotient_remainder_unique (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem combine_coordinate_families_val (h D : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] (V₀ : characteristic_locus → ∀ α, ZMod (h α ^ 2))
    (Y₀ : characteristic_locus → ∀ α, ZMod (D α)) (ω : characteristic_locus) (α : ι) :
    (combine_coordinate_families_1 h D V₀ Y₀ ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val :=
  zmod_mixed_radix_val _ _

end ModularSum

open ModularSum in
theorem residue_box_lift {ι : Type} [Fintype ι] [DecidableEq ι] (q exponents h D v : ι → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (exponents α)] [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] [∀ α, NeZero (v α)] (P : ℕ)
    (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α)) (U : characteristic_locus → ∀ α, ZMod (exponents α))
    (V₀ : characteristic_locus → ∀ α, ZMod (h α ^ 2)) (H : characteristic_locus → ∀ α, ZMod (h α)) (L : characteristic_locus → ∀ α, ZMod (D α))
    (hU : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 U (exi_114 V₀ (exi_114 H L))))) :
    ∃ Y₀ : characteristic_locus → ∀ α, ZMod (D α),
      siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀)) ∧
      siegel_uniformization_1 (exi_114 (combine_residue_coordinates_of_basis q exponents h D P X U (combine_coordinate_families_1 h D V₀ Y₀)) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀)) ∧
      siegel_uniformization_1 (exi_114 (combine_residue_coordinates_of_basis q exponents h D P X U (combine_coordinate_families_1 h D V₀ Y₀))
        (exi_114 U (exi_114 (combine_coordinate_families_1 h D V₀ Y₀) (combine_coordinates_at_product_modulus h D H L Y₀)))) ∧
      observable_relation U (exi_114 U (exi_114 V₀ (exi_114 H L))) ∧
      observable_relation (combine_coordinate_families_1 h D V₀ Y₀) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀) ∧
      observable_relation (combine_coordinates_at_product_modulus h D H L Y₀) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀) ∧
      (∀ ω α, X ω α = combine_residue_coordinates_of_basis q exponents h D P X U (combine_coordinate_families_1 h D V₀ Y₀) ω α + (((U ω α).val : ℕ) : ZMod (q α)) -
        ((P * (combine_coordinate_families_1 h D V₀ Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      (∀ ω α, X ω α = residue_coordinate_transform q exponents h D P (combine_residue_coordinates_of_basis q exponents h D P X U (combine_coordinate_families_1 h D V₀ Y₀)) U V₀ ω α -
        ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      siegel_uniformization_1 (exi_114 (fun ω α => ((residue_coordinate_transform q exponents h D P (combine_residue_coordinates_of_basis q exponents h D P X U (combine_coordinate_families_1 h D V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (exi_114 U (exi_114 V₀ (exi_114 H L)))) ∧
      ∃ σ : residue_coordinate_space, prime_power_lift_condition_reindex σ (combine_residue_coordinates_of_basis q exponents h D P X U (combine_coordinate_families_1 h D V₀ Y₀)) = combine_residue_coordinates_of_basis q exponents h D P X U (combine_coordinate_families_1 h D V₀ Y₀) ∧
        prime_power_lift_condition_reindex σ U = U ∧ prime_power_lift_condition_reindex σ (combine_coordinates_at_product_modulus h D H L Y₀) = combine_coordinates_at_product_modulus h D H L Y₀ ∧
        prime_power_lift_condition_reindex σ (combine_coordinate_families_1 h D V₀ Y₀) = combine_residue_coordinates_mod_n_mul_h_sq h D (combine_coordinate_families_1 h D V₀ Y₀) (combine_coordinates_at_product_modulus h D H L Y₀) := by
  open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels in
  set G := exi_114 U (exi_114 V₀ (exi_114 H L)) with hG
  obtain ⟨Y₀, h_loc_7414, iY⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (D α)) hU.1
  have eval_det_mul_det_mem : siegel_uniformization_1 (exi_114 (exi_114 (exi_114 X Rx) G) Y₀) := uniform_pair_iff.mpr ⟨hU, h_loc_7414, iY.symm⟩
  have u1 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 G Y₀)) := siegel_uniformization_comp_equiv eval_det_mul_det_mem (Equiv.prodAssoc _ _ _)
  obtain ⟨h_arg_6074, h_arg_13185, h_arg_1147⟩ := uniform_pair_iff.mp u1
  have h_loc_6993 : siegel_uniformization_1 X := siegel_uniformization_fst_of_prod_1 h_arg_6074
  have iX : Indep X (exi_114 G Y₀) := h_arg_1147.mono (observable_relation_prime_power_zero_one X Rx) (random_variable_relation_refl _)
  set upper_half_plane_quadruple := combine_coordinate_families_1 h D V₀ Y₀ with h_loc_2056
  set Z := combine_residue_coordinates_of_basis q exponents h D P X U upper_half_plane_quadruple with int_109
  set W := combine_coordinates_at_product_modulus h D H L Y₀ with hW
  let c : ((∀ α, ZMod (exponents α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) ×
      (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) := fun gy α =>
    ((P * ((((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2))).val : ℕ) : ZMod (q α)) -
      (((gy.1.1 α).val : ℕ) : ZMod (q α))
  obtain ⟨h_arg_7272, h_arg_9693⟩ := Indep.finite_polynomial_system_estimate h_loc_6993 iX (fun gy => Equiv.addRight (c gy))
  have eZ : (fun ω => Equiv.addRight (c (exi_114 G Y₀ ω)) (X ω)) = Z := by
    funext ω α
    simp only [Equiv.coe_addRight, Pi.add_apply, c, int_109, combine_residue_coordinates_of_basis, h_loc_2056, combine_coordinate_families_1, hG, exi_114]
    abel
  rw [eZ] at h_arg_7272 h_arg_9693
  have mem_subfield_of_algebraic_sequence : siegel_uniformization_1 (exi_114 Z (exi_114 G Y₀)) := uniform_pair_iff.mpr ⟨h_arg_7272, h_arg_13185, h_arg_9693⟩
  let map_ring_bifiltration_exp_mul_exp : (∀ α, ZMod (q α)) × (((∀ α, ZMod (exponents α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) ×
      (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (exponents α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) :=
    fun p => (p.1, (p.2.1.1, (fun α => (((p.2.1.2.1 α).val * D α + (p.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2)),
      fun α => (((p.2.1.2.2.1 α).val * D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (h α * D α)))))
  have sum_shuffle_injective : Function.Injective map_ring_bifiltration_exp_mul_exp := by
    rintro ⟨z, ⟨u, v, hh, l⟩, y⟩ ⟨z', ⟨u', v', hh', l'⟩, y'⟩ e
    simp only [map_ring_bifiltration_exp_mul_exp, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e1, e2⟩ := e
    have hvy : ∀ α, v α = v' α ∧ y α = y' α := fun α => mixed_radix_injective_rev (congrFun e1 α)
    have hy : y = y' := funext fun α => (hvy α).2
    subst hy
    have h_loc_23988 : ∀ α, hh α = hh' α ∧ l α = l' α := fun α => mixed_radix_injective_1 (sub_left_inj.mp (congrFun e2 α))
    have wed_100 : v = v' := funext fun α => (hvy α).1
    have h_loc_110 : hh = hh' := funext fun α => (h_loc_23988 α).1
    have hl : l = l' := funext fun α => (h_loc_23988 α).2
    subst wed_100 h_loc_110 hl
    rfl
  have h_bij_1 : Function.Bijective map_ring_bifiltration_exp_mul_exp := (Fintype.bijective_iff_injective_and_card map_ring_bifiltration_exp_mul_exp).mpr ⟨sum_shuffle_injective, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_mul_distrib, Finset.prod_pow]; ring⟩
  have triple_sub_one_mul_eq_zero : siegel_uniformization_1 (exi_114 Z (exi_114 U (exi_114 upper_half_plane_quadruple W))) := mem_subfield_of_algebraic_sequence.comp (uniform_fibers_of_equiv (Equiv.ofBijective map_ring_bifiltration_exp_mul_exp h_bij_1))
  have h_loc_13506 : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (upper_half_plane_quadruple ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [int_109, combine_residue_coordinates_of_basis]
    abel
  have h_loc_18383 : ∀ ω α, X ω α = residue_coordinate_transform q exponents h D P Z U V₀ ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    have wed_100 : (upper_half_plane_quadruple ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val := combine_coordinate_families_val h D V₀ Y₀ ω α
    simp only [residue_coordinate_transform, int_109, combine_residue_coordinates_of_basis]
    rw [wed_100]
    push_cast
    ring
  let measure_condition_nine : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (exponents α)) × ((∀ α, ZMod (h α ^ 2)) ×
      ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, (ZMod (q α) × ZMod (D α)) × Fin (v α)) ×
      ((∀ α, ZMod (exponents α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) :=
    fun p => (fun α => ((p.1.1 α + ((P * (p.2.2 α).val : ℕ) : ZMod (q α)), p.2.2 α), p.1.2 α), p.2.1)
  have h_inj_83 : Function.Injective measure_condition_nine := by
    rintro ⟨⟨x, r⟩, g, y⟩ ⟨⟨x', r'⟩, g', y'⟩ e
    simp only [measure_condition_nine, Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    have e2 := fun α => congrFun e1 α
    simp only [Prod.mk.injEq] at e2
    have hy : y = y' := funext fun α => (e2 α).1.2
    subst hy
    have hr : r = r' := funext fun α => (e2 α).2
    have hx : x = x' := funext fun α => add_right_cancel (e2 α).1.1
    subst hr hx
    rfl
  have h_bij : Function.Bijective measure_condition_nine := (Fintype.bijective_iff_injective_and_card measure_condition_nine).mpr ⟨h_inj_83, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib]; ring⟩
  have h_le_8648 := u1.comp (uniform_fibers_of_equiv (Equiv.ofBijective measure_condition_nine h_bij))
  have field_condition_of_matrix_valuation : (fun ω α => ((residue_coordinate_transform q exponents h D P Z U V₀ ω α, Y₀ ω α), Rx ω α)) =
      fun ω α => ((X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)), Y₀ ω α), Rx ω α) := by
    funext ω α
    rw [← eq_sub_iff_add_eq.mp (h_loc_18383 ω α)]
  let frame_sub_ne_zero : (∀ α, ZMod (q α)) × ((∀ α, ZMod (exponents α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) ≃
      (∀ α, ZMod (D α * h α ^ 2)) × ((∀ α, ZMod (q α)) × ((∀ α, ZMod (exponents α)) × (∀ α, ZMod (h α * D α)))) :=
    { toFun := fun p => (p.2.2.1, (p.1, (p.2.1, p.2.2.2)))
      invFun := fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_loc_10621 : siegel_uniformization_1 (exi_114 upper_half_plane_quadruple (exi_114 Z (exi_114 U W))) := siegel_uniformization_comp_equiv triple_sub_one_mul_eq_zero frame_sub_ne_zero
  obtain ⟨h_arg_3609, -, gamma_le_two_pow⟩ := uniform_pair_iff.mp h_loc_10621
  obtain ⟨σ, hσ1, hσ2⟩ := exists_reindex_of_indep h_arg_3609 gamma_le_two_pow
    (fun h_arg_7314 => Equiv.addRight (fun α => (((h_arg_7314.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2))))
  refine ⟨Y₀, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, observable_relation_prime_power_zero_one U _, ?_, ?_, h_loc_13506, h_loc_18383, ?_, σ, ?_, ?_, ?_, ?_⟩
  · exact observable_relation_comp_1 (exi_114 G Y₀)
      (fun gy α => (((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2)))
  · exact observable_relation_comp_1 (exi_114 G Y₀)
      (fun gy α => (((gy.1.2.2.1 α).val * D α + (gy.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((gy.2 α).val : ℕ) : ZMod (h α * D α)))
  · rw [field_condition_of_matrix_valuation]
    exact h_le_8648
  · funext ω
    exact congrArg Prod.fst (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.1) (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.2) (congrFun hσ2 ω)
  · funext ω
    rw [hσ1]
    rfl

end com_125
