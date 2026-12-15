module
public import P.OneLeComapValuationIff_M07681
public import P.EffectiveFormBoundMono_M11042
public import P.EvalWeightedHomogeneousScale_M59413
public import P.EffectiveFormBoundMono_M83746

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AbcStatement_1 NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.weighted_order_bound
open w_arith.MonotoneChainCompleteness.height_bound_of_extension

namespace height_bound_of_extension

theorem rat_cast_mem_and_val {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F] (z : FieldValuedPoint K F) (c : ℚ)
    (hc : (c : K) ∈ z.A) : z.val (c : K) = (c : F) := by
  have hden : ((c.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hnum : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have key : z.val (c : K) * (c.den : F) = (c.num : F) := by
    have h1 : (c : K) * (c.den : K) = (c.num : K) := by
      rw [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_mul, Rat.mul_den_eq_num]
    have h2 : z.val ((c.den : ℕ) : K) = (c.den : F) := by
      rw [w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z hden]
      exact map_natCast z.φ c.den
    have h3 : z.val ((c.num : ℤ) : K) = (c.num : F) := by
      rw [w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z hnum]
      exact map_intCast z.φ c.num
    rw [← h2, ← w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.residue_congr_mul z hc hden, h1, h3]
  have hd : (c.den : F) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  rw [eq_div_of_mul_eq hd key]
  exact_mod_cast (Rat.num_div_den c)

theorem coarsening_bound_mono {F : Type} [Field F] (v : AbsoluteValue F ℝ) {M M' : ℝ} (h : M ≤ M') :
    etale_solution_of_coarsening v M ≤ etale_solution_of_coarsening v M' := by
  unfold etale_solution_of_coarsening
  split_ifs <;> first | exact le_rfl | exact h

end height_bound_of_extension

theorem extension_height_bound_1 : height_bound_of_extension := by
  intro _ G G' h_le_8207 h_loc_2020 h_mem_1980 E g α β _ _ a b ha hb hO F _ _ z w hz hw
  have hG := h_le_8207.1
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    (w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.maj_100 hG hi g).trans (h_le_8207.2 g)
  set c : ℚ := eval_weighted_homogeneous_scale g w with h_arg_3144
  have hc0 : c ≠ 0 := by
    rcases compose_nat_smul_eq_real_smul g w with h | h <;> rw [h_arg_3144, h] <;> positivity
  obtain ⟨extended_function_family, h_loc_14696⟩ := factorial_scaling_siegel_invariant hG h_loc_2020.1 E g a ha c (compose_nat_smul_eq_real_smul g w)
  have hg₁ : g ≤ G^[4] g := w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.maj_100 hG (Nat.zero_le 4) g
  have hb₁ : E.Inv_100 (G^[4] g) b := invariant_siegel_family_mono_2 E hg₁ hb
  have h5 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hz₁ : point_complexity_bound (G (G^[4] g)) E.y z := point_complexity_antitone (h5 ▸ hle 5 (by norm_num)) hz
  have h_mem_2405 : (c : E.K) ∈ z.A := hz _ (alg_111 (hle 4 (by norm_num)) h_loc_14696)
  have h_mem_977 : ∀ i, a i ∈ z.A := fun i => hz _ (alg_111 ((hle 0 (by norm_num)).trans' le_rfl) (ha.2.2 i))
  have h_loc_18716 : ∀ i, place_absolute_value_2 w (z.val (a i * c)) ≤ 1 := by
    intro i
    rw [w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.residue_congr_mul z (h_mem_977 i) h_mem_2405, rat_cast_mem_and_val z c h_mem_2405]
    exact scaled_absolute_value_le_one w g _ (hw i)
  obtain ⟨N, hN, lie_103, k, hk⟩ := h_mem_1980 E (G^[4] g) α β (fun i => a i * c) b extended_function_family hb₁
    (fun O h_arg_81 ha' => valuation_comparison_over_algebraic_closure a b c hc0 hO O h_arg_81 ha') F z (place_absolute_value_2 w) hz₁
    h_loc_18716
  have hM : G (G^[4] g) ≤ G' g := h5 ▸ hle 5 (by norm_num)
  refine ⟨k, one_le_factorial_bound_mul_norm w lie_103 (hN.trans hM) _ (hk.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (coarsening_bound_mono _ (by exact_mod_cast hM)) (AbsoluteValue.nonneg _ _)

end w_arith.MonotoneChainCompleteness
