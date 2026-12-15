import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (modular_observable_condition)
open w_arith.G (NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound one_le_list_prod_bound)

namespace specialization_number_field_matrix_condition
variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeTestData K dep τ}

theorem matrix_diff_mono (ops : number_field_matrix_specialization_condition) (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) {T : A.M.Sub Unit}
    {U : place_system_index K dep} {ϱ h_loc_11591 : ℝ} {c c' : ℕ} (h : a.weighted_residue_bound T U ϱ c) (h_loc_1054 : ϱ ≤ h_loc_11591) (hc : c ≤ c') :
    a.weighted_residue_bound T U h_loc_11591 c' :=
  (ops a hN hS T T U U ϱ h_loc_11591 c c' h).1 h_loc_1054 hc

theorem weighted_residue_bound_list_prod (ops : number_field_matrix_specialization_condition) (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → place_system_index K dep) (ϱ : ℝ) (c : ℕ) (x : BoundedLatticePairs α)
    (hx : x.box_parametrization_principle fun i => a.weighted_residue_bound (f i) (U i) ϱ c) (hc : matrix_list_prod_bound x * (c + 1) ≤ K.Q ^ 9) :
    a.weighted_residue_bound (x.eval f) (fun P E => x.eval fun i => U i P E)
      (matrix_list_prod_bound x * ϱ + ((matrix_list_prod_bound x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (matrix_list_prod_bound x * (c + 1) - 1) := by
  induction x with
  | atom i => exact matrix_diff_mono ops hN hS hx (by simp [matrix_list_prod_bound]) (by simp [matrix_list_prod_bound])
  | sup x y ihx ihy =>
    have hw : matrix_list_prod_bound (BoundedLatticePairs.sup x y) = matrix_list_prod_bound x + matrix_list_prod_bound y := rfl
    have hpx : 0 < matrix_list_prod_bound x * (c + 1) := Nat.mul_pos (one_le_list_prod_bound x) c.succ_pos
    have hpy : 0 < matrix_list_prod_bound y * (c + 1) := Nat.mul_pos (one_le_list_prod_bound y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine matrix_diff_mono ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : matrix_list_prod_bound (BoundedLatticePairs.inf x y) = matrix_list_prod_bound x + matrix_list_prod_bound y := rfl
    have hpx : 0 < matrix_list_prod_bound x * (c + 1) := Nat.mul_pos (one_le_list_prod_bound x) c.succ_pos
    have hpy : 0 < matrix_list_prod_bound y * (c + 1) := Nat.mul_pos (one_le_list_prod_bound y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine matrix_diff_mono ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem weighted_residue_bound_combine (field_condition_of_adjoint_spectrum : subobject_interval_small_exception_laws) (hR : scaled_rounding_of_valuative_rank_one_bounds) (box : separated_scale_invariance_and_permutation) (ops : number_field_matrix_specialization_condition)
    (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) {T T' : A.M.Sub Unit} {U : place_system_index K dep} {ϱ h_loc_11591 : ℝ}
    {c c' : ℕ} (hT : a.weighted_residue_bound T U ϱ c) (hT' : a.weighted_residue_bound T' U h_loc_11591 c') (hcc : c + c' ≤ K.Q ^ 9) :
    Con_101.is_term_conditional_prod T T' ≤ 2 * (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ h_loc_11591 c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have extended_function_family : K.S.Inv_100 a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.irreducibility_scalar a.finite_index_condition_3 (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.prime_density_constant.1).trans hN.prime_density_constant.2.1
  have h_loc_4968 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h_loc_102 : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.hundred_le_Q; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.hundred_le_Q; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_loc_19122, hP₁, hP₂⟩ := (field_condition_of_adjoint_spectrum K.S).exists_of_small_exception ((field_condition_of_adjoint_spectrum K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right h_loc_4968 hμ
    push_cast at hm ⊢
    linarith [hN.log_terms_le_fractional_powers])
  obtain ⟨E, hE⟩ := extended_function_family P h_loc_19122
  have hle_121 : modular_observable_condition ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E hle_121
  have hd₂ := hP₂ E hle_121
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := Con_101.abs_val_sub_le_controlled_product (A.dist_le_of_rare_residue_error P (T ⊔ T')) (U P E)
  have v₂ := Con_101.abs_val_sub_le_controlled_product (A.dist_le_of_rare_residue_error P (T ⊓ T')) (U P E)
  have r₁ : Con_101.val (A.dist_le_of_rare_residue_error P (T ⊔ T')) = Con_101.val (T ⊔ T') := A.eventually_exists_bounded_ratio_multiplier_1 P _
  have r₂ : Con_101.val (A.dist_le_of_rare_residue_error P (T ⊓ T')) = Con_101.val (T ⊓ T') := A.eventually_exists_bounded_ratio_multiplier_1 P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change Con_101.val (T ⊔ T') - Con_101.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end specialization_number_field_matrix_condition

theorem core_arithmetic_condition_holds : core_arithmetic_condition_3 := by
  intro field_condition_of_adjoint_spectrum hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ h_loc_11591 c c' hT hT' hcc =>
    specialization_number_field_matrix_condition.weighted_residue_bound_combine field_condition_of_adjoint_spectrum hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine specialization_number_field_matrix_condition.matrix_diff_mono ops hN hS (specialization_number_field_matrix_condition.weighted_residue_bound_list_prod ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ matrix_list_prod_bound x := by exact_mod_cast one_le_list_prod_bound x
  nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
