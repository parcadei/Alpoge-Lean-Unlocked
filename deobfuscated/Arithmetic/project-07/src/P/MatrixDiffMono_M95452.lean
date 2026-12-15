import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound one_le_list_prod_bound)

namespace PrimeTestData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeTestData K dep τ}

theorem matrix_diff_mono (ops : number_field_matrix_specialization_condition) (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) {T : A.M.Sub Unit} {U : place_system_index A n (NormalizedWeightCoordinates dep)}
    {ϱ h_loc_11591 : ℝ} {c c' : ℕ} (h : a.weighted_residue_bound T U ϱ c) (h_loc_1054 : ϱ ≤ h_loc_11591) (hc : c ≤ c') : a.weighted_residue_bound T U h_loc_11591 c' :=
  (ops a hN hS T T U U ϱ h_loc_11591 c c' h).1 h_loc_1054 hc

theorem weighted_residue_bound_list_prod (ops : number_field_matrix_specialization_condition) (hN : K.ScaleSeparationBounds_1) (hS : ValuativeRankOneBounds K dep τ) {α : Type} (f : α → A.M.Sub Unit)
    (U : α → place_system_index A n (NormalizedWeightCoordinates dep)) (ϱ : ℝ) (c : ℕ) (x : BoundedLatticePairs α) (hx : x.box_parametrization_principle fun i => a.weighted_residue_bound (f i) (U i) ϱ c)
    (hc : matrix_list_prod_bound x * (c + 1) ≤ K.Q ^ 9) :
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
    refine matrix_diff_mono ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : matrix_list_prod_bound (BoundedLatticePairs.inf x y) = matrix_list_prod_bound x + matrix_list_prod_bound y := rfl
    have hpx : 0 < matrix_list_prod_bound x * (c + 1) := Nat.mul_pos (one_le_list_prod_bound x) c.succ_pos
    have hpy : 0 < matrix_list_prod_bound y * (c + 1) := Nat.mul_pos (one_le_list_prod_bound y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine matrix_diff_mono ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem weighted_residue_bound_combine (logarithmic_bound_data : SubmoduleLimitHypotheses) (hR : scaled_rounding_of_valuative_rank_one_bounds) (hF : prime_finite_family_condition_1) (ops : number_field_matrix_specialization_condition) (hN : K.ScaleSeparationBounds_1)
    (hS : ValuativeRankOneBounds K dep τ) {T T' : A.M.Sub Unit} {U : place_system_index A n (NormalizedWeightCoordinates dep)} {ϱ h_loc_11591 : ℝ} {c c' : ℕ}
    (hT : a.weighted_residue_bound T U ϱ c) (hT' : a.weighted_residue_bound T' U h_loc_11591 c') (hcc : c + c' ≤ K.Q ^ 9) :
    Con_101.is_term_conditional_prod T T' ≤ 2 * (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ h_loc_11591 c c' hT).2 hT' hcc
  obtain ⟨-, -, B₁, hB₁, h₁⟩ := hsup
  obtain ⟨-, -, B₂, hB₂, h₂⟩ := hinf
  obtain ⟨B₃, h_loc_708, h₃⟩ :=
    (hF K hN a.F a.F a.irreducibility_scalar 1 a.finite_index_condition_3 (fun α => (a.size α).2) (hR K dep τ hN hS).card.2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := logarithmic_bound_data.var
  have hμ : 0 ≤ K.μ := hN.prime_density_constant.1.trans hN.prime_density_constant.2.1
  have h_loc_4968 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h_loc_18083 := hN.mul_pow_le_geometric_moment (i := 9) (j := 60) (by norm_num)
    have h1 := hN.one_le_q_pow 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_loc_19122, h_loc_24806⟩ : ∃ P ∈ K.S.W, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra eva_108
    push_neg at eva_108
    have hsub : K.S.W.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card fun P hP => eva_108 P hP
    have hu₁ := Finset.card_union_le (B₁ ∪ B₂) B₃
    have hu₂ := Finset.card_union_le B₁ B₂
    have hcard : (K.S.W.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (by omega : K.S.W.card ≤ B₁.card + B₂.card + B₃.card)
    have hm := mul_le_mul_of_nonneg_right h_loc_4968 hμ
    linarith [hN.log_terms_le_fractional_powers]
  have hP₁ := h₁ P h_loc_19122 fun h => h_loc_24806 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hP₂ := h₂ P h_loc_19122 fun h => h_loc_24806 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨E, hE⟩ := h₃ P h_loc_19122 fun h => h_loc_24806 (Finset.mem_union_right _ h)
  have hle_121 := hmono ((P : ℕ) ^ n) a.F E (10 * K.π) (90 * K.π) hE (by linarith [hN.analytic_component_size.1])
  have hd₁ := hP₁.2 E hle_121
  have hd₂ := hP₂.2 E hle_121
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := Con_101.abs_val_sub_le_controlled_product (A.red P (T ⊔ T')) (U P E)
  have v₂ := Con_101.abs_val_sub_le_controlled_product (A.red P (T ⊓ T')) (U P E)
  have r₁ : Con_101.val (A.red P (T ⊔ T')) = Con_101.val (T ⊔ T') := A.eventually_exists_bounded_ratio_multiplier_1 P _
  have r₂ : Con_101.val (A.red P (T ⊓ T')) = Con_101.val (T ⊓ T') := A.eventually_exists_bounded_ratio_multiplier_1 P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  show Con_101.val (T ⊔ T') - Con_101.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end PrimeTestData

theorem core_arithmetic_condition_holds : core_arithmetic_condition_3 := by
  intro logarithmic_bound_data hR hF ops A d n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ h_loc_11591 c c' hT hT' hcc =>
    PrimeTestData.weighted_residue_bound_combine logarithmic_bound_data hR hF ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine PrimeTestData.matrix_diff_mono ops hN hS (PrimeTestData.weighted_residue_bound_list_prod ops hN hS f U ϱ c x hx hc) ?_ (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ matrix_list_prod_bound x := by exact_mod_cast one_le_list_prod_bound x
  nlinarith

end w_arith.E.RationalUltrascale
