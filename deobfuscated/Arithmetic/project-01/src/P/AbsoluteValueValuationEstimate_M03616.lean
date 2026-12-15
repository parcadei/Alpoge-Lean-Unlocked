module
public import P.DerivationFrameCondition_M45383
import P.ResidueCongrMul_M48751
import P.ArithmeticScaleDerivationBound_M38764

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2.algebraicity_of_everywhere_regular_form
open Fintype (card)

theorem absolute_value_valuation_estimate : valuation_growth_condition_12 := by
  intro intermediate_field_matrix_2 automorphic_norm_condition_holds h_loc_1609 h_loc_3778 h_loc_6143 hIB h_loc_19122 F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ h_loc_4613 f hτ
    hfU hfind h_exists_135 w C A B
  classical
  obtain ⟨hb2, hsa, h_le_2285, h_mem_729, hbasis, -, -, -, -, h_loc_2086, -, -⟩ := h_loc_4613
  have h_le_7684 : 𝒢.s ≤ a' := h_le_2285.1
  have h_le_3904 : a' ≤ L := h_le_2285.2.1
  have hX : 2 ≤ X := h_le_2285.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_lt_1251 : 0 < a' := one_le_of_exponent_bound_sq_le hb2
  have h_le_7611 : valuation_exponent_bound r a ≤ a' := valuation_exponent_le_of_sq_le hb2
  have h_lt_297 : a ≤ valuation_exponent_bound r a := le_valuation_exponent_bound r a
  have hcard := hbasis.2
  simp only [Fintype.card_fin] at hcard
  have h_le_308 : r ≤ a' := by omega
  have h_le_3086 : card β ≤ a' := by omega
  have h_le_7315 : card ι ≤ a' := by have := h_mem_729.1; omega
  have h_loc_12629 : 𝒢.IndependentTriple X L v :=
    ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun b i => hbasis.1.2 (Sum.inl b) i⟩
  have huF : 𝒢.IndependentTriple X L u :=
    ⟨hbasis.1.1.comp Sum.inr Sum.inr_injective, fun b i => hbasis.1.2 (Sum.inr b) i⟩
  have h_loc_12195 := genus_bound_sum_le_1 a' L r h_le_308
  obtain ⟨c1, hc1⟩ : ∃ c, c = submodule_dimension_bound_of_span a' 1 := ⟨_, rfl⟩
  obtain ⟨c2, nor_101⟩ : ∃ c, c = submodule_dimension_bound_of_span a' 2 := ⟨_, rfl⟩
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hc3⟩ : ∃ c, c = submodule_dimension_bound_of_span a' 3 := ⟨_, rfl⟩
  obtain ⟨integer_ring_criterion_of_saturation, hlo_110⟩ : ∃ c, c = submodule_dimension_bound_of_span a' 4 := ⟨_, rfl⟩
  obtain ⟨valuation_extension_of_approximation, h_loc_21023⟩ : ∃ c, c = submodule_dimension_bound_of_span a' 6 := ⟨_, rfl⟩
  obtain ⟨maximal_valuation_difference, hR1⟩ : ∃ R, R = (r + 1) * submodule_dimension_bound_of_span a' 1 := ⟨_, rfl⟩
  have h_loc_13756 : (r + 6) * submodule_dimension_bound_of_span a' 1 = maximal_valuation_difference + 5 * c1 := by rw [hR1, hc1]; ring
  rw [h_loc_13756] at h_loc_12195
  have h21 : c1 ≤ c2 := by rw [hc1, nor_101]; exact genus_bound_mono a' (by norm_num)
  have h32 : c2 ≤ curve_point_vanishing_of_fiber_hypotheses := by rw [nor_101, hc3]; exact genus_bound_mono a' (by norm_num)
  have h_loc_24111 : curve_point_vanishing_of_fiber_hypotheses ≤ integer_ring_criterion_of_saturation := by rw [hc3, hlo_110]; exact genus_bound_mono a' (by norm_num)
  have h_le_2043 : 1 ≤ c1 := by rw [hc1]; exact genus_bound_pos a' 1
  rw [← hc1, ← nor_101, ← hc3, ← hlo_110, ← h_loc_21023] at h_loc_12195
  obtain ⟨h_loc_19327, h_lt_325⟩ : ∃ L', L' = L + c1 + curve_point_vanishing_of_fiber_hypotheses := ⟨_, rfl⟩
  obtain ⟨L1, coefficient_norm_4⟩ : ∃ L', L' = h_loc_19327 + c2 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L', L' = L1 + c1 := ⟨_, rfl⟩
  obtain ⟨period_coordinate_list, period_coordinates_2⟩ : ∃ L', L' = L2 + c1 := ⟨_, rfl⟩
  obtain ⟨preserves_base_point_free_forms, h_loc_25219⟩ : ∃ L', L' = L + c1 + curve_point_vanishing_of_fiber_hypotheses + c2 + (maximal_valuation_difference + 5 * c1) := ⟨_, rfl⟩
  have h_loc_13445 : ∀ L' k, L ≤ L' → L' + submodule_dimension_bound_of_span a' k ≤ L + valuation_extension_of_approximation → 𝒢.ArithmeticScaleConditions a' X L' k := fun L' k h1 h2 =>
    ⟨h_le_7684, h_le_3904.trans h1, hX, fun H hH hs => h_le_2285.2.2.2 H hH
      (projective_point_field_condition_mono_1 hX1 le_rfl (polynomial_size_bounds_mono_2 (h_loc_21023 ▸ h2)) hs)⟩
  have h_loc_13884 : ∀ {L' L'' : ℕ} {g : 𝒢.K}, L' ≤ L'' → 𝒢.EquivariantDomainMap X L' g → 𝒢.EquivariantDomainMap X L'' g :=
    fun h hg => 𝒢.equivariant_domain_map_mono_1 hX1 le_rfl h hg
  have hD : ∀ (L' : ℕ) (d : Derivation ℚ 𝒢.K 𝒢.K) (g : 𝒢.K), L ≤ L' → L' + c2 ≤ L + valuation_extension_of_approximation →
      𝒢.EquivariantDomainMap X L' g → (∀ i, 𝒢.EquivariantDomainMap X L' (d (𝒢.T i))) → 𝒢.EquivariantDomainMap X (L' + c2) (d g) :=
    fun L' d g h1 h2 hg hd =>
      nor_101 ▸ (h_loc_1609 F 𝒢 a' X L').2.2.2.2.2.1 g d (h_loc_13445 L' 2 h1 (nor_101 ▸ h2)) hg hd
  have hInv : ∀ (L' : ℕ) (g : 𝒢.K), L ≤ L' → L' + 1 ≤ L + valuation_extension_of_approximation → 𝒢.EquivariantDomainMap X L' g →
      𝒢.EquivariantDomainMap X (L' + 1) g⁻¹ :=
    fun L' g h1 h2 hg => ((h_loc_1609 F 𝒢 a' X L').2.2.2.2.1 g (h_loc_13445 L' 0 h1 (by simpa [submodule_dimension_bound_of_span] using h2))
      hg).2
  have hMul : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.EquivariantDomainMap X L' g → 𝒢.EquivariantDomainMap X L' g' →
      𝒢.EquivariantDomainMap X (L' + c1) (g * g') :=
    fun L' _ _ h hg hg' => hc1 ▸ domain_mul 𝒢 (h_loc_1609 F 𝒢 a' X L').2.2.2.1 h_le_7684 h_lt_1251 h hX hg hg'
  have hSub : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.EquivariantDomainMap X L' g → 𝒢.EquivariantDomainMap X L' g' →
      𝒢.EquivariantDomainMap X (L' + c1) (g - g') :=
    fun L' _ _ h hg hg' => hc1 ▸ equivariant_domain_sub 𝒢 (h_loc_1609 F 𝒢 a' X L').2.2.2.1 h_le_7684 h_lt_1251 h hX hg hg'
  have hfA : ∀ m, f m ∈ 𝒢.z.A ∧ 𝒢.z.val (f m) ≠ 0 := fun m => ⟨(hfU.2 m).1.1, (hfU.2 m).2⟩
  have h_mem_2277 : ∀ l, ξ l ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l) ≠ 0 := fun l => ⟨(h_mem_729.2 l).1.1, (h_mem_729.2 l).2⟩
  have h_ne_zero_246 : ∀ l, ξ l ≠ 0 := fun l h => (h_mem_2277 l).2 (by rw [h]; exact place_val_zero _)
  have hfR : ∀ m, 𝒢.EquivariantDomainMap X h_loc_19327 (f m) := fun m => h_loc_13884 (by omega) ((hfU.2 m).1)
  have h_loc_11378 : ∀ l, 𝒢.EquivariantDomainMap X h_loc_19327 (ξ l) := fun l => h_loc_13884 (by omega) (h_mem_729.2 l).1
  have h_loc_13565 : ∀ b m, 𝒢.EquivariantDomainMap X L1 (u b (f m)) := fun b m =>
    coefficient_norm_4 ▸ hD h_loc_19327 _ _ (by omega) (by omega) (hfR m) fun i => h_loc_13884 (by omega) (huF.2 b i)
  have h_loc_8563 : ∀ i l, 𝒢.EquivariantDomainMap X L1 (v i (ξ l)) := fun i l =>
    coefficient_norm_4 ▸ hD h_loc_19327 _ _ (by omega) (by omega) (h_loc_11378 l) fun k => h_loc_13884 (by omega) (h_loc_12629.2 i k)
  obtain ⟨If, hIf, h_arg_6872⟩ := automorphic_norm_condition_holds F (Fin N) β w (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor u f) (fun m => (hfA m).2)
    hfind
  have h_loc_24710 := arithmetic_scale_derivation_bound 𝒢 h_loc_3778 (h_loc_13445 L1 2 (by omega) (by rw [← nor_101]; omega))
    h_le_7315 v ξ I h_loc_8563 h_loc_2086
  obtain ⟨h_arg_8508, h_loc_8406, h_arg_10938⟩ := automorphic_norm_condition_holds F ι (Fin r) w (𝒢.z.val ∘ ξ) (𝒢.exists_complementary_rank_minor v ξ) (fun l => (h_mem_2277 l).2)
    h_loc_24710
  have differentiable_matrix_germ := germ_derivation_coordinate_condition 𝒢 u f If hfA (fun b m => (h_loc_13565 b m).1) hIf
  have h_loc_8329 := germ_derivation_coordinate_condition 𝒢 v ξ h_arg_8508 h_mem_2277 (fun i l => (h_loc_8563 i l).1) h_loc_8406
  obtain ⟨matrix_index_condition, h_loc_14659⟩ := h_loc_6143 F 𝒢 a' X (L + submodule_dimension_bound_of_span a' 1) β (f ∘ If) u
    (h_loc_13445 _ 3 (by omega) (by rw [← hc1, ← hc3]; omega)) ⟨h_le_3086, fun b => hfU.2 (If b)⟩
    (𝒢.independent_triple_mono hX1 le_rfl (by omega) huF) differentiable_matrix_germ
  obtain ⟨h_arg_12765, h_arg_12303, -, h_loc_24211, -, -⟩ := h_loc_14659
  obtain ⟨analytic_ideal_condition_1, h_mem_1051⟩ := h_loc_6143 F 𝒢 a' X L (Fin r) (ξ ∘ h_arg_8508) v (h_loc_13445 L 3 le_rfl (by rw [← hc3]; omega))
    ⟨by simpa using h_le_308, fun k => h_mem_729.2 (h_arg_8508 k)⟩ h_loc_12629 h_loc_8329
  obtain ⟨h_arg_10246, h_arg_2083, -, h_arg_958, h_arg_7289, -⟩ := h_mem_1051
  rw [← hc1, ← hc3] at h_arg_12765 h_loc_24211
  rw [← hc3] at h_arg_10246 h_arg_958
  set filtered_power_submodule := jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor u f) If with h_loc_8730
  set orbit_approximation := jacobian_minor (𝒢.z.val ∘ ξ) (𝒢.exists_complementary_rank_minor v ξ) h_arg_8508 with h_loc_24619
  have h_loc_18343 : matrix_index_condition.map 𝒢.z.val = filtered_power_submodule⁻¹ := h_arg_12303
  have h_loc_22207 : analytic_ideal_condition_1.map 𝒢.z.val = orbit_approximation⁻¹ := h_arg_2083
  set u' : β → Derivation ℚ 𝒢.K 𝒢.K := fun b => ∑ b', matrix_index_condition b b' • u b' with hu'
  set lift_eq_neg_adjoint_transpose : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun k => ∑ i, analytic_ideal_condition_1 k i • v i with h_le_771
  set W : Fin r → ι → 𝒢.K := fun k l => lift_eq_neg_adjoint_transpose k (ξ l) / ξ l with h_loc_14994
  set h : β → ι → 𝒢.K := fun b l =>
    u' b (ξ l) / ξ l - ∑ k, u' b (ξ (h_arg_8508 k)) / ξ (h_arg_8508 k) * W k l with h_arg_10915
  have hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (h_arg_8508 k)) / ξ (h_arg_8508 k) * W k l :=
    fun i l => interpolation_of_dual_coordinates v analytic_ideal_condition_1 ξ h_arg_8508 h_ne_zero_246 h_arg_7289 i l
  have h_loc_1269 : ∀ b m, 𝒢.EquivariantDomainMap X L1 (u' b (f m)) := fun b m =>
    coefficient_norm_4 ▸ hD h_loc_19327 _ _ (by omega) (by omega) (hfR m) fun i => h_lt_325 ▸ h_loc_24211.2 b i
  have h_loc_20880 : ∀ b l, 𝒢.EquivariantDomainMap X L1 (u' b (ξ l)) := fun b l =>
    coefficient_norm_4 ▸ hD h_loc_19327 _ _ (by omega) (by omega) (h_loc_11378 l) fun i => h_lt_325 ▸ h_loc_24211.2 b i
  have h_loc_16268 : ∀ k l, 𝒢.EquivariantDomainMap X L1 (lift_eq_neg_adjoint_transpose k (ξ l)) := fun k l =>
    coefficient_norm_4 ▸ hD h_loc_19327 _ _ (by omega) (by omega) (h_loc_11378 l) fun i => h_loc_13884 (by omega) (h_arg_958.2 k i)
  have hfI : ∀ m, 𝒢.EquivariantDomainMap X L1 (f m)⁻¹ := fun m =>
    h_loc_13884 (by omega) (hInv h_loc_19327 _ (by omega) (by omega) (hfR m))
  have h_loc_7422 : ∀ l, 𝒢.EquivariantDomainMap X L1 (ξ l)⁻¹ := fun l =>
    h_loc_13884 (by omega) (hInv h_loc_19327 _ (by omega) (by omega) (h_loc_11378 l))
  have h_loc_23712 : ∀ b m, 𝒢.EquivariantDomainMap X L2 (u' b (f m) / f m) := fun b m => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_loc_1269 b m) (hfI m)
  have h_monic_15 : ∀ b l, 𝒢.EquivariantDomainMap X L2 (u' b (ξ l) / ξ l) := fun b l => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_loc_20880 b l) (h_loc_7422 l)
  have analytic_compatibility_1 : ∀ k l, 𝒢.EquivariantDomainMap X L2 (W k l) := fun k l => by
    simp only [h_loc_14994]; rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_loc_16268 k l) (h_loc_7422 l)
  have h_loc_4606 : ∀ b l, 𝒢.EquivariantDomainMap X preserves_base_point_free_forms (h b l) := fun b l => by
    have h1 : ∀ k, 𝒢.EquivariantDomainMap X period_coordinate_list (u' b (ξ (h_arg_8508 k)) / ξ (h_arg_8508 k) * W k l) := fun k => by
      rw [period_coordinates_2]; exact hMul L2 (by omega) (h_monic_15 b (h_arg_8508 k)) (analytic_compatibility_1 k l)
    have h2 := projective_point_of_domain_maps 𝒢 (fun L' => (h_loc_1609 F 𝒢 a' X L').2.2.2.1) h_le_7684 h_lt_1251 hX
      (fun k => u' b (ξ (h_arg_8508 k)) / ξ (h_arg_8508 k) * W k l) Finset.univ period_coordinate_list (by omega)
      fun k _ => h1 k
    rw [Finset.card_univ, Fintype.card_fin, ← hR1] at h2
    have h3 := hSub (period_coordinate_list + maximal_valuation_difference) (by omega) (h_loc_13884 (by omega) (h_monic_15 b l)) h2
    exact h_loc_13884 (by omega) h3
  have h_mem_2278 : ∀ b m, u b (f m) ∈ 𝒢.z.A := fun b m => (h_loc_13565 b m).1
  have h_mem_483 : ∀ b l, u b (ξ l) ∈ 𝒢.z.A := fun b l =>
    (coefficient_norm_4 ▸ hD h_loc_19327 _ _ (by omega) (by omega) (h_loc_11378 l) fun i => h_loc_13884 (by omega) (huF.2 b i)).1
  have h_mem_844 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l => (h_loc_8563 i l).1
  have hrf : 𝒢.exists_complementary_rank_minor u' f = filtered_power_submodule⁻¹ * 𝒢.exists_complementary_rank_minor u f := by
    rw [← h_loc_18343]; exact 𝒢.minor_linear_combination_3 matrix_index_condition u f (fun b b' => (h_arg_12765 b b').1) h_mem_2278
  have h_loc_2929 : 𝒢.exists_complementary_rank_minor u' ξ = filtered_power_submodule⁻¹ * 𝒢.exists_complementary_rank_minor u ξ := by
    rw [← h_loc_18343]; exact 𝒢.minor_linear_combination_3 matrix_index_condition u ξ (fun b b' => (h_arg_12765 b b').1) h_mem_483
  have hrv : 𝒢.exists_complementary_rank_minor lift_eq_neg_adjoint_transpose ξ = orbit_approximation⁻¹ * 𝒢.exists_complementary_rank_minor v ξ := by
    rw [← h_loc_22207]; exact 𝒢.minor_linear_combination_3 analytic_ideal_condition_1 v ξ (fun k i => (h_arg_10246 k i).1) h_mem_844
  have h_loc_6259 : ∀ b m, 𝒢.z.val (u' b (f m) / f m) = (filtered_power_submodule⁻¹ * 𝒢.exists_complementary_rank_minor u f) b m / (𝒢.z.val ∘ f) m :=
    fun b m => by
      rw [(val_aeval_div 𝒢.z 𝒢.isLocal (h_loc_1269 b m).1 (hfA m).1 (hfA m).2).2, ← hrf]; rfl
  have hqv : ∀ b l, 𝒢.z.val (u' b (ξ l) / ξ l) = (filtered_power_submodule⁻¹ * 𝒢.exists_complementary_rank_minor u ξ) b l / 𝒢.z.val (ξ l) :=
    fun b l => by
      rw [(val_aeval_div 𝒢.z 𝒢.isLocal (h_loc_20880 b l).1 (h_mem_2277 l).1 (h_mem_2277 l).2).2, ← h_loc_2929]; rfl
  have h_loc_3366 : ∀ k l, 𝒢.z.val (W k l) = (orbit_approximation⁻¹ * 𝒢.exists_complementary_rank_minor v ξ) k l / (𝒢.z.val ∘ ξ) l := fun k l => by
    simp only [h_loc_14994]
    rw [(val_aeval_div 𝒢.z 𝒢.isLocal (h_loc_16268 k l).1 (h_mem_2277 l).1 (h_mem_2277 l).2).2, ← hrv]; rfl
  have h_loc_13423 : ∀ b l, 𝒢.z.val (h b l) = (filtered_power_submodule⁻¹ * 𝒢.exists_complementary_rank_minor u ξ) b l / 𝒢.z.val (ξ l) -
      ∑ k, (filtered_power_submodule⁻¹ * 𝒢.exists_complementary_rank_minor u ξ) b (h_arg_8508 k) / 𝒢.z.val (ξ (h_arg_8508 k)) *
        ((orbit_approximation⁻¹ * 𝒢.exists_complementary_rank_minor v ξ) k l / 𝒢.z.val (ξ l)) := fun b l => by
    have hm : ∀ k, u' b (ξ (h_arg_8508 k)) / ξ (h_arg_8508 k) * W k l ∈ 𝒢.z.A := fun k =>
      𝒢.z.A.mul_mem (h_monic_15 b (h_arg_8508 k)).1 (analytic_compatibility_1 k l).1
    simp only [h_arg_10915]
    rw [val_sub_1 𝒢.z (h_monic_15 b l).1 (place_val_linear_combination 𝒢.z _ _ fun k _ => hm k).1,
      (place_val_linear_combination 𝒢.z _ _ fun k _ => hm k).2, hqv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [residue_congr_mul 𝒢.z (h_monic_15 b (h_arg_8508 k)).1 (analytic_compatibility_1 k l).1, hqv, h_loc_3366]
    rfl
  set C' : Fin r → F := -((fun k => ((Rat.cast ∘ C) ᵥ* 𝒢.exists_complementary_rank_minor u ξ) (h_arg_8508 k) / 𝒢.z.val (ξ (h_arg_8508 k))) ᵥ*
    orbit_approximation⁻¹) with hC'
  have h_loc_6480 : ∀ l, B C' l = ∑ b, A (If b) * 𝒢.z.val (h b l) := fun l => by
    have e := compatible_matrix_estimate (𝒢.z.val ∘ f) (𝒢.z.val ∘ ξ) (𝒢.exists_complementary_rank_minor u f) (𝒢.exists_complementary_rank_minor u ξ) (𝒢.exists_complementary_rank_minor v ξ) If
      h_arg_8508 hIf (Rat.cast ∘ C) l
    simp only [Function.comp_apply] at e
    simp only [B, A, h_loc_13423]
    rw [← h_loc_24619] at e
    rw [← h_loc_8730] at e
    exact e
  have hgb : ∀ b m, w (𝒢.z.val (u' b (f m) / f m)) ≤ 1 := fun b m => by rw [h_loc_6259]; exact h_arg_6872 b m
  have h_le_6269 : ∀ k l, w (𝒢.z.val (W k l)) ≤ 1 := fun k l => by rw [h_loc_3366]; exact h_arg_10938 k l
  have h_loc_19518 : ∀ O : ValuationSubring (AlgebraicClosure 𝒢.K),
      (∀ q : ℚ, (q : AlgebraicClosure 𝒢.K) ∈ O) →
      ∀ j : ℕ, 0 < j → j ≤ valuation_exponent_bound r a → O.valuation (j : AlgebraicClosure 𝒢.K) = 1 :=
    fun O hQ j hj _ => by
      have h1 : (j : AlgebraicClosure 𝒢.K) ∈ O := by simp
      have h2 : (j : AlgebraicClosure 𝒢.K)⁻¹ ∈ O := by simpa using hQ (j : ℚ)⁻¹
      have hj0 : (j : AlgebraicClosure 𝒢.K) ≠ 0 := by exact_mod_cast hj.ne'
      have h_loc_21736 := (O.valuation_le_one_iff _).mpr h1
      have h2' := (O.valuation_le_one_iff _).mpr h2
      refine le_antisymm h_loc_21736 (not_lt.mp fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt h2'
      rw [← map_mul, mul_inv_cancel₀ hj0, map_one] at this
      exact lt_irrefl _ this
  refine ⟨fun d hd hA => ⟨C', fun l => ?_⟩, fun q hq hnq hna hwq hA => ⟨C', fun l => ?_⟩⟩
  ·
    have hbound : ∀ b, w (𝒢.z.val (h b l)) ≤ (X : ℝ) ^ ((d + 1) * size (preserves_base_point_free_forms + submodule_dimension_bound_of_span a' 4)) := by
      intro b
      set y' : Fin N ⊕ (Fin r × ι) → 𝒢.K :=
        Sum.elim (fun m => u' b (f m) / f m) (fun p => W p.1 p.2) with hy'
      have hint : IsIntegral (Algebra.adjoin ℚ (Set.range y')) (h b l) :=
        valuation_subring_transfer y' (h b l) fun O hQ hO =>
          germ_lifting_condition 𝒢 h_exists_135 h_ne_zero_246 intermediate_field_matrix_2 (u' b) h_arg_8508 W hW O (h_loc_19518 O hQ)
            (fun m => hO (Sum.inl m)) (fun k l' => hO (Sum.inr (k, l'))) l
      have hμ : card (Fin N ⊕ (Fin r × ι)) ≤ a' := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact add_rank_mul_le_exponent_bound (by simpa using hfU.1) h_mem_729.1 (by omega) hb2
      refine hIB F 𝒢 a' X preserves_base_point_free_forms d _ y' (h b l) w h_le_7684 (by omega) hX hμ ?_ (h_loc_4606 b l) hint hd ?_
      · rintro (m | ⟨k, l'⟩)
        · exact h_loc_13884 (by omega) (h_loc_23712 b m)
        · exact h_loc_13884 (by omega) (analytic_compatibility_1 k l')
      · rintro (m | ⟨k, l'⟩)
        · exact hgb b m
        · exact h_le_6269 k l'
    have hS : card β * X ^ ((d + 1) * size (preserves_base_point_free_forms + submodule_dimension_bound_of_span a' 4)) ≤
        (X ^ size (L + submodule_dimension_bound_of_span a' 6)) ^ (d + 1) := by
      set S := size (preserves_base_point_free_forms + submodule_dimension_bound_of_span a' 4)
      have h1 : card β ≤ X ^ S := le_pow_size_of_le hX (by rw [← hlo_110]; omega)
      have h2 : 2 * S ≤ size (L + submodule_dimension_bound_of_span a' 6) :=
        (twice_size_le_size_succ _).trans (polynomial_size_bounds_mono_2 (by rw [← hlo_110, ← h_loc_21023]; omega))
      calc card β * X ^ ((d + 1) * S) ≤ X ^ S * X ^ ((d + 1) * S) := Nat.mul_le_mul_right _ h1
        _ = X ^ (S + (d + 1) * S) := (pow_add _ _ _).symm
        _ ≤ X ^ ((d + 1) * size (L + submodule_dimension_bound_of_span a' 6)) := Nat.pow_le_pow_right (by omega) (by
          have e0 : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos d)
          have e1 : (d + 1) * (2 * S) = (d + 1) * S + (d + 1) * S := by ring
          have e2 : (d + 1) * (2 * S) ≤ (d + 1) * size (L + submodule_dimension_bound_of_span a' 6) := Nat.mul_le_mul_left _ h2
          omega)
        _ = (X ^ size (L + submodule_dimension_bound_of_span a' 6)) ^ (d + 1) := by rw [← pow_mul, mul_comm]
    rw [h_loc_6480]
    calc w (∑ b, A (If b) * 𝒢.z.val (h b l)) ≤ ∑ b, w (A (If b) * 𝒢.z.val (h b l)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _b : β, (X : ℝ) ^ ((d + 1) * size (preserves_base_point_free_forms + submodule_dimension_bound_of_span a' 4)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [map_mul]
          exact (mul_le_of_le_one_left (w.nonneg _) (hA (If b))).trans (hbound b)
      _ = (card β : ℝ) * (X : ℝ) ^ ((d + 1) * size (preserves_base_point_free_forms + submodule_dimension_bound_of_span a' 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast hS
  ·
    obtain ⟨O, 𝒲, -, hO⟩ := h_loc_19122 𝒢.K F 𝒢.z (valuation_exponent_bound r a) q 0 w 𝒢.isLocal hq (by omega) hna hwq
      (by simp)
    have h_iff_12 : ∀ g ∈ 𝒢.z.A, (w (𝒢.z.val g) ≤ 1 ↔ algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g ∈ O) :=
      fun g hg => (hO g hg).1
    have h_le_3732 : ∀ b, w (𝒢.z.val (h b l)) ≤ 1 := fun b =>
      (h_iff_12 _ (h_loc_4606 b l).1).mpr (germ_lifting_condition 𝒢 h_exists_135 h_ne_zero_246 intermediate_field_matrix_2 (u' b) h_arg_8508 W hW O 𝒲.nat
        (fun m => (h_iff_12 _ (h_loc_23712 b m).1).mp (hgb b m)) (fun k l' => (h_iff_12 _ (analytic_compatibility_1 k l').1).mp (h_le_6269 k l'))
        l)
    rw [h_loc_6480]
    refine valuation_sum_le_one w hna _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hA (If b)) (h_le_3732 b) (w.nonneg _) zero_le_one).trans (one_mul 1).le

end w_arith.V.number_field_polynomial_2
