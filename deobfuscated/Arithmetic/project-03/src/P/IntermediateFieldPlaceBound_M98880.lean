module
public import P.ValuationBoundOfCurveExpansion_M57667
import P.EffectiveFormBoundMono_M95256

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Finset

private lemma witt_lift_degree_bound {a d g e witt_lift_equation Uc : ℕ} (hΦ : witt_lift_equation ≤ a * (4 * d + 1) + (2 * g + 1) + g + e)
    (hU : Uc ≤ g * (a * (4 * d + 1)) + g * (2 * g + 1) + g * g + 2 + g) :
    witt_lift_equation + Uc ≤ (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) + g ^ 2 + 2 := by
  have h1 : (g + 1) * (a * (4 * d + 1)) ≤ (3 * g + 3) * (a * (4 * d + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have h2 : (2 * g + 2) * 2 ≤ (2 * g + 2) * (4 * d + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2' : 3 * g ^ 2 + 5 * g + 3 ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) := by
    have : (3 * g + 3) * ((2 * g + 2) * 2) ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) :=
      Nat.mul_le_mul_left _ h2
    nlinarith
  have h3 : e ≤ (3 * g + 3) * e := Nat.le_mul_of_pos_left _ (by omega)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) = (3 * g + 3) * (a * (4 * d + 2)) +
      (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) + (3 * g + 3) * e := by ring
  have hsum : witt_lift_equation + Uc ≤ (g + 1) * (a * (4 * d + 1)) + (3 * g ^ 2 + 5 * g + 3) + e := by
    have : (g + 1) * (a * (4 * d + 1)) = g * (a * (4 * d + 1)) + a * (4 * d + 1) := by ring
    have : g * (2 * g + 1) + g * g = 3 * g ^ 2 + g := by ring
    omega
  omega

open NumberFieldAbsoluteValue_4 in
public theorem intermediate_field_place_bound : product_formula_of_intermediate_extension := by
  unfold product_formula_of_intermediate_extension product_formula_condition_1 local_absolute_value_estimate_1
  intro hInv h_loc_1631 h_arg_9982 uniform_number_field_tuple_estimate h_arg_3459 h_arg_12723 h_arg_7684 hPow h_arg_13717 h_mem_504 h_loc_6143 h_arg_13627 h_arg_1533
  intro hPG h_arg_1964 h_loc_12207 h_ne_zero_828 h_loc_108 h_mem_1944 h_mem_2241 h_loc_9608 h_le_6322 analytic_polynomial_condition_13 G G' h_le_8207 h_loc_4793 h_loc_3699 h_loc_24952 hFH h_loc_23420 h_arg_9786
  unfold absolute_value_condition_17
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j h_loc_18029 hH hq h_arg_12729 hIdx hM
  classical
  have h_loc_19513 : Sized_1 𝓑 P₀ y g H := sized_mono h_loc_18029 hH
  have h_loc_21843 : Num_100 G := h_le_8207.1
  obtain ⟨hlt, -, -, -, -, -⟩ := h_loc_12207 G h_loc_21843
  obtain ⟨ModularBranchData⟩ := h_ne_zero_828 F K h_loc_18029.has_100 𝓑.D (𝓑.sta_100 ⊕ Empty)
  obtain ⟨matrix_transform_complexity, hme_111⟩ := h_loc_108 F K 𝓑.D (𝓑.sta_100 ⊕ Empty) ModularBranchData (Sum.elim q Empty.elim) (by
    rintro (b | e) f hf
    · exact (hq b).1 f hf
    · exact e.elim)
  set k' : ℕ := 2 ^ Fintype.card 𝓑.sta_100 * (k + 1) - 1 with hk'
  set D₀ : ℕ := G (g + k') with h_loc_8654
  set D₁ : ℕ := G (g + D₀) with h_le_6526
  have h_lt_1333 : 1 ≤ D₀ := Nat.one_le_iff_ne_zero.2 (by
    have := hlt (g + k'); omega)
  have h_loc_9780 : TranslationInvariantForms ⊥ (D₁.factorial ^ 2) (standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁) :=
    h_arg_7684 h_mem_1944 G h_loc_24952 F K 𝓑 P₀ y g D₀ H q ModularBranchData matrix_transform_complexity h_loc_19513 hq h_arg_12729 hme_111 h_lt_1333
  obtain ⟨Γ, h_arg_8919, h_arg_3713, h_arg_12121⟩ := h_loc_23420 F K 𝓑 P₀ y g H q ModularBranchData matrix_transform_complexity h_loc_19513 hq h_arg_12729 hme_111
  obtain ⟨e₀, he₀, D, h_arg_8256, h_arg_11647, hφ⟩ :=
    h_arg_9982 uniform_number_field_tuple_estimate h_mem_1944 G h_loc_24952 F K 𝓑 P₀ y g D₀ H q ModularBranchData matrix_transform_complexity h_loc_19513 hq h_arg_12729 hme_111 hIdx h_lt_1333
  set transform_lift_condition_1 : MvPolynomial 𝓑.sta_100 F := projective_functional matrix_transform_complexity (standard_monomial_polynomial_1 ModularBranchData e₀ D) with h_loc_6203
  set φ : K := MvPolynomial.aeval 𝓑.s transform_lift_condition_1 with h_loc_3056
  set p : ℕ := D₁.factorial ^ 2 / D ^ 2 with hp
  have hlt_101 : 1 ≤ D := h_lt_1333.trans h_arg_8256
  have h_loc_2611 : D ^ 2 * p = D₁.factorial ^ 2 :=
    Nat.mul_div_cancel' (pow_dvd_pow_of_dvd (Nat.dvd_factorial hlt_101 h_arg_11647) 2)
  have h_loc_18302 : transform_lift_condition_1.IsHomogeneous (D ^ 2) := projective_functional_homogeneous matrix_transform_complexity ((h_mem_1944 F K 𝓑 Empty ModularBranchData).2 e₀ D).1
  have h_mem_2438 : transform_lift_condition_1 ^ p ∈ standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁ := by
    unfold standard_monomial_family
    exact Finset.mem_image.2 ⟨(e₀, D), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he₀),
      Finset.mem_Icc.2 ⟨h_arg_8256, h_arg_11647⟩⟩, rfl⟩
  obtain ⟨h_loc_3831, h_arg_10666, h_arg_4341, h_le_73⟩ :=
    h_arg_1533 uniform_number_field_tuple_estimate h_mem_1944 G G' h_le_8207 h_loc_4793 F K 𝓑 P₀ y g H q ModularBranchData matrix_transform_complexity h_loc_19513 hq h_arg_12729 hme_111
  set L : ℕ := 4 * D₁ with hL
  set g'' : ℕ := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
    D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) with h_loc_24954
  set height_one_prime_weight : ℕ := G g'' with h_ne_zero_180
  set N : ℕ := 2 ^ height_one_prime_weight * L.factorial ^ height_one_prime_weight with hN
  have h_loc_8869 : Fintype.card 𝓑.sta_100 ≤ g := h_loc_18029.card_le
  obtain ⟨constantZero_1, vector_submodule_of_matrix, differential_field_condition_11, block_matrix_data, coordinate_norm_bound_1, differential_field_condition_1⟩ := ultrascale_sqrt_bound h_loc_12207 h_le_8207 g k (Fintype.card 𝓑.sta_100) h_loc_8869
  have h_le_5196 : G (g + D₁) + 2 * g + 1 ≤ G' (g + k) := block_matrix_data
  have h_ne_zero_173 : 0 ≤ H := by
    obtain ⟨b₀⟩ := hIdx
    exact (ht_nonneg _).trans ((hq b₀).2.2 𝓑.t (Or.inl rfl)).2
  have h_le_2807 : (standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
    unfold standard_monomial_family
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hg1 : D₁.factorial ^ 2 + (standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁).card + Fintype.card 𝓑.sta_100 ≤ g'' := by
    rw [h_loc_24954]; omega
  have hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'' := by rw [h_loc_24954]; omega
  have hMg : Fintype.card M + Fintype.card 𝓑.sta_100 ≤ g'' := by rw [h_loc_24954]; omega
  have h_loc_16587 : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.sta_100 * ((k : ℝ) + 1) := by
    have h1 : 1 ≤ 2 ^ Fintype.card 𝓑.sta_100 * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hk']; push_cast [Nat.cast_sub h1]; ring
  have hkk' : k ≤ k' := by
    rw [hk']
    have : k + 1 ≤ 2 ^ Fintype.card 𝓑.sta_100 * (k + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  set h_loc_18232 : Finset K := (Γ ×ˢ Finset.range (L + 1)).image fun exists_valuation_comparison_family => 𝓑.D^[exists_valuation_comparison_family.2] exists_valuation_comparison_family.1 with h_arg_11286
  set cs : Finset F := Finset.univ.image (fun b => value_1 (q b) 𝓑.t) ∪
    (Finset.range (Fintype.card 𝓑.sta_100 + 1)).image (fun e : ℕ => (e : F)) with hcs
  set DifferentialValuationCut : Finset K := cs.image fun c => 𝓑.t - algebraMap F K c with hTs
  have h_loc_8402 : (0 : F) ∈ cs := Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), by simp⟩)
  set BoundedProjectionData : Finset K := transform_lift_condition_1.support.image fun β => algebraMap F K (transform_lift_condition_1.coeff β) with hCs
  set h_loc_20171 : Finset K := h_loc_18232 ∪ DifferentialValuationCut ∪ Finset.univ.image 𝓑.s ∪ BoundedProjectionData with h_mem_2184
  set Φ : Fin h_loc_20171.card → K := fun f => (h_loc_20171.equivFin.symm f : K) with hΦ
  have h_loc_9189 : ∀ f, f ∈ h_loc_20171 → ∃ f', Φ f' = f := fun f hf => ⟨h_loc_20171.equivFin ⟨f, hf⟩, by simp [hΦ]⟩
  have h_mem_469 : ∀ f', Φ f' ∈ h_loc_20171 := fun f' => (h_loc_20171.equivFin.symm f').2
  set hh : M → P.L := fun i => P.x (.inr i) φ ^ p with h_loc_12741
  set dedekind_valuation_condition_1 : Finset P.L := (Finset.univ ×ˢ h_loc_18232.filter (· ≠ 0)).image fun definable_iff => P.x (.inr definable_iff.1) definable_iff.2
  set matrix_inv_and_det_derivative_formulas : Finset P.L := (Finset.univ ×ˢ DifferentialValuationCut).image fun definable_iff => P.x (.inr definable_iff.1) definable_iff.2
  set complex_submonoid : Finset P.L := ((Finset.univ : Finset (M × M)).filter fun rel_index_eq_map_mul_ker => rel_index_eq_map_mul_ker.1 ≠ rel_index_eq_map_mul_ker.2).image
    fun rel_index_eq_map_mul_ker => P.x (.inr rel_index_eq_map_mul_ker.1) 𝓑.t - P.x (.inr rel_index_eq_map_mul_ker.2) 𝓑.t
  set h_loc_19167 : P.L := (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det with h_ne_zero_1236
  set 𝒰 : Finset P.L := dedekind_valuation_condition_1 ∪ matrix_inv_and_det_derivative_formulas ∪ complex_submonoid ∪ {h_loc_19167, 1} ∪ Finset.univ.image hh with h𝒰
  set Ξ : M → Finset P.L := fun i =>
    ((Γ ×ˢ Finset.range L).filter fun exists_valuation_comparison_family => 𝓑.D^[exists_valuation_comparison_family.2 + 1] exists_valuation_comparison_family.1 ≠ 0).image
      (fun exists_valuation_comparison_family => P.x (.inr i) (𝓑.D^[exists_valuation_comparison_family.2] exists_valuation_comparison_family.1)) ∪ DifferentialValuationCut.image (P.x (.inr i)) with h_loc_23822
  refine ⟨h_loc_20171.card, Φ, Γ, 𝒰, h_loc_3831, Ξ, hh, D₁.factorial ^ 2, N, ∅, ?_, ?_, ?_, ?_, ?_, h_arg_10666, h_arg_4341, ?_, ?_,
    by positivity, by positivity, ?_, by simp, ?_⟩
  ·
    have h_le_5021 : (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) := vector_submodule_of_matrix
    have h_le_3413 : h_loc_18232.card ≤ G g * (4 * D₁ + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul h_arg_8919 (by rw [hL])
    have h_le_5278 : cs.card ≤ 2 * g + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : (Finset.univ.image fun b => value_1 (q b) 𝓑.t).card ≤ g :=
        Finset.card_image_le.trans (by simpa using h_loc_8869)
      have h2 : ((Finset.range (Fintype.card 𝓑.sta_100 + 1)).image fun e : ℕ => (e : F)).card ≤ g + 1 :=
        Finset.card_image_le.trans (by simpa using h_loc_8869)
      omega
    have h_le_3969 : DifferentialValuationCut.card ≤ 2 * g + 1 := Finset.card_image_le.trans h_le_5278
    have aev_102 : (Finset.univ.image 𝓑.s).card ≤ g := Finset.card_image_le.trans (by simpa using h_loc_8869)
    have h_loc_2110 : BoundedProjectionData.card ≤ (D₁ ^ 2 + 1) ^ g := by
      refine Finset.card_image_le.trans ((homogeneous_support_card_le h_loc_18302).trans ?_)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left h_arg_11647 2) 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) h_loc_8869)
    have h_cont_19 : h_loc_20171.card ≤ G g * (4 * D₁ + 1) + (2 * g + 1) + g + (D₁ ^ 2 + 1) ^ g := by
      rw [h_mem_2184]
      have := Finset.card_union_le (h_loc_18232 ∪ DifferentialValuationCut ∪ Finset.univ.image 𝓑.s) BoundedProjectionData
      have := Finset.card_union_le (h_loc_18232 ∪ DifferentialValuationCut) (Finset.univ.image 𝓑.s)
      have := Finset.card_union_le h_loc_18232 DifferentialValuationCut
      omega
    have hUc : 𝒰.card ≤ g * (G g * (4 * D₁ + 1)) + g * (2 * g + 1) + g * g + 2 + g := by
      have e1 : dedekind_valuation_condition_1.card ≤ g * (G g * (4 * D₁ + 1)) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM ((Finset.card_filter_le _ _).trans h_le_3413)
      have e2 : matrix_inv_and_det_derivative_formulas.card ≤ g * (2 * g + 1) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM h_le_3969
      have spe_100 : complex_submonoid.card ≤ g * g := by
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_univ, Fintype.card_prod]
        exact Nat.mul_le_mul hM hM
      have finite_prime_condition_of_max_valuation_diff : ({h_loc_19167, 1} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have integral_polynomial_hypothesis_of_aux_conditions : (Finset.univ.image hh).card ≤ g := Finset.card_image_le.trans (by simpa using hM)
      rw [h𝒰]
      have := Finset.card_union_le (dedekind_valuation_condition_1 ∪ matrix_inv_and_det_derivative_formulas ∪ complex_submonoid ∪ {h_loc_19167, 1}) (Finset.univ.image hh)
      have := Finset.card_union_le (dedekind_valuation_condition_1 ∪ matrix_inv_and_det_derivative_formulas ∪ complex_submonoid) {h_loc_19167, 1}
      have := Finset.card_union_le (dedekind_valuation_condition_1 ∪ matrix_inv_and_det_derivative_formulas) complex_submonoid
      have := Finset.card_union_le dedekind_valuation_condition_1 matrix_inv_and_det_derivative_formulas
      omega
    exact (witt_lift_degree_bound h_cont_19 hUc).trans h_le_5021
  ·
    intro f'
    have hf := h_mem_469 f'
    generalize Φ f' = f at hf ⊢
    have h_le_5417 : 2 * g + 1 ≤ G' (g + k) := by omega
    have h_le_6531 : (1 : ℝ) ≤ G' (g + k) := by exact_mod_cast (by omega : 1 ≤ G' (g + k))
    have h_loc_2907 : ∀ {a : ℝ}, a ≤ H → a ≤ (G' (g + k) : ℝ) * (1 + H) := fun ha => le_scaled_one_add ha h_ne_zero_173 h_le_6531
    simp only [h_mem_2184, Finset.mem_union] at hf
    rcases hf with ((hf | hf) | hf) | hf
    ·
      obtain ⟨⟨f₀, m⟩, hfm, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hf₀, hm⟩ := Finset.mem_product.1 hfm
      rw [Finset.mem_range] at hm
      have h_le_7478 : g ≤ G g := (hlt g).le
      have continuous_matrix_eq : (1 : ℝ) ≤ G g := by exact_mod_cast (by have := hlt g; omega : 1 ≤ G g)
      have exists_weighted_homogeneous_monic_relation : DegreeLe_1 P₀ (G g) := ⟨h_loc_18029.degree.1.trans h_le_7478, fun i => (h_loc_18029.degree.2 i).trans h_le_7478⟩
      have h_loc_19600 : height_1 P₀ ≤ G g * (1 + H) := le_scaled_one_add (h_loc_18029.height_le.trans hH) h_ne_zero_173 continuous_matrix_eq
      have hR := h_loc_1631 hInv F K P₀ 𝓑.t y f₀ 𝓑.D (G g) (G g * (1 + H)) h_loc_18029.model 𝓑.derivation_eq exists_weighted_homogeneous_monic_relation h_loc_19600
        (h_arg_3713 f₀ hf₀) m
      simp only at hR
      set R : ℕ := dimension_bound_1^[4] (G g + 1) with h_loc_18331
      have hm' : m + 1 ≤ 4 * D₁ + 1 := by rw [hL] at hm; omega
      have submodule_independence : R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) := differential_field_condition_11
      have log_height_le_of_size_bound : R * (m + 1) ≤ G' (g + k) := by
        calc R * (m + 1) ≤ R * (4 * D₁ + 1) * 1 := by rw [mul_one]; exact Nat.mul_le_mul_left _ hm'
          _ ≤ R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := submodule_independence
      exact submodule_limit_model_mono_1 hR log_height_le_of_size_bound (linear_height_growth_bound h_ne_zero_173 hm' submodule_independence)
    ·
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hf
      have h_mem_1800 : ht c ≤ H ⊔ (g : ℝ) := by
        rcases Finset.mem_union.1 hc with hc | hc
        · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
          exact le_sup_of_le_left ((hq b).2.2 𝓑.t (Or.inl rfl)).2
        · obtain ⟨e', lie_bracket_eq_zero_of_ne, rfl⟩ := Finset.mem_image.1 hc
          rw [Finset.mem_range] at lie_bracket_eq_zero_of_ne
          refine le_sup_of_le_right ((height_nat_cast_1 e').trans ?_)
          exact_mod_cast (by omega : e' ≤ g)
      refine submodule_limit_model_mono_1 (limit_model_sub_const 𝓑.t y c h_mem_1800) (by omega) ?_
      refine sup_le (h_loc_2907 le_rfl) ?_
      exact le_mul_one_add (by exact_mod_cast (by omega : g ≤ G' (g + k))) (Nat.cast_nonneg _) h_ne_zero_173
    ·
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
      have h1 := limit_model_pow_mul h_ne_zero_173 (h_loc_19513.basis a.1).2 (a.2 : ℕ)
      have polynomial_differentiation : (a.2 : ℕ) ≤ g := by
        have := a.2.2; have := h_loc_18029.degree_le_card_standard_monomials a.1; omega
      exact submodule_limit_model_mono_1 h1 (by omega) (h_loc_2907 le_rfl)
    ·
      obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hf
      have hβ := hFH F K 𝓑 P₀ y g H q ModularBranchData matrix_transform_complexity h_loc_19513 hq h_arg_12729 hme_111 e₀ he₀ D β
      refine submodule_limit_model_mono_1 (submodule_limit_of_constant 𝓑.t y _ hβ) (Nat.zero_le _) ?_
      have h_loc_9608 : G (g + D) ≤ G' (g + k) := (h_loc_21843.1 (by omega : g + D ≤ g + D₁)).trans (by omega)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_9608) (by linarith)
  · exact h_arg_8919.trans differential_field_condition_1
  · intro f hf
    refine ⟨h_loc_9189 f ?_, submodule_limit_model_mono_1 (h_arg_3713 f hf) differential_field_condition_1 ?_⟩
    · simp only [h_mem_2184, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, 0), Finset.mem_product.2
        ⟨hf, Finset.mem_range.2 (Nat.succ_pos _)⟩, rfl⟩)))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast differential_field_condition_1) (by linarith)
  ·
    have h_loc_17575 : bombieri_lang_height_conjecture_1 := bombieri_lang_height_conjecture_2
    have h_le_6531 : 1 ≤ G' (g + k) := by omega
    have h_le_2215 : D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) := coordinate_norm_bound_1
    set W : M × Fin h_loc_20171.card → P.L := fun p => P.x (.inr p.1) (Φ p.2) with h_loc_14994
    have hW : ∀ i f (hf : f ∈ h_loc_20171), W (i, h_loc_20171.equivFin ⟨f, hf⟩) = P.x (.inr i) f := fun i f hf => by
      simp [h_loc_14994, hΦ]
    have hinj : ∀ i, Function.Injective (P.x (.inr i)) := fun i => (P.x (.inr i)).toRingHom.injective
    have h_loc_8305 : ∀ i f (hf : f ∈ h_loc_20171), f ≠ 0 → P.x (.inr i) f ≠ 0 ∧
        Quo_100 (G' (g + k)) W (P.x (.inr i) f) := fun i f hf eq_zero_of_rat_mul_integral => by
      refine ⟨(map_ne_zero_iff _ (hinj i)).2 eq_zero_of_rat_mul_integral, ?_⟩
      have h := quot_of_size_of_bounded_aeval W (MvPolynomial.X (i, h_loc_20171.equivFin ⟨f, hf⟩))
        ((h_loc_17575 _ Empty 1 0 0 0).2.2.1 (i, h_loc_20171.equivFin ⟨f, hf⟩))
      rw [MvPolynomial.aeval_X, hW] at h
      exact quotient_size_mono_1 h h_le_6531
    have exc_101 : 𝓑.t - algebraMap F K 0 ∈ h_loc_20171 := by
      simp only [h_mem_2184, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨0, h_loc_8402, rfl⟩)))
    intro u hu
    simp only [h𝒰, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ((((hu | hu) | hu) | hu | hu) | hu)
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      obtain ⟨hf, eq_zero_of_rat_mul_integral⟩ := Finset.mem_filter.1 hf
      exact h_loc_8305 i f (by simp only [h_mem_2184, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hf))) eq_zero_of_rat_mul_integral
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      refine h_loc_8305 i f (by simp only [h_mem_2184, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hf))) ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      refine sub_ne_zero.2 fun h => 𝓑.transcendental ?_
      rw [h]; exact isAlgebraic_algebraMap c
    · obtain ⟨⟨i, l⟩, intermediate_valuation_condition_holds_2, rfl⟩ := Finset.mem_image.1 hu
      have h_ne_21 : i ≠ l := (Finset.mem_filter.1 intermediate_valuation_condition_holds_2).2
      refine ⟨coordinate_sub_ne_zero h_loc_9608 𝓑 P (fun h => h_ne_21 (Sum.inr_injective h)), ?_⟩
      have hb := (h_loc_17575 (M × Fin h_loc_20171.card) Empty 1 1 (MvPolynomial.X (i, h_loc_20171.equivFin ⟨_, exc_101⟩))
        (-MvPolynomial.X (l, h_loc_20171.equivFin ⟨_, exc_101⟩))).2.2.2.2.2.1 ((h_loc_17575 _ Empty 1 0 0 0).2.2.1 _)
        ((h_loc_17575 _ Empty 1 1 (MvPolynomial.X (l, h_loc_20171.equivFin ⟨_, exc_101⟩)) 0).2.2.2.2.1
          ((h_loc_17575 _ Empty 1 0 0 0).2.2.1 _))
      have h := quotient_size_mono_1 (quot_of_size_of_bounded_aeval W _ hb) (by omega : 1 + 1 ≤ G' (g + k))
      rw [map_add, map_neg, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hW, hW, ← sub_eq_add_neg,
        map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, map_zero, sub_zero, sub_zero] at h
      exact h
    · rw [hu]
      refine ⟨embedded_basis_matrix h_loc_9608 h_mem_2241 𝓑 P j, ?_⟩
      have hs : ∀ b, 𝓑.s b ∈ h_loc_20171 := fun b => by simp [h_mem_2184]
      have hb := (h_loc_17575 (M × Fin h_loc_20171.card) 𝓑.sta_100 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun b c => MvPolynomial.X (j c, h_loc_20171.equivFin ⟨_, hs b⟩))
        (fun b c => (h_loc_17575 _ Empty 1 0 0 0).2.2.1 _)
      have h := quotient_size_mono_1 (g' := G' (g + k)) (quot_of_size_of_bounded_aeval W _ hb) (by
        have : Fintype.card 𝓑.sta_100 * (1 + Fintype.card 𝓑.sta_100) ≤ g * (g + 1) := by
          rw [add_comm 1]; exact Nat.mul_le_mul h_loc_8869 (by omega)
        omega)
      have he : (Matrix.of fun b c => MvPolynomial.X (j c, h_loc_20171.equivFin ⟨_, hs b⟩)).map
          (MvPolynomial.aeval (R := ℤ) W) = Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b) := by
        ext b c; simp [hW]
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, he] at h
      exact h
    · rw [hu]
      refine ⟨one_ne_zero, ?_⟩
      have hb := (h_loc_17575 (M × Fin h_loc_20171.card) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      have h := quotient_size_mono_1 (g' := G' (g + k)) (quot_of_size_of_bounded_aeval W _ hb) (Nat.zero_le _)
      simpa using h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨pow_ne_zero _ ((map_ne_zero_iff _ (hinj i)).2 hφ), ?_⟩
      obtain ⟨a₀⟩ := hIdx
      have hs : ∀ b, 𝓑.s b ∈ h_loc_20171 := fun b => by simp [h_mem_2184]
      have commute_adjoin_of_commute_pow : ∀ β ∈ transform_lift_condition_1.support, algebraMap F K (transform_lift_condition_1.coeff β) ∈ h_loc_20171 := fun β hβ => by
        simp only [h_mem_2184, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨β, hβ, rfl⟩)
      let comp_inclusion_injective : (𝓑.sta_100 →₀ ℕ) → M × Fin h_loc_20171.card := fun β =>
        if h : β ∈ transform_lift_condition_1.support then (i, h_loc_20171.equivFin ⟨_, commute_adjoin_of_commute_pow β h⟩) else (i, h_loc_20171.equivFin ⟨_, hs a₀⟩)
      have h := homogeneous_eval_smul_2 h_loc_17575 (P.x (.inr i)) 𝓑.s transform_lift_condition_1 h_loc_18302 W (fun a => (i, h_loc_20171.equivFin ⟨_, hs a⟩)) comp_inclusion_injective
        (fun a => hW i _ _) (fun β hβ => by simp only [comp_inclusion_injective, dif_pos hβ]; exact hW i _ _) p
      refine quotient_size_mono_1 h ?_
      have hp1 : p ≤ D₁.factorial ^ 2 := Nat.div_le_self _ _
      have analytic_norm_bound_eq : D ^ 2 ≤ D₁ ^ 2 := Nat.pow_le_pow_left h_arg_11647 2
      have ten_101 : (D ^ 2 + 1) ^ Fintype.card 𝓑.sta_100 ≤ (D₁ ^ 2 + 1) ^ g :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) h_loc_8869)
      have hcd : Fintype.card 𝓑.sta_100 * D ^ 2 ≤ g * D₁ ^ 2 := Nat.mul_le_mul h_loc_8869 analytic_norm_bound_eq
      calc p * (1 + Fintype.card 𝓑.sta_100 * D ^ 2 + (D ^ 2 + 1) ^ Fintype.card 𝓑.sta_100)
          ≤ D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) := Nat.mul_le_mul hp1 (by omega)
        _ ≤ G' (g + k) := by omega
  ·
    intro i u hu
    simp only [h_loc_23822, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hu
    rcases hu with ⟨⟨f, m⟩, ⟨⟨hf, hm⟩, hm1⟩, rfl⟩ | ⟨f, hf, rfl⟩
    · have hm0 : 𝓑.D^[m] f ≠ 0 := fun h0 => hm1 (by rw [Function.iterate_succ_apply', h0, map_zero])
      have hmem : ∀ m', m' ≤ L → 𝓑.D^[m'] f ≠ 0 → P.x (.inr i) (𝓑.D^[m'] f) ∈ 𝒰 := fun m' hm' h0 => by
        have combine_arithmetic_bounds : (i, 𝓑.D^[m'] f) ∈ (Finset.univ ×ˢ h_loc_18232.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m'), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, h0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, combine_arithmetic_bounds, rfl⟩))))
      refine ⟨hmem m hm.le hm0, ?_, variable_mem_singleton_adjoin P _ _⟩
      simp only [P.partial_coordinate, ↓reduceIte]
      rw [← Function.iterate_succ_apply' 𝓑.D m f]
      exact hmem (m + 1) hm hm1
    · have double_le_scaled_pow : P.x (.inr i) f ∈ 𝒰 := by
        have combine_arithmetic_bounds : (i, f) ∈ (Finset.univ ×ˢ DifferentialValuationCut) := Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, combine_arithmetic_bounds, rfl⟩))))
      refine ⟨double_le_scaled_pow, ?_, variable_mem_singleton_adjoin P _ _⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      simp only [P.partial_coordinate, ↓reduceIte, map_sub, 𝓑.derivation_eq, Derivation.map_algebraMap, sub_zero, map_one]
      simp [h𝒰]
  · intro i; simp [h𝒰]
  · exact constantZero_1
  ·
    intro x z hx hz hU
    haveI : Nonempty M := ⟨j (Classical.arbitrary _)⟩
    have h_mem_1660 : ∀ i, ∀ f ∈ h_loc_20171, f ∈ (x i).1 := fun i f hf => by
      obtain ⟨f', rfl⟩ := h_loc_9189 f hf; exact (hx i).2.2 f'
    have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a =>
      h_mem_1660 i _ (by simp [h_mem_2184])
    have hstab : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1 := fun i => (hx i).2.1.1
    have h_loc_3417 : ∀ i f, f ∈ (x i).1 → P.x (.inr i) f ∈ 𝒰 → value_1 (x i) f ≠ 0 := fun i f hf hu => by
      have h := hz.mem (.inr i) f hf
      simp only [Sum.elim_inr] at h
      rw [← h.2]; exact hU _ hu
    have dif_105 : (Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b)).det ≠ 0 := by
      have hm : ∀ b c, (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)) b c ∈ z.A := fun b c => by
        have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
        simp only [Sum.elim_inr] at h
        exact h.1
      have hd := hU h_loc_19167 (by simp [h𝒰])
      rw [h_ne_zero_1236, (det_mem_and_map_1 z _ hm).2] at hd
      convert hd using 2
      ext b c
      have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
      simp only [Sum.elim_inr] at h
      simp [h.2]
    have h_loc_6016 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ), (∀ i, ∀ f ∈ Γ, w (value_1 (x i) f) ≤ ν) →
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) → (∀ i, 0 < μ i) →
        ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (value_1 (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
          value_1 (x i) (𝓑.D^[m] f) ≠ 0 ∧
            w (value_1 (x i) (𝓑.D^[m + 1] f) / value_1 (x i) (𝓑.D^[m] f)) ≤ μ i := by
      intro w μ ν hΛ h_loc_23570 hμ i f hf
      have h_loc_4093 : ∀ m ≤ L, 𝓑.D^[m] f ∈ h_loc_20171 := fun m hm => by
        simp only [h_mem_2184, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_product.2
          ⟨hf, Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩, rfl⟩)))
      refine ⟨h_mem_1660 i f (by simpa using h_loc_4093 0 (Nat.zero_le _)), hΛ i f hf, fun m hm hm0 => ?_⟩
      have hmem : 𝓑.D^[m] f ∈ (x i).1 := h_mem_1660 i _ (h_loc_4093 m hm.le)
      have dedekind_valuation : P.x (.inr i) (𝓑.D^[m] f) ∈ 𝒰 := by
        have combine_arithmetic_bounds : (i, 𝓑.D^[m] f) ∈ (Finset.univ ×ˢ h_loc_18232.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, hm0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, combine_arithmetic_bounds, rfl⟩))))
      have eva_108 : value_1 (x i) (𝓑.D^[m] f) ≠ 0 := h_loc_3417 i _ hmem dedekind_valuation
      refine ⟨eva_108, ?_⟩
      by_cases h1 : 𝓑.D^[m + 1] f = 0
      · have : value_1 (x i) (𝓑.D^[m + 1] f) = 0 := by
          rw [h1]
          have h0 := ((uniform_number_field_tuple_estimate F K).1 (x i)).choose_spec.2.1 0
          simpa using h0
        rw [this, zero_div, map_zero]; exact (hμ i).le
      · have hu : P.x (.inr i) (𝓑.D^[m] f) ∈ Ξ i := by
          simp only [h_loc_23822, Finset.mem_union]
          exact Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hf, Finset.mem_range.2 hm⟩, h1⟩, rfl⟩)
        have := h_loc_23570 i _ hu
        rwa [compatible_point_specialization hz i hmem (hstab i _ hmem) eva_108, ← Function.iterate_succ_apply' 𝓑.D m f] at this
    have bounded_field_representation_one : ∀ i, value_1 (x i) 1 = 1 := fun i => by
      have h1 := ((uniform_number_field_tuple_estimate F K).1 (x i)).choose_spec.2.1 1
      simpa using h1
    have hTs : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        ∀ i (c : F), c ∈ cs → value_1 (x i) 𝓑.t ≠ c ∧ w (value_1 (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ h_loc_23570 i c hc
      have h_mem_2350 : 𝓑.t - algebraMap F K c ∈ DifferentialValuationCut := Finset.mem_image.2 ⟨c, hc, rfl⟩
      have hmem : 𝓑.t - algebraMap F K c ∈ (x i).1 := h_mem_1660 i _ (by
        simp only [h_mem_2184, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr h_mem_2350)))
      have h_loc_12782 : value_1 (x i) (𝓑.t - algebraMap F K c) = value_1 (x i) 𝓑.t - c := by
        obtain ⟨ψ, hψ, hc', -⟩ := (uniform_number_field_tuple_estimate F K).1 (x i)
        have ht : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have commute_adjoin_of_commute_pow : algebraMap F K c ∈ (x i).1 := (x i).2.1 c
        have e := hψ (⟨_, ht⟩ - ⟨_, commute_adjoin_of_commute_pow⟩)
        rw [map_sub, hψ, hψ, hc'] at e
        exact e.symm
      have double_le_scaled_pow : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ 𝒰 := by
        have combine_arithmetic_bounds : (i, 𝓑.t - algebraMap F K c) ∈ (Finset.univ ×ˢ DifferentialValuationCut) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, h_mem_2350⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, combine_arithmetic_bounds, rfl⟩))))
      have eva_108 := h_loc_3417 i _ hmem double_le_scaled_pow
      have hne' := eva_108
      rw [h_loc_12782] at hne'
      refine ⟨sub_ne_zero.1 hne', ?_⟩
      have hu : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ Ξ i := by
        simp only [h_loc_23822, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨_, h_mem_2350, rfl⟩)
      have hb := h_loc_23570 i _ hu
      have hD1 : 𝓑.D (𝓑.t - algebraMap F K c) = 1 := by
        rw [map_sub, 𝓑.derivation_eq, Derivation.map_algebraMap, sub_zero]
      rw [compatible_point_specialization hz i hmem (hstab i _ hmem) eva_108, h_loc_12782, hD1, bounded_field_representation_one, one_div] at hb
      exact hb
    have h_mem_875 : ∀ b, value_1 (q b) 𝓑.t ∈ cs := fun b =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
    have h_le_8319 : ∀ e ≤ Fintype.card 𝓑.sta_100, ((e : ℕ) : F) ∈ cs := fun e he =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_range.2 (Nat.lt_succ_of_le he), rfl⟩)
    have h_loc_19568 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) →
        ∀ i (c : F), (∃ l ≠ i, c = value_1 (x l) 𝓑.t) ∨ (∃ j, c = value_1 (q j) 𝓑.t) ∨
          (∃ e ≤ Fintype.card 𝓑.sta_100, c = (e : ℕ)) → value_1 (x i) 𝓑.t ≠ c ∧ w (value_1 (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ h_loc_23570 hd i c hc
      rcases hc with ⟨l, hl, rfl⟩ | ⟨b, rfl⟩ | ⟨e, he, rfl⟩
      · have hti : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have core_of_structural_hypotheses : 𝓑.t ∈ (x l).1 := ((hx l).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have h1 := hz.mem (.inr i) _ hti
        have h2 := hz.mem (.inr l) _ core_of_structural_hypotheses
        simp only [Sum.elim_inr] at h1 h2
        have hsub : z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = value_1 (x i) 𝓑.t - value_1 (x l) 𝓑.t := by
          rw [val_sub_1 z h1.1 h2.1, h1.2, h2.2]
        have h_loc_369 : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ 𝒰 := by
          have combine_arithmetic_bounds : (i, l) ∈ (Finset.univ : Finset (M × M)).filter fun rel_index_eq_map_mul_ker => rel_index_eq_map_mul_ker.1 ≠ rel_index_eq_map_mul_ker.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hl h.symm⟩
          simp only [h𝒰, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, combine_arithmetic_bounds, rfl⟩)))
        have eva_108 := hU _ h_loc_369
        rw [hsub] at eva_108
        refine ⟨sub_ne_zero.1 eva_108, ?_⟩
        have := hd i l hl
        rwa [hsub] at this
      · exact hTs w μ h_loc_23570 i _ (h_mem_875 b)
      · exact hTs w μ h_loc_23570 i _ (h_le_8319 e he)
    obtain ⟨c, m, e, h_le_1069, hb⟩ := absolute_value_bound_of_monotone hPG h_mem_504 h_arg_13717 uniform_number_field_tuple_estimate hPow h_le_6322 analytic_polynomial_condition_13 h_mem_1944 h_loc_6143 G h_loc_21843.1 h_arg_9786 𝓑 y H
      q ModularBranchData matrix_transform_complexity Γ g k k' D₀ D₁ g'' height_one_prime_weight h_arg_12121 le_rfl h_lt_1333 h_loc_16587 h_loc_9780 hg1 hg2 le_rfl M P j hM hMg x z
      (fun i => (hx i).2.1) hz hsx dif_105
    have h_le_5689 : 1 ≤ height_one_prime_weight := Nat.one_le_iff_ne_zero.2 (by have := hlt g''; omega)
    have h_loc_21568 : L.factorial ∣ N := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    refine ⟨c, m, e, h_le_1069, fun w μ hw hμ => ⟨fun ν hν _ hΛ h_loc_23570 => ⟨fun i => ?_, fun hd a i => ?_⟩,
      fun hna hS1 hN1 weierstrass_root_parameters => ⟨fun i => ?_, ?_⟩⟩⟩
    ·
      obtain ⟨θ, h_le_5931, h_loc_6551, h_loc_16978, h_le_4186⟩ := h_mem_504 F w L height_one_prime_weight hw
      have h_loc_6483 : Fintype.card Unit ≤ g := by
        have := Fintype.card_pos (α := 𝓑.sta_100); simp; omega
      obtain ⟨S, hS, h_arg_10570⟩ := monotone_valuation_bound hPG h_arg_13717 uniform_number_field_tuple_estimate hPow h_le_6322 analytic_polynomial_condition_13 h_mem_1944 G h_loc_21843.1 𝓑 q ModularBranchData matrix_transform_complexity Γ g k' D₀ D₁
        h_arg_12121 le_rfl h_lt_1333 Unit (fun _ => x i) h_loc_6483 (fun _ => hstab i) w (fun _ => μ i) ν θ
        (fun _ => hμ i) hν h_le_5931 h_loc_6551 h_loc_16978 (fun _ => h_loc_6016 w μ ν hΛ h_loc_23570 hμ i) (by
          intro u c hc
          rcases hc with ⟨l, hl, -⟩ | ⟨b, rfl⟩ | ⟨e', lie_bracket_eq_zero_of_ne, rfl⟩
          · exact absurd (Subsingleton.elim l u) hl
          · exact hTs w μ h_loc_23570 i _ (h_mem_875 b)
          · exact hTs w μ h_loc_23570 i _ (h_le_8319 e' lie_bracket_eq_zero_of_ne))
      have h_loc_19852 := homogeneous_filtration_bound w S (μ i) ν θ (fun α ρ l a => hS α ρ l a) h_loc_18302
        (fun a => value_1 (x i) (𝓑.s a)) (h_arg_10570 _ h_mem_2438)
      have h_loc_23247 : ∀ a, z.val (exi_110 P (.inr i) a) = value_1 (x i) (𝓑.s a) := fun a => by
        have h := hz.mem (.inr i) _ (hsx i a)
        simp only [Sum.elim_inr] at h
        exact h.2
      have com_102 : z.val (hh i) = MvPolynomial.aeval (fun a => value_1 (x i) (𝓑.s a)) transform_lift_condition_1 ^ p := by
        simp only [h_loc_12741]
        rw [compatible_point_evaluation_bound uniform_number_field_tuple_estimate hz i (hsx i) transform_lift_condition_1 p]
        simp_rw [h_loc_23247]
      rw [com_102, map_pow]
      rw [map_pow, h_loc_2611] at h_loc_19852
      have h_loc_14414 : θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) ≤ θ ^ height_one_prime_weight :=
        pow_le_pow_right₀ h_le_5931 (hg2.trans (hlt g'').le)
      have hρ : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) ≤ ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ hkk')
      have hν' : ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hν hρ
      have h_ne_zero_748 : 0 ≤ μ i ^ (D₁.factorial ^ 2) := pow_nonneg (hμ i).le _
      have h_loc_1358 : 0 ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := h_loc_19852
        _ ≤ (max 1 (w (N : F)) * max 1 (w (N : F)⁻¹)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) := by
            gcongr
            · exact h_loc_14414.trans (by simpa [hN] using h_le_4186)
    · exact (hb w μ hw hμ).1 ν hν (h_loc_6016 w μ ν hΛ h_loc_23570 hμ) (h_loc_19568 w μ h_loc_23570 hd) a i
    ·
      have coefficient_norm_4 : w (L.factorial : F) = 1 := absolute_value_divisor_eq_one w hna h_loc_21568 hN1
      have hc1 : ∀ β, w (transform_lift_condition_1.coeff β) ≤ 1 := fun β =>
        h_le_73 w L hna hS1 coefficient_norm_4 e₀ he₀ D β (by rw [hL]; omega)
      have := integral_point_evaluation uniform_number_field_tuple_estimate hz i (hsx i) w hna h_loc_18302 hc1 (hμ i).le (weierstrass_root_parameters i) p
      rwa [h_loc_2611] at this
    · have coefficient_norm_4 : w (L.factorial : F) = 1 := absolute_value_divisor_eq_one w hna h_loc_21568 hN1
      exact (hb w μ hw hμ).2 hna (fun e' lie_bracket_eq_zero_of_ne D' β hD' => h_le_73 w L hna hS1 coefficient_norm_4 e' lie_bracket_eq_zero_of_ne D' β (by rw [hL]; omega))
        weierstrass_root_parameters

end Corollaries_1.Curves_1
