module
public import P.PolynomialCutoff_M19553

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix RealPolynomialCoordinates

private theorem exists_uniform_diagonal_lower_bound {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ k, δ ≤ integral_matrix_transform_1 Y U k k := by
  obtain ⟨ε, hε, hle⟩ := exists_positive_lattice_lower_bound hY
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun U hU k ↦ ?_⟩
  have hcol : (fun i ↦ U i k) ≠ 0 := by
    intro h
    exact hU.ne_zero (det_eq_zero_of_column_eq_zero k fun i ↦ congrFun h i)
  rw [integral_matrix_transform_apply]
  exact (min_le_left _ _).trans (hle _ hcol)

private theorem finite_integral_transforms_of_product_bound {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    (P : ℝ) :
    {U : Matrix (Fin g) (Fin g) ℤ | IsUnit U.det ∧ ∏ i, integral_matrix_transform_1 Y U i i ≤ P}.Finite := by
  obtain ⟨δ, hδ, hδ1, hle⟩ := exists_uniform_diagonal_lower_bound hY
  obtain ⟨K, hK⟩ := integer_coordinates_bounded_of_quadratic_bound hY (P / δ ^ g)
  refine (Set.finite_Icc (-(fun _ _ ↦ K) : Fin g → Fin g → ℤ) (fun _ _ ↦ K)).subset ?_
  rintro (U : Matrix (Fin g) (Fin g) ℤ) ⟨hU, hP⟩
  have hentry : ∀ k, integral_matrix_transform_1 Y U k k ≤ P / δ ^ g := by
    intro k
    rw [le_div_iff₀ (pow_pos hδ g)]
    have h1 : δ ^ g ≤ ∏ i ∈ Finset.univ.erase k, integral_matrix_transform_1 Y U i i := by
      calc δ ^ g ≤ δ ^ (Finset.univ.erase k).card :=
            pow_le_pow_of_le_one hδ.le hδ1 (Finset.card_erase_le.trans (by simp))
        _ = ∏ i ∈ Finset.univ.erase k, δ := (Finset.prod_const δ).symm
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) (fun i _ ↦ hle U hU i)
    calc integral_matrix_transform_1 Y U k k * δ ^ g
        ≤ integral_matrix_transform_1 Y U k k * ∏ i ∈ Finset.univ.erase k, integral_matrix_transform_1 Y U i i :=
          mul_le_mul_of_nonneg_left h1 (hδ.le.trans (hle U hU k))
      _ = ∏ i, integral_matrix_transform_1 Y U i i :=
          Finset.mul_prod_erase Finset.univ (fun i ↦ integral_matrix_transform_1 Y U i i) (Finset.mem_univ k)
      _ ≤ P := hP
  have hb : ∀ i k, |U i k| ≤ K := fun i k ↦
    hK (fun i ↦ U i k) (by have := hentry k; rwa [integral_matrix_transform_apply] at this) i
  refine Set.mem_Icc.2 ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩
  · simpa using (abs_le.1 (hb i k)).1
  · exact (abs_le.1 (hb i k)).2

private theorem shear_diagonal_formula {g : ℕ} {G : Matrix (Fin g) (Fin g) ℝ}
    (hG : Gᵀ = G) {i j : Fin g} (hij : i ≠ j) (c : ℤ) (k : Fin g) :
    integral_matrix_transform_1 G (transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
  have hji : G j i = G i j := by simpa using congrFun (congrFun hG i) j
  rw [integral_matrix_transform_apply]
  split_ifs with hk
  · subst hk
    have hcol : (fun l ↦ ((transvection i k c l k : ℤ) : ℝ)) =
        Pi.single k 1 + (c : ℝ) • Pi.single i 1 := by
      funext l
      by_cases hl : l = k
      · subst hl
        simp [transvection, hij]
      · by_cases hli : l = i
        · subst hli
          simp [transvection, hl]
        · simp [transvection, one_apply, hl, hli, Ne.symm hli]
    rw [hcol]
    simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, dotProduct_smul,
      smul_dotProduct, mulVec_single_one, single_dotProduct, col_apply, smul_eq_mul, one_mul]
    rw [hji]
    ring
  · have hcol : (fun l ↦ ((transvection i j c l k : ℤ) : ℝ)) = Pi.single k 1 := by
      funext l
      simp [transvection, one_apply, Pi.single_apply, Ne.symm hk]
    rw [hcol]
    simp

private theorem exists_reduced_integral_transform {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) {U₀ : Matrix (Fin g) (Fin g) ℤ} (hU₀ : IsUnit U₀.det) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∏ i, integral_matrix_transform_1 Y U i i ≤ ∏ i, integral_matrix_transform_1 Y U₀ i i ∧
        ∀ i j, i ≠ j → 2 * |integral_matrix_transform_1 Y U i j| ≤ integral_matrix_transform_1 Y U i i := by
  have hfin := finite_integral_transforms_of_product_bound hY (∏ i, integral_matrix_transform_1 Y U₀ i i)
  obtain ⟨U, h_mem_1572, stable_subspace_of_commuting_span⟩ := hfin.toFinset.exists_min_image (fun U ↦ ∏ i, integral_matrix_transform_1 Y U i i)
    ⟨U₀, hfin.mem_toFinset.2 ⟨hU₀, le_rfl⟩⟩
  obtain ⟨hU, h_le_5373⟩ := hfin.mem_toFinset.1 h_mem_1572
  refine ⟨U, hU, h_le_5373, fun i j hij ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h_loc_9330 : (integral_matrix_transform_1 Y U).PosDef := pos_def_integral_transform hY hU
  have h_le_3485 : (integral_matrix_transform_1 Y U)ᵀ = integral_matrix_transform_1 Y U := by
    have := h_loc_9330.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set G := integral_matrix_transform_1 Y U with h_loc_7129
  set c : ℤ := if 0 ≤ G i j then -1 else 1 with hc
  have combine_polynomial_atlases : 2 * (c : ℝ) * G i j = -(2 * |G i j|) := by
    rw [hc]
    split_ifs with h
    · rw [abs_of_nonneg h]; push_cast; ring
    · rw [abs_of_neg (not_le.1 h)]; push_cast; ring
  have nor_101 : (c : ℝ) ^ 2 = 1 := by
    rw [hc]; split_ifs <;> norm_num
  have hU' : IsUnit (U * transvection i j c).det := by
    rw [det_mul, det_transvection_of_ne _ _ hij, mul_one]
    exact hU
  have hdiag : ∀ k, integral_matrix_transform_1 Y (U * transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
    intro k
    rw [integral_transform_mul]
    exact shear_diagonal_formula h_le_3485 hij c k
  have h_lt_447 : integral_matrix_transform_1 Y (U * transvection i j c) j j < G j j := by
    simp only [hdiag, ↓reduceIte, combine_polynomial_atlases, nor_101]
    linarith
  have h_mem_588 : ∏ k ∈ Finset.univ.erase j, integral_matrix_transform_1 Y (U * transvection i j c) k k =
      ∏ k ∈ Finset.univ.erase j, G k k :=
    Finset.prod_congr rfl fun k hk ↦ by simp [hdiag, Finset.ne_of_mem_erase hk]
  have hpos : 0 < ∏ k ∈ Finset.univ.erase j, G k k := Finset.prod_pos fun k _ ↦ h_loc_9330.diag_pos
  have hlt' : ∏ k, integral_matrix_transform_1 Y (U * transvection i j c) k k < ∏ k, G k k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun k ↦ G k k) (Finset.mem_univ j), h_mem_588]
    exact mul_lt_mul_of_pos_right h_lt_447 hpos
  have hmem : U * transvection i j c ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨hU', hlt'.le.trans h_le_5373⟩
  exact absurd (stable_subspace_of_commuting_span _ hmem) (not_le.2 hlt')


theorem matrix_polynomial_estimate_1 : genus_growth_preserves_polynomial_bound := by
  intro C hC g
  obtain ⟨h_lt_213, hA⟩ := hC g
  refine ⟨by unfold genus_growth_bound_1; positivity, fun Y hY ↦ ?_⟩
  obtain ⟨U₀, hU₀, h_arg_4753⟩ := hA Y hY
  obtain ⟨U₁, hU₁, h_arg_8799, h_loc_10644⟩ := exists_reduced_integral_transform hY hU₀
  set σ := Tuple.sort (fun i ↦ integral_matrix_transform_1 Y U₁ i i)
  have hU : IsUnit (U₁.submatrix id σ).det := by
    rw [det_permute']
    exact IsUnit.mul (by simp) hU₁
  refine ⟨U₁.submatrix id σ, hU, ?_⟩
  have hY' : integral_matrix_transform_1 Y (U₁.submatrix id σ) = (integral_matrix_transform_1 Y U₁).submatrix σ σ :=
    integral_transform_submatrix Y U₁ σ
  change (∀ i j, i ≤ j →
      integral_matrix_transform_1 Y (U₁.submatrix id σ) i i ≤ integral_matrix_transform_1 Y (U₁.submatrix id σ) j j) ∧
    (∀ i j, i < j →
      2 * |integral_matrix_transform_1 Y (U₁.submatrix id σ) i j| ≤ integral_matrix_transform_1 Y (U₁.submatrix id σ) i i) ∧
    ∀ m : Fin g → ℝ, 1 / (C g * (g.factorial * g + 1)) *
      ∑ i, integral_matrix_transform_1 Y (U₁.submatrix id σ) i i * m i ^ 2 ≤
        m ⬝ᵥ integral_matrix_transform_1 Y (U₁.submatrix id σ) *ᵥ m
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun m ↦ ?_⟩
  · rw [hY']
    exact Tuple.monotone_sort (fun i ↦ integral_matrix_transform_1 Y U₁ i i) hij
  · rw [hY']
    exact h_loc_10644 (σ i) (σ j) (σ.injective.ne hij.ne)
  · have height_bound_prod : ∏ i, integral_matrix_transform_1 Y (U₁.submatrix id σ) i i ≤
        C g * (integral_matrix_transform_1 Y (U₁.submatrix id σ)).det := by
      rw [det_integral_transform_of_unit_1 Y hU, hY']
      calc ∏ i, (integral_matrix_transform_1 Y U₁).submatrix σ σ i i = ∏ i, integral_matrix_transform_1 Y U₁ i i :=
            Equiv.prod_comp σ (fun i ↦ integral_matrix_transform_1 Y U₁ i i)
        _ ≤ _ := h_arg_8799.trans h_arg_4753
    have h := diagonal_sum_le_quadratic_form (pos_def_integral_transform hY hU) h_lt_213 height_bound_prod m
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h
      _ = _ := by ring

end w_arith.AbelianHeights_1
