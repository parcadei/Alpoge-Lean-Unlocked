module

public import P.HomogeneousGradientEstimate_M15530

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace FiniteMatrixOperators.DisjointConjugateSupports

open Matrix

theorem exists_integral_derivation_witness {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ threshold_subspace_1 : Matrix (Fin g) (Fin g) ℤ, IsUnit threshold_subspace_1.det ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → integral_matrix_weight threshold_subspace_1 Y ≤ integral_matrix_weight U Y := by
  obtain ⟨l, hl, hei_109⟩ := exists_pos_lower_bound_quadratic_form hY
  set m0 := min l 1 with hm0
  have h_lt_476 : 0 < m0 := lt_min hl one_pos
  have h_le_1838 : m0 ≤ 1 := min_le_right _ _
  have h_loc_22927 : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ i, m0 ≤ congr U Y i i := by
    intro U hU i
    rw [congruence_entry_eq_dot_product]
    have h1 := homogeneous_gradient_norm_sq_bound hU i
    have h2 := hei_109 (homogeneous_gradient_estimate U i)
    have h3 : m0 ≤ l := min_le_left _ _
    nlinarith
  set L := m0 ^ g with hL
  have h_loc_11313 : 0 < L := pow_pos h_lt_476 g
  have key : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ j, congr U Y j j * L ≤ integral_matrix_weight U Y := by
    intro U hU j
    rw [integral_matrix_weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply mul_le_mul_of_nonneg_left _ (congr_diag_pos hY hU j).le
    calc L = m0 ^ g := rfl
      _ ≤ m0 ^ (Finset.univ.erase j).card := by
        apply pow_le_pow_of_le_one h_lt_476.le h_le_1838
        calc (Finset.univ.erase j).card ≤ Finset.univ.card := Finset.card_erase_le
          _ = g := by simp
      _ = ∏ _i ∈ Finset.univ.erase j, m0 := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ Finset.univ.erase j, congr U Y i i :=
        Finset.prod_le_prod₀ (fun _ _ => h_lt_476.le) (fun i _ => h_loc_22927 U hU i)
  set K : ℤ := ⌈integral_matrix_weight 1 Y / L / l⌉ with hK
  have bound : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → integral_matrix_weight U Y ≤ integral_matrix_weight 1 Y →
      ∀ k j, U k j ∈ Set.Icc (-K) K := by
    intro U hU hP k j
    have h1 : congr U Y j j ≤ integral_matrix_weight 1 Y / L := by
      rw [le_div_iff₀ h_loc_11313]; exact (key U hU j).trans hP
    have h2 : homogeneous_gradient_estimate U j ⬝ᵥ homogeneous_gradient_estimate U j ≤ integral_matrix_weight 1 Y / L / l := by
      rw [le_div_iff₀ hl]
      have := hei_109 (homogeneous_gradient_estimate U j)
      rw [congruence_entry_eq_dot_product] at h1
      linarith
    have h3 : |(U k j : ℝ)| ≤ (K : ℝ) := by
      have a := abs_int_cast_le_sq_1 (U k j)
      have b := gradient_component_sq_le_dot_self U j k
      have c := Int.le_ceil (integral_matrix_weight 1 Y / L / l)
      simp only [homogeneous_gradient_estimate] at b
      linarith
    have h4 : |U k j| ≤ K := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    exact abs_le.mp h4
  let S : Set (Matrix (Fin g) (Fin g) ℤ) := {U | IsUnit U.det ∧ integral_matrix_weight U Y ≤ integral_matrix_weight 1 Y}
  have hfin : S.Finite := by
    have height_bound_scaled_monomial : (Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Set.Icc (-K) K).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine height_bound_scaled_monomial.subset ?_
    intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro k j
    exact bound U hU.1 hU.2 k j
  have h_loc_20897 : (1 : Matrix (Fin g) (Fin g) ℤ) ∈ S := ⟨by simp, le_rfl⟩
  obtain ⟨threshold_subspace_1, h_loc_10578, stable_subspace_of_commuting_span⟩ := Set.exists_min_image S (fun U => integral_matrix_weight U Y) hfin ⟨1, h_loc_20897⟩
  refine ⟨threshold_subspace_1, h_loc_10578.1, fun U hU => ?_⟩
  by_cases h : integral_matrix_weight U Y ≤ integral_matrix_weight 1 Y
  · exact stable_subspace_of_commuting_span U ⟨hU, h⟩
  · exact (stable_subspace_of_commuting_span 1 h_loc_20897).trans (le_of_not_ge h)

theorem minimal_weight_pair_bound {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (stable_subspace_of_commuting_span : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → integral_matrix_weight U Y ≤ integral_matrix_weight V Y)
    (i j : Fin g) (hij : i ≠ j) : 2 * |congr U Y i j| ≤ congr U Y i i := by
  have step : ∀ s : ℤ, s ^ 2 = 1 → 0 ≤ 2 * (s : ℝ) * congr U Y i j + congr U Y i i := by
    intro s hs
    have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
    set V := updateCol U j (fun k => U k j + s • U k i) with h_arg_13208
    have hV : IsUnit V.det := by
      rw [h_arg_13208, det_updateCol_add_smul_self U hij.symm s]; exact hU
    have h_ne_207 : ∀ k, k ≠ j → homogeneous_gradient_estimate V k = homogeneous_gradient_estimate U k := by
      intro k hk; ext m; simp [h_arg_13208, homogeneous_gradient_estimate, updateCol_apply, hk]
    have h_loc_22519 : homogeneous_gradient_estimate V j = homogeneous_gradient_estimate U j + (s : ℝ) • homogeneous_gradient_estimate U i := by
      ext m; simp [h_arg_13208, homogeneous_gradient_estimate, updateCol_apply]
    have hdiag : ∀ k, k ≠ j → congr V Y k k = congr U Y k k := by
      intro k hk; rw [congruence_entry_eq_dot_product, congruence_entry_eq_dot_product, h_ne_207 k hk]
    have h_loc_15441 : congr V Y j j =
        congr U Y j j + 2 * (s : ℝ) * congr U Y i j + (s : ℝ) ^ 2 * congr U Y i i := by
      rw [congruence_entry_eq_dot_product, congruence_entry_eq_dot_product, congruence_entry_eq_dot_product, congruence_entry_eq_dot_product, h_loc_22519]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [hermitian_dot_mul_vec_comm hY.1 (homogeneous_gradient_estimate U j) (homogeneous_gradient_estimate U i)]
      ring
    have hP := stable_subspace_of_commuting_span V hV
    rw [integral_matrix_weight, integral_matrix_weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hP
    have h_mem_588 : ∏ k ∈ Finset.univ.erase j, congr V Y k k = ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_congr rfl fun k hk => hdiag k (Finset.ne_of_mem_erase hk)
    rw [h_mem_588] at hP
    have hpos : 0 < ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_pos fun k _ => congr_diag_pos hY hU k
    have h1 := le_of_mul_le_mul_right hP hpos
    rw [h_loc_15441, hs'] at h1
    linarith
  have a := step 1 (by norm_num)
  have b := step (-1) (by norm_num)
  push_cast at a b
  rcases abs_cases (congr U Y i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem congr_submatrix_apply {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) (i j : Fin g) :
    congr (U.submatrix id σ) Y i j = congr U Y (σ i) (σ j) := by
  rw [congruence_entry_eq_dot_product, congruence_entry_eq_dot_product]
  rfl

theorem is_unit_det_permute_columns {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (σ : Equiv.Perm (Fin g)) : IsUnit (U.submatrix id σ).det := by
  rw [det_permute']
  exact (Units.isUnit _).map (Int.castRingHom ℤ) |>.mul hU

theorem matrix_weight_permute_columns {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) : integral_matrix_weight (U.submatrix id σ) Y = integral_matrix_weight U Y := by
  simp only [integral_matrix_weight, congr_submatrix_apply]
  exact Equiv.prod_comp σ (fun i => congr U Y i i)

end FiniteMatrixOperators.DisjointConjugateSupports
