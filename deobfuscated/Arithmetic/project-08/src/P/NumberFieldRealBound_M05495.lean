module

public import P.DimensionDegreeBound_M83363
public import P.HeightMulLe_M31838

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Real AbcStatement_1 Height Corollaries_1.is_local_equation_pair Corollaries_1.DedekindExtensions_1

variable {K : Type} [Field K] [NumberField K] {M : ℕ}

private lemma height_sub_le (x y : K) : ht (x - y) ≤ ht x + ht y + 1 :=
  (height_sub_le_1 x y).trans (by linarith [log_two_lt_d9])

private lemma sum_pairwise_difference_heights_le (f : Fin M → K) :
    ∑ p : Fin M × Fin M, ht (f p.1 - f p.2) ≤ 2 * M * finite_tuple_height f + M ^ 2 := by
  calc ∑ p : Fin M × Fin M, ht (f p.1 - f p.2)
      ≤ ∑ p : Fin M × Fin M, (ht (f p.1) + ht (f p.2) + 1) :=
        Finset.sum_le_sum fun p _ ↦ height_sub_le _ _
    _ = 2 * M * finite_tuple_height f + M ^ 2 := by
        simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          finite_tuple_height, ← Finset.mul_sum]
        ring

private lemma tuple_height_change_basis_le (e e' : Fin M → K) :
    ∑ j, ht (pair_product_coordinates e e' j) ≤
      (2 * M + 1) * (finite_tuple_height e + finite_tuple_height e') + 2 * M ^ 2 := by
  simp only [pair_product_coordinates, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h := sum_pairwise_difference_heights_le e
  have h' := sum_pairwise_difference_heights_le e'
  simp only [finite_tuple_height] at h h' ⊢
  linarith

private lemma coordinate_height_le (e : Fin M → K) (x : K) :
    ∑ l, ht (witt_coordinate_lift_of_vector_1 e x l) ≤ (M + 1) * ht x + finite_tuple_height e + M := by
  simp only [witt_coordinate_lift_of_vector_1, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  calc ht x + ∑ a, ht (x - e a) ≤ ht x + ∑ a, (ht x + ht (e a) + 1) := by
        gcongr with a
        exact height_sub_le _ _
    _ = (M + 1) * ht x + finite_tuple_height e + M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, finite_tuple_height]
        ring

private lemma log_abs_number_field_discr_nonneg_1 : 0 ≤ log |(discr K : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem number_field_real_bound_1 : real_height_condition_2 := by
  intro hlo_133 h_loc_18716 G M t hM hG K _ _ e e' T hK he lie_bracket_eq_zero_of_ne hT
  have h_le_8841 : 2 * M ^ 2 + 3 * M + 2 ≤ dimension_degree_bound M t := Nat.le_add_left _ _
  obtain ⟨x, h_loc_6446, hx, hS⟩ :=
    hlo_133 G (dimension_degree_bound M t) M K e e' T hG h_le_8841 (by rw [hK]; omega) hT
  refine ⟨x, h_loc_6446, hx, ?_⟩
  have hE := h_loc_18716 M K e e' x _ hM he lie_bracket_eq_zero_of_ne hx hS
  have exh_100 : ∀ y : K, logHeight₁ y = 2 * ht y := fun y ↦ by
    rw [ht, hK, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  simp only [exh_100, ← Finset.mul_sum, hK, Nat.cast_ofNat] at hE
  have hP := tuple_height_change_basis_le e e'
  have hQ := coordinate_height_le e x
  set S := ht x + finite_tuple_height e + finite_tuple_height e'
  set A := ∑ j, ht (pair_product_coordinates e e' j) + ∑ l, ht (witt_coordinate_lift_of_vector_1 e x l)
  set L := log |(discr K : ℝ)|
  have hL : 0 ≤ L := log_abs_number_field_discr_nonneg_1
  have hS0 : 0 ≤ S := by
    have := ht_nonneg_of_number_field x
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ ht_nonneg_of_number_field (e a)
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ ht_nonneg_of_number_field (e' a)
    simp only [S, finite_tuple_height]
    linarith
  have hA : A ≤ (2 * M + 2) * S + (2 * M ^ 2 + M) := by
    have := ht_nonneg_of_number_field x
    have : 0 ≤ finite_tuple_height e' := Finset.sum_nonneg fun a _ ↦ ht_nonneg_of_number_field (e' a)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have hg : (dimension_degree_bound M t : ℝ) = (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2) := by
    simp [dimension_degree_bound]
  have mem_base_of_mem_dvr_localizations : (0 : ℝ) < t + 1 := by positivity
  have hg1 : (0 : ℝ) < dimension_degree_bound M t + 1 := by positivity
  have h1 : A / (dimension_degree_bound M t + 1) ≤ S / (t + 1) + 1 := by
    rw [div_le_iff₀ hg1]
    have hSt : S / (t + 1) * ((2 * M + 2) * (t + 1)) = (2 * M + 2) * S := by
      field_simp
    have : S / (t + 1) * ((2 * M + 2) * (t + 1)) ≤ S / (t + 1) * (dimension_degree_bound M t + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hg]; nlinarith) (by positivity)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have h2 : L / (dimension_degree_bound M t + 1) ≤ L / (t + 1) :=
    div_le_div_of_nonneg_left hL mem_base_of_mem_dvr_localizations (by rw [hg]; nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hsplit : 1 / ((dimension_degree_bound M t : ℝ) + 1) * (2 * ∑ j, ht (pair_product_coordinates e e' j) +
      2 * ∑ l, ht (witt_coordinate_lift_of_vector_1 e x l)) = 2 * (A / (dimension_degree_bound M t + 1)) := by
    simp only [A]; ring
  have hgoal : 1 / ((t : ℝ) + 1) * (ht x + finite_tuple_height e + finite_tuple_height e' + L) =
      S / (t + 1) + L / (t + 1) := by
    simp only [S]; ring
  have h_le_422 : (0 : ℝ) ≤ G (dimension_degree_bound M t) := Nat.cast_nonneg _
  have hL' : 0 ≤ L / (t + 1) := div_nonneg hL mem_base_of_mem_dvr_localizations.le
  rw [hgoal]
  push_cast
  linarith

end Corollaries_1.ArithmeticHeights_1
