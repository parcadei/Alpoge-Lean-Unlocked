module
public import P.UniformBasisBound_M24525
public import P.LeJumpOfLeIterate_M54223

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {s : WeightedBasisData} {b : ℕ}

theorem MarkedLineFamily.elliptic_relation_descent (hG : Num_100 G) (hs : s.UniformBasisBound b) (Λ : Set (MarkedLineFamily s)) : Nat.card Λ ≤ jump_1 G b := by
  have hs₀ : s.UniformBasisBound (G^[0] b) := hs
  have hD : Nat.card (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) ≤ G^[6] b :=
    hG.card_fin_le_iterate (polynomial_index_le_iterate hG (i := 2) (hG.hei_100 2 hs.model.prime_matrix_condition_of_siegel_geometry) (hG.exists_uniform_auxiliary_threshold (i := 0) (by norm_num)))
  have hL : Nat.card s.polynomial_family_index_1 ≤ G^[4] b := hs₀.card_polynomial_index_le_2 hG
  have hE : Nat.card (dimension_indexed_polynomial_indices s.σ.g → Fin s.scaled_genus_degree_succ) ≤ G^[12] b := hs₀.card_polynomial_index_functions_le hG
  have hN : Nat.card (Fin (s.unimodular_tuple_pair_height_weight + 1)) ≤ G^[21] b := hG.card_fin_le_iterate (hG.step_succ_le_step (hs₀.pair_weight_le_iterate hG))
  have h_loc_22129 : Nat.card (Fin (two_mul_sub_one_mul_pred s.σ.g 4) → s.polynomial_family_index_1) ≤ G^[7] b :=
    hG.card_fun_le_iterate_succ hD (hG.up hL (by norm_num))
  have h_le_5933 : Nat.card (Fin (two_mul_sub_one_mul_pred s.σ.g 4) → dimension_indexed_polynomial_indices s.σ.g → Fin s.scaled_genus_degree_succ) ≤ G^[13] b :=
    hG.card_fun_le_iterate_succ (hG.up hD (by norm_num)) hE
  have h_le_3544 : Nat.card (Fin (two_mul_sub_one_mul_pred s.σ.g 4) → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → dimension_indexed_polynomial_indices s.σ.g → Fin s.scaled_genus_degree_succ) ≤
      G^[14] b :=
    hG.card_fun_le_iterate_succ (hG.up hD (by norm_num)) h_le_5933
  have h_le_5208 : Nat.card (Fin (two_mul_sub_one_mul_pred s.σ.g 4) → Fin (s.unimodular_tuple_pair_height_weight + 1)) ≤ G^[22] b :=
    hG.card_fun_le_iterate_succ (hG.up hD (by norm_num)) hN
  have hB : ∀ {j : ℕ}, Nat.card Bool ≤ G^[j + 1] b := hG.card_bool_le_iterate
  have h_loc_3035 := hG.card_prod_finset_le (hB (j := 26)) <| hG.card_prod_finset_le (hB (j := 25)) <|
    hG.card_prod_finset_le (hG.up (hG.card_set_le_iterate hL) (j := 25) (by norm_num)) <|
    hG.card_prod_finset_le (hG.up h_loc_22129 (j := 24) (by norm_num)) <| hG.card_prod_finset_le (hG.up h_le_5933 (j := 23) (by norm_num)) <|
    hG.card_prod_finset_le (hG.up h_le_3544 (j := 22) (by norm_num)) h_le_5208
  have hinj : Function.Injective
      (fun t : MarkedLineFamily s => (t.infinite, t.good, t.lines, t.line, t.exists_polynomial_gl_curve_of_nilpotent, t.exists_smooth_cutoff_ball, t.index)) := fun t t' h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    exact MarkedLineFamily.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact hG.le_jump_of_le_iterate (n := 28) (by norm_num) (hG.card_subtype_le_iterate (· ∈ Λ) (hG.card_le_iterate_of_injective hinj h_loc_3035))

theorem MarkedLineFamily.uniform_basis_bound_chart (hG : Num_100 G) (hs : s.UniformBasisBound b) (Λ : Set (MarkedLineFamily s)) {A : ℕ} (hA : A ≤ b)
    (pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) : (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot).UniformBasisBound (jump_1 G b) := by
  have hs₀ : s.UniformBasisBound (G^[0] b) := hs
  exact ⟨hG.le_jump_of_le_iterate (n := 0) (by norm_num) hA, fun f l =>
    hG.le_jump_of_le_iterate (n := 20) (by norm_num) ((Fin.is_le (f.1.index l)).trans (hs₀.pair_weight_le_iterate hG))⟩

variable {R : ℕ}

theorem weighted_basis_index.card_le_jump_of_uniform_basis_bound (hG : Num_100 G) (hs : s.UniformBasisBound b) (τ : weighted_basis_index s R) : Nat.card τ.2.1 ≤ jump_1 G b :=
  hG.le_jump_of_le_iterate (n := 1) (by norm_num)
    (hG.card_subtype_le_iterate (· ∈ τ.2.1) (hG.card_prod_finset_le (i := 0) hs.model.exists_curve_derivation_bound hs.model.exists_curve_derivation_bound))

theorem weighted_basis_index.fiber_card_mul_image_card_le (hG : Num_100 G) (hs : s.UniformBasisBound b) (hR : R ≤ b) (τ : weighted_basis_index s R) :
    Nat.card τ.2.2 ≤ jump_1 G b := by
  have hs₀ : s.UniformBasisBound (G^[0] b) := hs
  have hr : Nat.card (Fin s.β.r) ≤ G^[0] b := hG.card_fin_le_iterate hs.branch.values
  have hR₁ : Nat.card (Fin (R + 1)) ≤ G^[1] b := hG.card_fin_le_iterate (hG.step_succ_le_step (i := 0) hR)
  have h_le_3359 : Nat.card (Fin s.β.r → Fin (R + 1)) ≤ G^[2] b := hG.card_fun_le_iterate_succ (hG.up hr (by norm_num)) hR₁
  have h_le_8208 : Nat.card (Fin s.β.r → Fin s.β.r → Fin (R + 1)) ≤ G^[3] b :=
    hG.card_fun_le_iterate_succ (hG.up hr (by norm_num)) h_le_3359
  have h_le_6543 : Nat.card (arithmetic_index_space s.β.r R) ≤ G^[6] b :=
    hG.card_prod_finset_le (hG.card_bool_le_iterate (i := 4)) <|
      hG.card_prod_finset_le (hG.card_set_le_iterate (hs₀.card_admissible_support_le hG)) (hG.card_prod_finset_le h_le_8208 h_le_8208)
  exact hG.le_jump_of_le_iterate (n := 6) (by norm_num) (hG.card_subtype_le_iterate (· ∈ τ.2.2) h_le_6543)

theorem weighted_basis_index.uniform_basis_bound_chart (hG : Num_100 G) (hs : s.UniformBasisBound b) (hR : R ≤ b) (τ : weighted_basis_index s R) {A : ℕ} (hA : A ≤ b)
    {root : Fin s.β.r} (hτ : τ.IsMeromorphicUnitAtCusp root) : (τ.affine_chart_of_stalk_condition A root hτ).UniformBasisBound (jump_1 G b) := by
  have hs₀ : s.UniformBasisBound (G^[0] b) := hs
  have filtered_interpolant : ∀ x : Fin (R + 1), (x : ℕ) ≤ jump_1 G b := fun x =>
    hG.le_jump_of_le_iterate (n := 0) (by norm_num) ((Fin.is_le x).trans hR)
  exact ⟨hG.le_jump_of_le_iterate (n := 0) (by norm_num) hA, hG.le_jump_of_le_iterate (n := 5) (by norm_num) (hs₀.weighted_basis_size_le_iterate hG),
    fun f k l => filtered_interpolant (f.1.2.2.1 k l), fun f k l => filtered_interpolant (f.1.2.2.2 k l)⟩

end w_arith.scalar_extension_condition_1
