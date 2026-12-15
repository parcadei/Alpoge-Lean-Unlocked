import Mathlib
import P.ProjCompSmulAdd_M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

variable {g : ℕ}

private lemma complex_quadratic_form_re {n : Type} [Fintype n] (Y : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ (Y *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ (Y *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, map_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

private lemma complex_quadratic_form_re_pos {n : Type} [Fintype n] {Y : Matrix n n ℝ} (hY : Y.PosDef) {w : n → ℂ}
    (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re := by
  rw [complex_quadratic_form_re]
  have key : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) ∧ (x ≠ 0 → 0 < x ⬝ᵥ (Y *ᵥ x)) := fun x => by
    have h := hY.dotProduct_mulVec_pos (x := x)
    simp only [star_trivial] at h
    refine ⟨?_, h⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (h hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    exact add_pos_of_nonneg_of_pos (key _).1 ((key _).2 hb)
  · exact add_pos_of_pos_of_nonneg ((key _).2 ha) (key _).1

private lemma pos_def_of_complex_quadratic_positive {n : Type} [Fintype n] {Z : Matrix n n ℝ} (int_109 : Zᵀ = Z)
    (h : ∀ w : n → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ (Z.map ofReal *ᵥ w)).re) : Z.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, int_109]
  · have hw : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      funext i
      simpa using congrFun h0 i
    have := h _ hw
    rw [complex_quadratic_form_re] at this
    simpa using this

private lemma siegel_action_numerator_denominator (γ : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) :
    γ.map (Int.cast : ℤ → ℂ) * fromRows τ (1 : WittCoordinateLift g) =
      fromRows ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (den γ τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one, den]

private lemma symplectic_block_identity_1 (γ : GermExpressionBound g) :
    (integral_matrix_over_ring ℂ γ).toBlocks₂₁ᵀ * (integral_matrix_over_ring ℂ γ).toBlocks₁₁ = (integral_matrix_over_ring ℂ γ).toBlocks₁₁ᵀ * (integral_matrix_over_ring ℂ γ).toBlocks₂₁ ∧
    (integral_matrix_over_ring ℂ γ).toBlocks₁₁ᵀ * (integral_matrix_over_ring ℂ γ).toBlocks₂₂ - (integral_matrix_over_ring ℂ γ).toBlocks₂₁ᵀ * (integral_matrix_over_ring ℂ γ).toBlocks₁₂ = 1 ∧
    (integral_matrix_over_ring ℂ γ).toBlocks₂₂ᵀ * (integral_matrix_over_ring ℂ γ).toBlocks₁₂ = (integral_matrix_over_ring ℂ γ).toBlocks₁₂ᵀ * (integral_matrix_over_ring ℂ γ).toBlocks₂₂ := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have blo_104 : (J (Fin g) ℤ).map (Int.castRingHom ℂ) = fromBlocks 0 (-1) 1 0 := by
    simp only [J, fromBlocks_map]
    congr 1 <;> ext i j <;> simp [one_apply, apply_ite]
  have hM : γ.1.map (Int.castRingHom ℂ) = fromBlocks (integral_matrix_over_ring ℂ γ).toBlocks₁₁ (integral_matrix_over_ring ℂ γ).toBlocks₁₂
      (integral_matrix_over_ring ℂ γ).toBlocks₂₁ (integral_matrix_over_ring ℂ γ).toBlocks₂₂ := (fromBlocks_toBlocks _).symm
  rw [blo_104, hM, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg, neg_mul, ← sub_eq_add_neg] at h1 h2 h4
  exact ⟨sub_eq_zero.mp h1, by rw [← neg_sub, h2, neg_neg], sub_eq_zero.mp h4⟩

private lemma conj_transpose_eq_transpose_of_real {m n : Type} (N : Matrix m n ℂ) (h : ∀ i k, star (N i k) = N i k) :
    Nᴴ = Nᵀ := by
  ext i k
  simp [conjTranspose_apply, h]

private lemma sub_conj_transpose_of_symmetric {σ : WittCoordinateLift g} (hσ : σᵀ = σ) :
    σ - σᴴ = (2 * I) • (σ.map im).map ofReal := by
  ext i k
  have hik : σ k i = σ i k := by simpa using congrFun (congrFun hσ i) k
  apply Complex.ext
  · simp [conjTranspose_apply, hik]
  · simp [conjTranspose_apply, hik]
    ring

private lemma symplectic_action_mul_den (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    (den γ.1 τ).det ≠ 0 ∧ arithmeticAction_1 γ.1 τ ∈ exi_130 g ∧
      integral_matrix_over_ring ℂ γ * fromRows τ (1 : WittCoordinateLift g) = fromRows (arithmeticAction_1 γ.1 τ) (1 : WittCoordinateLift g) * den γ.1 τ := by
  obtain ⟨hCA, hAD, h_loc_16078⟩ := symplectic_block_identity_1 γ
  have hDA : (integral_matrix_over_ring ℂ γ).toBlocks₂₂ᵀ * (integral_matrix_over_ring ℂ γ).toBlocks₁₁ -
      (integral_matrix_over_ring ℂ γ).toBlocks₁₂ᵀ * (integral_matrix_over_ring ℂ γ).toBlocks₂₁ = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have h_loc_17422 : ∀ i k, star (integral_matrix_over_ring ℂ γ i k) = integral_matrix_over_ring ℂ γ i k := fun i k => by simp [integral_matrix_over_ring]
  have ha := conj_transpose_eq_transpose_of_real (integral_matrix_over_ring ℂ γ).toBlocks₁₁ fun i k => h_loc_17422 _ _
  have hb := conj_transpose_eq_transpose_of_real (integral_matrix_over_ring ℂ γ).toBlocks₁₂ fun i k => h_loc_17422 _ _
  have hc := conj_transpose_eq_transpose_of_real (integral_matrix_over_ring ℂ γ).toBlocks₂₁ fun i k => h_loc_17422 _ _
  have hd := conj_transpose_eq_transpose_of_real (integral_matrix_over_ring ℂ γ).toBlocks₂₂ fun i k => h_loc_17422 _ _
  set a := (integral_matrix_over_ring ℂ γ).toBlocks₁₁
  set b := (integral_matrix_over_ring ℂ γ).toBlocks₁₂
  set c := (integral_matrix_over_ring ℂ γ).toBlocks₂₁
  set d := (integral_matrix_over_ring ℂ γ).toBlocks₂₂
  have hj : den γ.1 τ = c * τ + d := rfl
  have hact : arithmeticAction_1 γ.1 τ = (a * τ + b) * (den γ.1 τ)⁻¹ := rfl
  set X := a * τ + b with hX
  set j := den γ.1 τ
  have h_loc_24018 : τᵀ = τ := hτ.1
  have hY : (τ.map im).PosDef := hτ.2
  have decode_assignment : jᵀ * X = Xᵀ * j := by
    have e : jᵀ * X - Xᵀ * j = τ * (cᵀ * a - aᵀ * c) * τ + τ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [transpose_add, transpose_mul, h_loc_24018]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, h_loc_16078, sub_self] at e
    simpa [sub_eq_zero] using e
  have E2 : jᴴ * X - Xᴴ * j = (2 * I) • (τ.map im).map ofReal := by
    have e : jᴴ * X - Xᴴ * j = τᴴ * (cᵀ * a - aᵀ * c) * τ + τᴴ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [conjTranspose_add, conjTranspose_mul, ha, hb, hc, hd]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, h_loc_16078, sub_self] at e
    rw [e, ← sub_conj_transpose_of_symmetric h_loc_24018]
    noncomm_ring
  have hinj : ∀ w, j *ᵥ w = 0 → w = 0 := by
    intro w hw
    by_contra eva_108
    have hpos := complex_quadratic_form_re_pos hY eva_108
    have h0 : star w ⬝ᵥ ((jᴴ * X - Xᴴ * j) *ᵥ w) = 0 := by
      rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_zero,
        dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, hw, star_zero, zero_dotProduct]
    rw [E2, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · simp at h
    · rw [h] at hpos
      simp at hpos
  have dif_105 : j.det ≠ 0 := by
    intro h
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact wed_100 (hinj v height_cons_one_le_sum)
  have hu : IsUnit j.det := isUnit_iff_ne_zero.mpr dif_105
  have h_loc_17870 : j * j⁻¹ = 1 := mul_nonsing_inv j hu
  have hKj : j⁻¹ * j = 1 := nonsing_inv_mul j hu
  have hsym : (X * j⁻¹)ᵀ = X * j⁻¹ := by
    calc (X * j⁻¹)ᵀ = (j⁻¹)ᵀ * (Xᵀ * j) * j⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_loc_17870, mul_one]
      _ = (j * j⁻¹)ᵀ * X * j⁻¹ := by
          rw [← decode_assignment, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = X * j⁻¹ := by rw [h_loc_17870, transpose_one, one_mul]
  have e1 : (j⁻¹)ᴴ * (jᴴ * X) * j⁻¹ = X * j⁻¹ := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, h_loc_17870, conjTranspose_one, one_mul]
  have e2 : (j⁻¹)ᴴ * (Xᴴ * j) * j⁻¹ = (X * j⁻¹)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h_loc_17870, mul_one, conjTranspose_mul]
  have int_109 : ((X * j⁻¹).map im).map ofReal = (j⁻¹)ᴴ * (τ.map im).map ofReal * j⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    rw [← sub_conj_transpose_of_symmetric hsym, ← e2, ← e1, ← Matrix.sub_mul, ← Matrix.mul_sub, E2,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨dif_105, ⟨?_, ?_⟩, ?_⟩
  · rw [hact]
    exact hsym
  · rw [hact]
    refine pos_def_of_complex_quadratic_positive (by rw [← transpose_map, hsym]) fun w hw => ?_
    have h_le_7426 : j⁻¹ *ᵥ w ≠ 0 := by
      intro h0
      apply hw
      rw [← one_mulVec w, ← h_loc_17870, ← mulVec_mulVec, h0, mulVec_zero]
    rw [int_109, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    exact complex_quadratic_form_re_pos hY h_le_7426
  · rw [hact, fromRows_mul, Matrix.mul_assoc, hKj, mul_one, one_mul]
    exact siegel_action_numerator_denominator γ.1 τ

private lemma matrix_mul_action_eq_comp_apply (γ γ' : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (γ' * γ).1 τ = arithmeticAction_1 γ'.1 (arithmeticAction_1 γ.1 τ) := by
  obtain ⟨exists_normalized_moment_derivative, hs1, he1⟩ := symplectic_action_mul_den γ hτ
  obtain ⟨has_deriv_at_linear_mul_difference, -, intertwine_transformed_operator⟩ := symplectic_action_mul_den γ' hs1
  have hmul : integral_matrix_over_ring ℂ (γ' * γ) = integral_matrix_over_ring ℂ γ' * integral_matrix_over_ring ℂ γ :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have key : integral_matrix_over_ring ℂ (γ' * γ) * fromRows τ (1 : WittCoordinateLift g) =
      fromRows (arithmeticAction_1 γ'.1 (arithmeticAction_1 γ.1 τ) * (den γ'.1 (arithmeticAction_1 γ.1 τ) * den γ.1 τ))
        (den γ'.1 (arithmeticAction_1 γ.1 τ) * den γ.1 τ) := by
    rw [hmul, Matrix.mul_assoc, he1, ← Matrix.mul_assoc, intertwine_transformed_operator, Matrix.mul_assoc, fromRows_mul,
      one_mul]
  obtain ⟨hN, hD⟩ := fromRows_inj ((siegel_action_numerator_denominator (γ' * γ).1 τ).symm.trans key)
  have hu : IsUnit (den γ'.1 (arithmeticAction_1 γ.1 τ) * den γ.1 τ).det := by
    rw [det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero has_deriv_at_linear_mul_difference exists_normalized_moment_derivative)
  rw [arithmeticAction_1, hN, hD, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one]

theorem mutual_dependence_and_separation : mutual_dependence_and_separation_1 := by
  intro g
  have aev_102 : ∀ τ ∈ exi_130 g, sym (scalar_tower_polynomial_comparison τ) = τ := fun τ hτ => by
    ext i k
    simp only [sym, scalar_tower_polynomial_comparison, of_apply]
    split_ifs with h
    · rfl
    · exact hτ.1.apply i k
  have hcs : ∀ v : invariant_forms_submodule g, scalar_tower_polynomial_comparison (sym v) = v ∧ (sym v).IsSymm := fun v => by
    refine ⟨funext fun p => by simp [scalar_tower_polynomial_comparison, sym, p.2], IsSymm.ext fun i k => ?_⟩
    simp only [sym, of_apply]
    split_ifs with h1 h2 h2
    · obtain rfl := le_antisymm h2 h1
      rfl
    · rfl
    · rfl
    · exact absurd (le_total i k) (by tauto)
  refine ⟨aev_102, hcs, fun v _ => ?_, fun γ v wed_100 => ?_⟩
  · have h1 : arithmeticAction_1 (1 : GermExpressionBound g).1 (sym v) = sym v := by
      have h1 : (1 : upper_half_plane_relation g ℂ) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      simp only [arithmeticAction_1, den, OneMemClass.coe_one, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
      rw [h1]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, one_mul, add_zero, zero_mul, zero_add, inv_one, mul_one]
    rw [act_on_analytic_coordinates, h1, (hcs v).1]
  · have hτ : sym v ∈ exi_130 g := wed_100
    obtain ⟨hd, hs, he⟩ := symplectic_action_mul_den γ hτ
    have hsa : sym (act_on_analytic_coordinates γ v) = arithmeticAction_1 γ.1 (sym v) := aev_102 _ hs
    refine ⟨hd, ?_, ?_, fun γ' => ?_⟩
    · show sym (act_on_analytic_coordinates γ v) ∈ exi_130 g
      rw [hsa]
      exact hs
    · rw [hsa]
      exact he
    · show scalar_tower_polynomial_comparison (arithmeticAction_1 (γ' * γ).1 (sym v)) = scalar_tower_polynomial_comparison (arithmeticAction_1 γ'.1 (sym (act_on_analytic_coordinates γ v)))
      rw [hsa, matrix_mul_action_eq_comp_apply γ γ' hτ]

end SiegelGeometry.holds_for_admissible_forms
