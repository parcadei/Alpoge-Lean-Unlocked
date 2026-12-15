module
public import P.ExtensionDegreeBound_M03397

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section CommonModulusApproximation_1
variable {F : Type} [Field F] [NumberField F]

private theorem ht_nonneg (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_zero : ht (0 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, zero_div]

private theorem height_neg_2 (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private def degree_and_coeff_height_condition (N : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ j, ht (p.coeff j) ≤ N * (1 + H)

private theorem polynomial_bound_zero {N : ℕ} {H : ℝ} (hH : 0 ≤ H) : degree_and_coeff_height_condition N H (0 : F[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_zero, ht_zero]
  positivity

private theorem field_polynomial_bound_neg {N : ℕ} {H : ℝ} {p : F[X]} (hp : degree_and_coeff_height_condition N H p) :
    degree_and_coeff_height_condition N H (-p) := by
  refine ⟨by rw [natDegree_neg]; exact hp.1, fun j => ?_⟩
  rw [coeff_neg, height_neg_2]
  exact hp.2 j

private theorem degree_height_bounds_x_pow_mul {p : F[X]} {a k : ℕ} {h : ℝ} (hh : 0 ≤ h) (hd : p.natDegree ≤ a)
    (hc : ∀ j, ht (p.coeff j) ≤ h) :
    (X ^ k * p).natDegree ≤ k + a ∧ ∀ j, ht ((X ^ k * p).coeff j) ≤ h := by
  refine ⟨(natDegree_mul_le).trans (by have := natDegree_X_pow_le (R := F) k; omega), fun j => ?_⟩
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hc _
  · rw [ht_zero]; exact hh

end CommonModulusApproximation_1

private theorem pow_le_triple_iterate {G : ℕ → ℕ} (h_loc_12207 : iterate_and_jump_growth_laws) (hG : Num_100 G) (g : ℕ) :
    (g + 2) ^ 50 ≤ G^[3] g := by
  obtain ⟨hlt, -, -, -, h_mem_1736, -⟩ := h_loc_12207 G hG
  have h2 : G^[2] g = G (G g) := by simp [Function.iterate_succ_apply']
  have h_le_422 : 2 ≤ G g := by
    have := hG.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hA : g + 2 ≤ G^[2] g := by
    rw [h2]; have := hlt g; have := hlt (G g); omega
  have hB : 50 ≤ G^[2] g := by
    rw [h2]
    have h1 := hG.2 (G g)
    have : 4 ^ 4 ≤ (G g + 2) ^ (G g + 2) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  exact ((h_mem_1736 2 g (g + 2) 50 hA hB).2.2.1)


private theorem polynomial_product_height_estimate {F : Type} [Field F] [NumberField F] (hMul : extension_generator_condition)
    {g M : ℕ}
    (hM : (g + 2) ^ 50 ≤ M) {H : ℝ} (hH : 0 ≤ H) {p p' : F[X]} (hpd : p.natDegree ≤ (g + 2) ^ 12)
    (hph : ∀ j, ht (p.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H))
    (h_loc_7102 : p'.natDegree ≤ g + (g + 2) ^ 12)
    (h_arg_4120 : ∀ j, ht (p'.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H)) : degree_and_coeff_height_condition M H (p * p') := by
  obtain ⟨B, h_arg_4920⟩ : ∃ B, B = (g + 2) ^ 12 := ⟨_, rfl⟩
  rw [← h_arg_4920] at hpd hph h_loc_7102 h_arg_4120
  have hgB : g + 2 ≤ B := h_arg_4920 ▸ Nat.le_self_pow (by norm_num) _
  have h_le_4857 : 27 * B ^ 3 ≤ M := by
    have h_le_4474 : (g + 2) ^ 50 = B ^ 3 * (g + 2) ^ 14 := by rw [h_arg_4920, ← pow_mul, ← pow_add]
    have h_le_3817 : 27 ≤ (g + 2) ^ 14 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 14)
    calc 27 * B ^ 3 ≤ (g + 2) ^ 14 * B ^ 3 := Nat.mul_le_mul_right _ h_le_3817
      _ = (g + 2) ^ 50 := by rw [h_le_4474, mul_comm]
      _ ≤ M := hM
  refine ⟨(natDegree_mul_le).trans ?_, fun j => ?_⟩
  · have : 3 * B ≤ 27 * B ^ 3 := by
      have hB1 : 1 ≤ B := by omega
      have : B ≤ B ^ 3 := Nat.le_self_pow (by norm_num) B
      omega
    omega
  · have h_lt_921 : (0 : ℝ) ≤ (B : ℝ) * (1 + H) := by positivity
    refine (hMul F p p' B (g + B) _ _ h_lt_921 h_lt_921 hpd h_loc_7102 hph h_arg_4120 j).trans ?_
    have h_loc_9575 : ((g : ℝ) + 2) ≤ B := by exact_mod_cast hgB
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hM' : (27 : ℝ) * (B : ℝ) ^ 3 ≤ M := by exact_mod_cast h_le_4857
    have e1 : ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^     2 ≤ 9 * (B : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have e2 : 1 + (B : ℝ) * (1 + H) + (B : ℝ) * (1    + H) ≤ 3 * B * (1 + H) := by nlinarith
    calc ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^ 2 * (1   + (B : ℝ) * (1 + H) + (B : ℝ) * (1 + H))
        ≤ (9 * (B : ℝ) ^ 2) * (3 * B * (1 + H)) :=    by
          apply mul_le_mul e1 e2 (by positivity) (by  positivity)
      _ = (27 * (B : ℝ) ^ 3) * (1 + H) := by ring
      _ ≤ M * (1 + H) := by apply mul_le_mul_of_nonneg_right hM' (by linarith)

section Span
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem bounded_period_expansion_of_coefficients (𝓑 : Med_100 F K) {M : ℕ} {H : ℝ} {f : K} (c : Fin (𝓑.m + 1) → F[X])
    (hc : ∀ l, degree_and_coeff_height_condition M H (c l)) (hf : f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) :
    𝓑.bounded_period_expansion M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

private theorem bounded_expansion_of_basis_powers (𝓑 : Med_100 F K) {M : ℕ} {H : ℝ} {f : K}
    (c : Fin (𝓑.m + 1) → F[X]) (hc : ∀ l, degree_and_coeff_height_condition M H (c l))
    (hf : f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.period_vector_height_condition M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

end Span

theorem intermediate_field_height_estimate : intermediate_field_condition_103 := by
  intro hL hT h_loc_11122 hMul h_arg_59 h_arg_12814 finite_point_modification h_loc_12207 G hG F K _ _ _ _ 𝓑 P y g H hS
  have h_loc_1631 := h_arg_59 hL h_loc_11122
  have h_loc_6143 := h_arg_12814 hT h_loc_11122
  have hH : 0 ≤ H := le_trans (by
    unfold height_1
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _) hS.height_le
  have hm : 𝓑.m ≤ g := by
    have h1 := hS.model.natDegree_eq
    have h2 := Module.finrank_eq_card_basis 𝓑.ω
    have h3 := hS.degree.1
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨bracket_quadratic_form_le, c1, tangent_size_one_of_height_axioms, h_arg_9089, h_arg_13519, hc1, h_arg_826⟩ := h_loc_1631 F K 𝓑 g H hH hm hS.degree_le_card_standard_monomials hS.table
  obtain ⟨definable_formula_exists_arrays, c2, rat_norm_inv_two_le_one, h_loc_24649, h_arg_3601, nor_101, h_arg_13811⟩ := h_loc_6143 F K 𝓑 g H hH hm hS.degree_le_card_standard_monomials hS.table
  obtain ⟨h_arg_6813, e, ht', h_loc_10146, hd', hD', h_loc_2780, h_arg_13841⟩ := finite_point_modification F K 𝓑
  have hm' : h_arg_6813.m ≤ g := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega
  have h_loc_21113 : ∀ l, h_arg_6813.d l ≤ g := fun l => (hd' l).symm ▸ hS.degree_le_card_standard_monomials _
  have h_le_1896 : ∀ l l' a j, ht ((h_arg_6813.table l l' a).coeff j) ≤ H := by
    intro l l' a j
    obtain ⟨j', hj'⟩ := h_arg_13841 l l' a j
    rw [hj']
    exact hS.table _ _ _ _
  obtain ⟨r1, d1, hr1, h_arg_8226, h_arg_4743, exists_normalized_moment_derivative, h_arg_8515⟩ := h_loc_1631 F K h_arg_6813 g H hH hm' h_loc_21113 h_le_1896
  obtain ⟨r2, d2, rea_104, h_arg_10106, h_arg_7838, has_deriv_at_linear_mul_difference, h_arg_13845⟩ := h_loc_6143 F K h_arg_6813 g H hH hm' h_loc_21113 h_le_1896
  simp only [extension_degree_bound_1] at h_arg_9089 h_arg_13519 hc1 h_loc_24649 h_arg_3601 nor_101 h_arg_8226 h_arg_4743 exists_normalized_moment_derivative h_arg_10106 h_arg_7838 has_deriv_at_linear_mul_difference
  have hM := pow_le_triple_iterate h_loc_12207 hG g
  have h_lt_921 : (0 : ℝ) ≤ (((g + 2) ^ 12 : ℕ) : ℝ) * (1 + H) := by positivity
  have exc_101 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have Q : degree_and_coeff_height_condition (G^[3] g) H (bracket_quadratic_form_le * definable_formula_exists_arrays) := polynomial_product_height_estimate hMul hM hH h_arg_9089 h_arg_13519 (by omega) h_arg_3601
  have R : degree_and_coeff_height_condition (G^[3] g) H (r1 * r2) := polynomial_product_height_estimate hMul hM hH h_arg_8226 h_arg_4743 (by omega) h_arg_7838
  refine ⟨bracket_quadratic_form_le * definable_formula_exists_arrays, r1 * r2, mul_ne_zero tangent_size_one_of_height_axioms rat_norm_inv_two_le_one, mul_ne_zero hr1 rea_104, Q.1, R.1,
    fun j => ⟨Q.2 j, R.2 j⟩, ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      refine ⟨bounded_period_expansion_of_coefficients 𝓑 (fun l => if l = 0 then bracket_quadratic_form_le * definable_formula_exists_arrays else 0)
        (fun l => by split_ifs; exacts [Q, polynomial_bound_zero hH]) ?_,
        bounded_expansion_of_basis_powers 𝓑 (fun l => if l = 0 then r1 * r2 else 0)
        (fun l => by split_ifs; exacts [R, polynomial_bound_zero hH]) ?_⟩
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [Med_100.optional_period_coordinate, 𝓑.pow_zero_eq]
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [Med_100.period_coordinate, 𝓑.pow_zero_eq, 𝓑.d_zero]
    | some l =>
      refine ⟨bounded_period_expansion_of_coefficients 𝓑 (fun b => definable_formula_exists_arrays * c1 l b)
        (fun b => polynomial_product_height_estimate hMul hM hH h_loc_24649 h_arg_3601 (by have := (hc1 l b).1; omega)
          (hc1 l b).2) ?_,
        bounded_expansion_of_basis_powers 𝓑 (fun a => -(r2 * d1 (e.symm l) (e.symm a)))
        (fun a => field_polynomial_bound_neg (polynomial_product_height_estimate hMul hM hH h_arg_10106 h_arg_7838
          (by have := (exists_normalized_moment_derivative (e.symm l) (e.symm a)).1; omega) (exists_normalized_moment_derivative _ _).2)) ?_⟩
      · change aeval 𝓑.t (bracket_quadratic_form_le * definable_formula_exists_arrays) * 𝓑.D (𝓑.ω l) = _
        rw [map_mul, mul_comm (aeval 𝓑.t bracket_quadratic_form_le), mul_assoc, h_arg_826 l, Finset.mul_sum]
        simp only [map_mul, mul_assoc]
      · have h_loc_11953 : h_arg_6813.ω (e.symm l) = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by rw [h_loc_10146, e.apply_symm_apply]
        have key : 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = -h_arg_6813.D (h_arg_6813.ω (e.symm l)) := by
          rw [hD', h_loc_11953, neg_neg]
        change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t       ^ 𝓑.d l)) = _
        rw [key, ← ht', map_mul, mul_neg, mul_comm (aeval h_arg_6813.t r1), mul_assoc, h_arg_8515 (e.symm l),
          Finset.mul_sum, ← Finset.sum_neg_distrib, ← e.sum_comp]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [e.symm_apply_apply, h_loc_10146 b]
        simp only [map_neg, map_mul]
        ring
  · intro a
    obtain ⟨l, j⟩ := a
    have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
    have h_le_8357 : (j : ℕ) ≤ g := by have := hS.degree_le_card_standard_monomials l; omega
    have h_lt_130 : 𝓑.d l - ((j : ℕ) + 2) ≤ g := by have := hS.degree_le_card_standard_monomials l; omega
    refine ⟨bounded_period_expansion_of_coefficients 𝓑 (fun b => bracket_quadratic_form_le * (X ^ (j : ℕ) * c2 l b))
      (fun b => polynomial_product_height_estimate hMul hM hH h_arg_9089 h_arg_13519
        (by have := (degree_height_bounds_x_pow_mul (k := (j : ℕ)) h_lt_921 (nor_101 l b).1 (nor_101 l b).2).1; omega)
        (degree_height_bounds_x_pow_mul h_lt_921 (nor_101 l b).1 (nor_101 l b).2).2) ?_,
      bounded_expansion_of_basis_powers 𝓑 (fun a => r1 * (X ^ (𝓑.d l - ((j : ℕ) + 2)) * d2 (e.symm l) (e.symm a)))
      (fun a => polynomial_product_height_estimate hMul hM hH h_arg_8226 h_arg_4743
        (by
          have := (degree_height_bounds_x_pow_mul (k := 𝓑.d l - ((j : ℕ) + 2)) h_lt_921 (has_deriv_at_linear_mul_difference (e.symm l) (e.symm a)).1
            (has_deriv_at_linear_mul_difference _ _).2).1
          omega)
        (degree_height_bounds_x_pow_mul h_lt_921 (has_deriv_at_linear_mul_difference _ _).1 (has_deriv_at_linear_mul_difference _ _).2).2) ?_⟩
    · change aeval 𝓑.t (bracket_quadratic_form_le * definable_formula_exists_arrays) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) = _
      rw [show aeval 𝓑.t (bracket_quadratic_form_le * definable_formula_exists_arrays) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          aeval 𝓑.t bracket_quadratic_form_le * 𝓑.t ^ (j : ℕ) * (aeval 𝓑.t definable_formula_exists_arrays * 𝓑.dual l) by rw [map_mul]; ring,
        h_arg_13811 l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, map_pow, aeval_X]
      ring
    · have h_loc_17790 : h_arg_6813.dual (e.symm l) = 𝓑.t ^ 𝓑.d l * 𝓑.dual l := by
        rw [h_loc_2780, e.apply_symm_apply]
      have key : 𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          h_arg_6813.t ^ (𝓑.d l - ((j : ℕ) + 2)) * h_arg_6813.dual (e.symm l) := by
        obtain ⟨k, hk⟩ : ∃ k, 𝓑.d l = (j : ℕ) + 2 + k := ⟨_, (Nat.add_sub_of_le hj).symm⟩
        rw [h_loc_17790, ht', show 𝓑.d l - ((j : ℕ) + 2) = k by omega,
          show 𝓑.t ^ 𝓑.d l = 𝓑.t ^ ((j : ℕ) + 2 + k) by rw [← hk], pow_add, inv_pow, pow_add]
        field_simp
      change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l)) = _
      rw [key, ← ht', show aeval h_arg_6813.t (r1 * r2) *
            (h_arg_6813.t ^ (𝓑.d l - ((j : ℕ) + 2)) * h_arg_6813.dual (e.symm l)) =
          aeval h_arg_6813.t r1 * h_arg_6813.t ^ (𝓑.d l - ((j : ℕ) + 2)) *
            (aeval h_arg_6813.t r2 * h_arg_6813.dual (e.symm l)) by rw [map_mul]; ring,
        h_arg_13845 (e.symm l), Finset.mul_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e.symm_apply_apply, h_loc_10146 b]
      simp only [map_mul, map_pow, aeval_X]
      ring

end Corollaries_1.Curves_1
