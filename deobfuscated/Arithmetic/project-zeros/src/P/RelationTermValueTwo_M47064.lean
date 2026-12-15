module
public import P.ExistsBoundedProjectiveScaling_M83858
public import Mathlib

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PolynomialMatrixIndexSets

open ExtendedRiemannHypothesis_1.Filter

private lemma la_two : la 2 = 2 / 5 := by
  have h : exists_bounded_projective_scaling 2 * A 2 = (2 / 5 : ℝ) ^ 2 := by norm_num [exists_bounded_projective_scaling, A]
  rw [la, h, Real.sqrt_sq (by norm_num)]

private lemma det_nonneg_1 : 0 ≤ det := by norm_num [det, residue_polynomial_constant, extract_matrix_block, residue_bound]

private def matrix_estimate_constant : ℝ := Real.sqrt det / la 2

private lemma scale_sq_eq_one_fifth : matrix_estimate_constant ^ 2 = 1 / 5 := by
  rw [matrix_estimate_constant, div_pow, Real.sq_sqrt det_nonneg_1, la_two]; norm_num [det, residue_polynomial_constant, extract_matrix_block, residue_bound]

private lemma scale_nonneg : 0 ≤ matrix_estimate_constant := by
  rw [matrix_estimate_constant, la_two]; positivity

private lemma parameter_le_one : matrix_estimate_constant ≤ 1 := by
  nlinarith [scale_sq_eq_one_fifth, scale_nonneg]

private lemma relation_term_value_two : relation_term_value 2 = C (2 / 5 : ℝ) * (X + C (3 / 2)) := by
  show C (extract_matrix_block / la 2) + C (residue_bound / la 2) * X = _
  have h1 : extract_matrix_block / la 2 = 2 / 5 * (3 / 2) := by rw [la_two]; norm_num [extract_matrix_block]
  have h2 : residue_bound / la 2 = 2 / 5 := by rw [la_two]; norm_num [residue_bound]
  rw [h1, h2, C_mul]; ring

private lemma third_coefficient_eq_constant : le_of_index_le 2 = C matrix_estimate_constant := rfl

private def polynomial_scale (r l : ℕ) : ℝ :=
  Real.sqrt (r.choose l : ℝ) * (2 / 5) ^ (r - l) * matrix_estimate_constant ^ l

private lemma shifted_step_apply_2 (r l : ℕ) :
    C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * relation_term_value 2 ^ (r - l) * le_of_index_le 2 ^ l =
      C (polynomial_scale r l) * (X + C (3 / 2 : ℝ)) ^ (r - l) := by
  rw [relation_term_value_two, third_coefficient_eq_constant, mul_pow, polynomial_scale]
  simp only [map_mul, map_pow]
  ring

private lemma matrix_entry_eq_scaled_binomial (r : ℕ) (k l : Fin (r + 1)) :
    fin_100 r 2 k l = polynomial_scale r (l : ℕ) *
      ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ)) := by
  show (C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * relation_term_value 2 ^ (r - (l : ℕ)) * le_of_index_le 2 ^ (l : ℕ)).coeff k = _
  rw [shifted_step_apply_2, coeff_C_mul, coeff_X_add_C_pow]

private lemma card_le_two_pow {n r : ℕ} (h : n ≤ r) (k : ℕ) : (n.choose k : ℝ) ≤ 2 ^ r := by
  exact_mod_cast (Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma abs_coefficient_matrix_le (r : ℕ) (k l : Fin (r + 1)) : |fin_100 r 2 k l| ≤ 4 ^ r := by
  have hs0 := scale_nonneg
  have h1 : Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ 2 ^ r := by
    have hC := card_le_two_pow (le_refl r) (l : ℕ)
    have hp : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    calc Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ r) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 ^ r := Real.sqrt_sq (by positivity)
  have h2 : (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ)) ≤ 1 := by
    calc (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))
        ≤ (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
            (by positivity)
      _ = (3 / 5) ^ (r - (l : ℕ)) := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : matrix_estimate_constant ^ (l : ℕ) ≤ 1 := pow_le_one₀ hs0 parameter_le_one
  have h4 := card_le_two_pow (Nat.sub_le r (l : ℕ)) (k : ℕ)
  rw [matrix_entry_eq_scaled_binomial, abs_of_nonneg (by unfold polynomial_scale; positivity)]
  calc polynomial_scale r (l : ℕ) *
        ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ))
      = Real.sqrt (r.choose (l : ℕ) : ℝ) *
          ((2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))) * matrix_estimate_constant ^ (l : ℕ) *
          ((r - (l : ℕ)).choose (k : ℕ) : ℝ) := by unfold polynomial_scale; ring
    _ ≤ 2 ^ r * 1 * 1 * 2 ^ r := by gcongr
    _ = 4 ^ r := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

private lemma integer_box_card_sq_le (r : ℕ) : ((r : ℝ) + 1) ^ 2 ≤ 4 ^ r := by
  have h : (r : ℝ) + 1 ≤ 2 ^ r := by
    induction r with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
      rw [pow_succ]; linarith
  calc ((r : ℝ) + 1) ^ 2 ≤ (2 ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma sum_abs_sq_le_card_mul (r : ℕ) (f : Fin (r + 1) → ℝ) :
    (∑ i, |f i|) ^ 2 ≤ ((r : ℝ) + 1) * ∑ i, f i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |f i|)
  simpa [sq_abs] using this

private lemma coefficient_matrix_sq_sum_le (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2 ≤ 64 ^ r * ∑ l, g l ^ 2 := by
  have height_bihomogeneous_le : ∀ k, (fin_100 r 2 *ᵥ g) k ^ 2 ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) := by
    intro k
    have h1 : |(fin_100 r 2 *ᵥ g) k| ≤ 4 ^ r * ∑ l, |g l| := by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ l, fin_100 r 2 k l * g l| ≤ ∑ l, |fin_100 r 2 k l * g l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l, 4 ^ r * |g l| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_coefficient_matrix_le r k l) (abs_nonneg _)
        _ = 4 ^ r * ∑ l, |g l| := by rw [Finset.mul_sum]
    calc (fin_100 r 2 *ᵥ g) k ^ 2 = |(fin_100 r 2 *ᵥ g) k| ^ 2 := (sq_abs _).symm
      _ ≤ (4 ^ r * ∑ l, |g l|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 16 ^ r * (∑ l, |g l|) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      _ ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_abs_sq_le_card_mul r g) (by positivity)
  have hg : 0 ≤ ∑ l, g l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2
      ≤ ∑ _k : Fin (r + 1), 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
        Finset.sum_le_sum fun k _ => height_bihomogeneous_le k
    _ = ((r : ℝ) + 1) ^ 2 * 16 ^ r * ∑ l, g l ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * 16 ^ r * ∑ l, g l ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (integer_box_card_sq_le r) (by positivity)) hg
    _ = 64 ^ r * ∑ l, g l ^ 2 := by rw [← mul_pow]; norm_num

private def extend_atlas_at_index (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * polynomial_scale r l) * (X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))

private def transform_atlas_polynomial (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * polynomial_scale r l) * X ^ (r - (l : ℕ))

private lemma coeff_atlas_extension (r : ℕ) (g : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    (extend_atlas_at_index r g).coeff k = (fin_100 r 2 *ᵥ g) k := by
  simp only [extend_atlas_at_index, Matrix.mulVec, dotProduct, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, matrix_entry_eq_scaled_binomial]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma atlas_extension_degree_lt (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (extend_atlas_at_index r g).natDegree < r + 1 := by
  have : (extend_atlas_at_index r g).natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro l _
    calc _ ≤ ((X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))).natDegree := natDegree_C_mul_le _ _
      _ ≤ (r - (l : ℕ)) * (X + C (3 / 2 : ℝ)).natDegree := natDegree_pow_le
      _ ≤ r := by rw [natDegree_X_add_C]; omega
  omega

private lemma atlas_extension_comp_shift (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (extend_atlas_at_index r g).comp (X - C (3 / 2)) = transform_atlas_polynomial r g := by
  have h : extend_atlas_at_index r g = (transform_atlas_polynomial r g).comp (X + C (3 / 2)) := by
    simp [extend_atlas_at_index, transform_atlas_polynomial, sum_comp]
  rw [h, comp_assoc]
  simp

private lemma coeff_transform_reverse (r : ℕ) (g : Fin (r + 1) → ℝ) (l : Fin (r + 1)) :
    (transform_atlas_polynomial r g).coeff (r - (l : ℕ)) = g l * polynomial_scale r l := by
  simp only [transform_atlas_polynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have : r - (l : ℕ) ≠ r - (b : ℕ) := by
      have := l.isLt; have := b.isLt; have := Fin.val_ne_of_ne hb; omega
    simp [this]
  · simp

private lemma abs_shift_binomial_le {r k : ℕ} (hk : k ≤ r) (m : ℕ) :
    |(-(3 / 2 : ℝ)) ^ (k - m) * (k.choose m : ℝ)| ≤ 3 ^ r := by
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), Nat.abs_cast]
  have h1 : (3 / 2 : ℝ) ^ (k - m) ≤ (3 / 2) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := card_le_two_pow hk m
  calc (3 / 2 : ℝ) ^ (k - m) * (k.choose m : ℝ) ≤ (3 / 2) ^ r * 2 ^ r := by gcongr
    _ = 3 ^ r := by rw [← mul_pow]; norm_num

private lemma abs_coeff_comp_shift_le (r : ℕ) (g : Fin (r + 1) → ℝ) (m : ℕ) :
    |((extend_atlas_at_index r g).comp (X - C (3 / 2))).coeff m| ≤ 3 ^ r * ∑ k, |(fin_100 r 2 *ᵥ g) k| := by
  rw [comp, eval₂_eq_sum_range' C (atlas_extension_degree_lt r g), finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [coeff_C_mul, abs_mul, coeff_atlas_extension, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_shift_binomial_le (Nat.lt_succ_iff.mp k.isLt) m)
    (abs_nonneg _)

private lemma pow_le_scale_sq (r l : ℕ) (hl : l ≤ r) : (4 / 25 : ℝ) ^ r ≤ polynomial_scale r l ^ 2 := by
  have hc : (1 : ℝ) ≤ (r.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have e1 : ((2 / 5 : ℝ) ^ (r - l)) ^ 2 = (4 / 25) ^ (r - l) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (matrix_estimate_constant ^ l) ^ 2 = (1 / 5) ^ l := by rw [← pow_mul, mul_comm, pow_mul, scale_sq_eq_one_fifth]
  have h : polynomial_scale r l ^ 2 = (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l := by
    rw [polynomial_scale, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), e1, e2]
  rw [h]
  calc (4 / 25 : ℝ) ^ r = 1 * (4 / 25) ^ (r - l) * (4 / 25) ^ l := by
        rw [one_mul, ← pow_add, Nat.sub_add_cancel hl]
    _ ≤ (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
          (pow_le_pow_left₀ (by norm_num) (by norm_num) l) (by positivity) (by positivity)

private lemma sq_sum_le_coefficient_matrix (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ l, g l ^ 2 ≤ 225 ^ r * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2 := by
  have hY : 0 ≤ ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcol : ∀ l : Fin (r + 1),
      g l ^ 2 ≤ (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2) := by
    intro l
    have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
    have h1 : |g l * polynomial_scale r l| ≤ 3 ^ r * ∑ k, |(fin_100 r 2 *ᵥ g) k| := by
      rw [← coeff_transform_reverse, ← atlas_extension_comp_shift]; exact abs_coeff_comp_shift_le r g _
    have h2 : (g l * polynomial_scale r l) ^ 2 ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2) := by
      calc (g l * polynomial_scale r l) ^ 2 = |g l * polynomial_scale r l| ^ 2 := (sq_abs _).symm
        _ ≤ (3 ^ r * ∑ k, |(fin_100 r 2 *ᵥ g) k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 9 ^ r * (∑ k, |(fin_100 r 2 *ᵥ g) k|) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_sq_le_card_mul r _) (by positivity)
    have h4 : g l ^ 2 * (4 / 25) ^ r ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_scale_sq r l hl) (sq_nonneg _)).trans
        (by rw [← mul_pow]; exact h2)
    calc g l ^ 2 = g l ^ 2 * (4 / 25) ^ r * (25 / 4) ^ r := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2) * (25 / 4) ^ r :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  calc ∑ l, g l ^ 2
      ≤ ∑ _l : Fin (r + 1), (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2) :=
        Finset.sum_le_sum fun l _ => hcol l
    _ = ((r : ℝ) + 1) ^ 2 * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (integer_box_card_sq_le r) (by positivity)) hY
    _ = 225 ^ r * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2 := by rw [← mul_pow, ← mul_pow]; norm_num

theorem coefficient_matrix_norm_comparison : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (g : Fin (r + 1) → ℝ),
    ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2 ≤ K ^ r * ∑ l, g l ^ 2 ∧
      ∑ l, g l ^ 2 ≤ K ^ r * ∑ k, (fin_100 r 2 *ᵥ g) k ^ 2 := by
  refine ⟨1000, by norm_num, fun r g => ⟨?_, ?_⟩⟩
  · exact (coefficient_matrix_sq_sum_le r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (sq_sum_le_coefficient_matrix r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end ExtendedRiemannHypothesis_1.Filter.PolynomialMatrixIndexSets
