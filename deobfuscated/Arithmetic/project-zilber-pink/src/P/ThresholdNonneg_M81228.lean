module
public import P.AuxiliaryParameterLeQuarter_M40322

@[expose] public section

noncomputable section
namespace com_125.RealMeasure_1

namespace NaturalGrowth

def indexed_error (e : ℝ) (B : ℕ) (i : ℕ) : ℝ := 2 * e * (max ((B : ℝ) - 1 - i) 0) ^ 2

theorem threshold_nonneg (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ exists_aeval_compatible_specialization γ e om i := by
  have h₁ := le_max_right ((weighted_sequence_term γ om i + om i) / 2 - e) 0
  have h₂ := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound]
  linarith

theorem specialization_mono {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om mem_domain_of_image_mem : ℕ → ℝ} (h : ∀ j, om j ≤ mem_domain_of_image_mem j) (i : ℕ) :
    exists_aeval_compatible_specialization γ e om i ≤ exists_aeval_compatible_specialization γ' e mem_domain_of_image_mem i := by
  have hp : weighted_sequence_term γ om i ≤ weighted_sequence_term γ' mem_domain_of_image_mem i := by
    unfold weighted_sequence_term
    split_ifs
    · linarith [h 0]
    · exact h _
  have hx : function_adjusted_bound γ e om i ≤ function_adjusted_bound γ' e mem_domain_of_image_mem i := by
    unfold function_adjusted_bound
    exact max_le_max (by linarith [h i]) le_rfl
  have hy : adjusted_scale_bound e om i ≤ adjusted_scale_bound e mem_domain_of_image_mem i := by
    unfold adjusted_scale_bound
    exact max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [exists_aeval_compatible_specialization]
  linarith

theorem weighted_sequence_eq_sq {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    weighted_sequence_term (2 * e * (2 * B - 1)) (indexed_error e B) i = 2 * e * (max ((B : ℝ) - i) 0) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [weighted_sequence_term, ↓reduceIte, indexed_error, Nat.cast_zero, sub_zero]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ)),
      max_eq_left (by nlinarith : (0 : ℝ) ≤ 2 * e * (2 * B - 1))]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [weighted_sequence_term, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, indexed_error, Nat.cast_add, Nat.cast_one]
    rw [show (B : ℝ) - ((j : ℝ) + 1) = (B : ℝ) - 1 - j by ring]

theorem quadratic_sequence_fixed {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    exists_aeval_compatible_specialization (2 * e * (2 * B - 1)) e (indexed_error e B) i = indexed_error e B i := by
  have hp := weighted_sequence_eq_sq he hB i
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound]
  rw [hp]
  simp only [indexed_error, Nat.cast_add, Nat.cast_one]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_or_gt ((i : ℝ) + 2) B with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - i), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - i),
      max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - (i + 1))]
    have hm : (1 : ℝ) ≤ (B : ℝ) - 1 - i := by linarith
    have hX : (2 * e * ((B : ℝ) - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - i) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) := by ring
    have hY : (2 * e * ((B : ℝ) - 1 - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - (i + 1)) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) := by ring
    have h_loc_24386 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    have h_mem_1528 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    rw [hX, hY, max_eq_left h_loc_24386, max_eq_left h_mem_1528]
    ring
  · have hn : B < i + 2 := by exact_mod_cast h
    have hn' : (B : ℝ) ≤ i + 1 := by exact_mod_cast (show B ≤ i + 1 by omega)
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0), max_eq_right (by linarith : (B : ℝ) - 1 - (i + 1) ≤ 0)]
    have ha : max ((B : ℝ) - i) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have ha0 : 0 ≤ max ((B : ℝ) - i) 0 := le_max_right _ _
    have hsq : max ((B : ℝ) - i) 0 ^ 2 ≤ 1 := by nlinarith
    have hX : (2 * e * max ((B : ℝ) - i) 0 ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq he]
    have hY : (2 * e * (0 : ℝ) ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by nlinarith
    rw [max_eq_right hX, max_eq_right hY]
    ring

theorem quadratic_sequence_nonneg {e : ℝ} (he : 0 ≤ e) (B i : ℕ) : 0 ≤ indexed_error e B i := by
  unfold indexed_error
  positivity

theorem auxiliary_parameters_bounds {γ e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (hγ : max γ 0 ≤ max (2 * e * (2 * B - 1)) 0)
    (N : ℕ) : ∀ i, 0 ≤ exists_uniform_auxiliary_parameters γ e N i ∧ exists_uniform_auxiliary_parameters γ e N i ≤ indexed_error e B i := by
  induction N with
  | zero => intro i; simp only [exists_uniform_auxiliary_parameters, Function.iterate_zero, id, Pi.zero_apply]; exact ⟨le_rfl, quadratic_sequence_nonneg he B i⟩
  | succ N ih =>
    intro i
    have h_loc_22908 : exists_uniform_auxiliary_parameters γ e (N + 1) = exists_aeval_compatible_specialization γ e (exists_uniform_auxiliary_parameters γ e N) := by
      simp only [exists_uniform_auxiliary_parameters]
      exact Function.iterate_succ_apply' _ _ _
    rw [h_loc_22908]
    refine ⟨threshold_nonneg _ _ _ _, ?_⟩
    calc exists_aeval_compatible_specialization γ e (exists_uniform_auxiliary_parameters γ e N) i ≤ exists_aeval_compatible_specialization (2 * e * (2 * B - 1)) e (indexed_error e B) i :=
          specialization_mono hγ (fun j => (ih j).2) i
      _ = indexed_error e B i := quadratic_sequence_fixed he hB i

end NaturalGrowth

theorem auxiliary_parameter_eq_zero {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (N : ℕ) {i : ℕ} (hi : B ≤ i) :
    exists_uniform_auxiliary_parameters γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he : (0 : ℝ) ≤ 1 / (2 * B) := by positivity
  have hg : 2 * (1 / (2 * (B : ℝ))) * (2 * B - 1) = 2 - 1 / B := by
    field_simp
  have hγ' : max γ 0 ≤ max (2 * (1 / (2 * (B : ℝ))) * (2 * B - 1)) 0 := by
    rw [hg]
    have : (1 : ℝ) / B ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
    exact max_le_max (by linarith) le_rfl
  obtain ⟨h0, h1⟩ := NaturalGrowth.auxiliary_parameters_bounds he hB hγ' N i
  have hz : NaturalGrowth.indexed_error (1 / (2 * B)) B i = 0 := by
    have hi' : (B : ℝ) ≤ i := by exact_mod_cast hi
    simp only [NaturalGrowth.indexed_error]
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0)]
    ring
  linarith

end com_125.RealMeasure_1
