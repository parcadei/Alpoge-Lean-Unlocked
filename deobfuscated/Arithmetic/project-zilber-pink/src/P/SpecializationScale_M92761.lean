module
public import P.ExistsAevalCompatibleSpecialization_M56185
public import Mathlib

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open com_125.RealMeasure_1

theorem specialization_mono {γ γ' e : ℝ} {om mem_domain_of_image_mem : ℕ → ℝ} (hγ : γ ≤ γ') (hom : om ≤ mem_domain_of_image_mem) :
    exists_aeval_compatible_specialization γ e om ≤ exists_aeval_compatible_specialization γ' e mem_domain_of_image_mem := by
  intro i
  have hp : weighted_sequence_term γ om i ≤ weighted_sequence_term γ' mem_domain_of_image_mem i := by
    unfold weighted_sequence_term
    split_ifs
    · exact add_le_add (hom 0) (max_le_max hγ le_rfl)
    · exact hom _
  have hx : function_adjusted_bound γ e om i ≤ function_adjusted_bound γ' e mem_domain_of_image_mem i := by
    unfold function_adjusted_bound
    exact max_le_max (by linarith [hom i]) le_rfl
  have hy : adjusted_scale_bound e om i ≤ adjusted_scale_bound e mem_domain_of_image_mem i := by
    unfold adjusted_scale_bound
    exact max_le_max (by linarith [hom i, hom (i + 1)]) le_rfl
  show (function_adjusted_bound γ e om i + adjusted_scale_bound e om i) / 2 ≤ (function_adjusted_bound γ' e mem_domain_of_image_mem i + adjusted_scale_bound e mem_domain_of_image_mem i) / 2
  linarith

theorem threshold_nonneg (γ e : ℝ) (om : ℕ → ℝ) : 0 ≤ exists_aeval_compatible_specialization γ e om := by
  intro i
  have h1 : 0 ≤ function_adjusted_bound γ e om i := by unfold function_adjusted_bound; exact le_max_right _ _
  have h2 : 0 ≤ adjusted_scale_bound e om i := by unfold adjusted_scale_bound; exact le_max_right _ _
  show 0 ≤ (function_adjusted_bound γ e om i + adjusted_scale_bound e om i) / 2
  linarith

theorem scale_map_max_zero (γ e : ℝ) (om : ℕ → ℝ) : exists_aeval_compatible_specialization (max γ 0) e om = exists_aeval_compatible_specialization γ e om := by
  have h : ∀ i, weighted_sequence_term (max γ 0) om i = weighted_sequence_term γ om i := by
    intro i
    unfold weighted_sequence_term
    rw [max_eq_left (le_max_right γ 0)]
  funext i
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, h]

theorem specialization_scale {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (om : ℕ → ℝ) :
    exists_aeval_compatible_specialization (τ * γ) (τ * e) (τ • om) = τ • exists_aeval_compatible_specialization γ e om := by
  funext i
  have hm : ∀ x : ℝ, max (τ * x) 0 = τ * max x 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
  have hp : weighted_sequence_term (τ * γ) (τ • om) i = τ * weighted_sequence_term γ om i := by
    unfold weighted_sequence_term
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, hm, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul]
  have hx : function_adjusted_bound (τ * γ) (τ * e) (τ • om) i = τ * function_adjusted_bound γ e om i := by
    unfold function_adjusted_bound
    rw [hp, ← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : adjusted_scale_bound (τ * e) (τ • om) i = τ * adjusted_scale_bound e om i := by
    unfold adjusted_scale_bound
    rw [← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [exists_aeval_compatible_specialization, Pi.smul_apply, smul_eq_mul, hx, hy]
  ring

theorem specialization_step_bound {γ e : ℝ} {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0)
    (i : ℕ) : 0 ≤ exists_aeval_compatible_specialization γ e om i - exists_aeval_compatible_specialization γ e om (i + 1) ∧
      exists_aeval_compatible_specialization γ e om i - exists_aeval_compatible_specialization γ e om (i + 1) ≤ max γ 0 := by
  have key : ∀ x y : ℝ, x ≤ y →
      0 ≤ max (y - e) 0 - max (x - e) 0 ∧ max (y - e) 0 - max (x - e) 0 ≤ y - x := by
    intro x y hxy
    constructor
    · have : max (x - e) 0 ≤ max (y - e) 0 := max_le_max (by linarith) le_rfl
      linarith
    · have h3 : max (y - e) 0 ≤ max (x - e) 0 + (y - x) := by
        apply max_le
        · have := le_max_left (x - e) 0
          linarith
        · have := le_max_right (x - e) 0
          linarith
      linarith
  have h_le_3601 : ∀ j, weighted_sequence_term γ om (j + 1) = om j := by
    intro j
    simp [weighted_sequence_term]
  have hY : ∀ j, adjusted_scale_bound e om j = function_adjusted_bound γ e om (j + 1) := by
    intro j
    simp only [adjusted_scale_bound, function_adjusted_bound, h_le_3601]
  have h_loc_3150 : ∀ j, exists_aeval_compatible_specialization γ e om j = (function_adjusted_bound γ e om j + function_adjusted_bound γ e om (j + 1)) / 2 := by
    intro j
    simp only [exists_aeval_compatible_specialization, hY]
  have hs : 0 ≤ (weighted_sequence_term γ om i + om i) - (weighted_sequence_term γ om (i + 2) + om (i + 2)) ∧
      (weighted_sequence_term γ om i + om i) - (weighted_sequence_term γ om (i + 2) + om (i + 2)) ≤ 4 * max γ 0 := by
    have p2 : weighted_sequence_term γ om (i + 2) = om (i + 1) := h_le_3601 (i + 1)
    have a : 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0 := h i
    have b : 0 ≤ om (i + 1) - om (i + 2) ∧ om (i + 1) - om (i + 2) ≤ max γ 0 := h (i + 1)
    rw [p2]
    cases i with
    | zero =>
      have p0 : weighted_sequence_term γ om 0 = om 0 + max γ 0 := by simp [weighted_sequence_term]
      rw [p0]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    | succ k =>
      have p1 : weighted_sequence_term γ om (k + 1) = om k := h_le_3601 k
      have c : 0 ≤ om k - om (k + 1) ∧ om k - om (k + 1) ≤ max γ 0 := h k
      rw [p1]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := hs
  have transfer_of_algebraic_independent_images : 0 ≤ function_adjusted_bound γ e om i - function_adjusted_bound γ e om (i + 2) ∧
      function_adjusted_bound γ e om i - function_adjusted_bound γ e om (i + 2) ≤
        ((weighted_sequence_term γ om i + om i) - (weighted_sequence_term γ om (i + 2) + om (i + 2))) / 2 := by
    have := key ((weighted_sequence_term γ om (i + 2) + om (i + 2)) / 2) ((weighted_sequence_term γ om i + om i) / 2) (by linarith)
    simp only [function_adjusted_bound]
    constructor <;> linarith [this.1, this.2]
  have t1 := h_loc_3150 i
  have t2 : exists_aeval_compatible_specialization γ e om (i + 1) = (function_adjusted_bound γ e om (i + 1) + function_adjusted_bound γ e om (i + 2)) / 2 := h_loc_3150 (i + 1)
  rw [t1, t2]
  constructor <;> linarith [transfer_of_algebraic_independent_images.1, transfer_of_algebraic_independent_images.2]

end com_125.ValuativeRankOneBounds
