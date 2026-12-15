import P.BasicHypothesis_M94436
import P.MulLePrimePowerWindow_M09640

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open w_arith MvPolynomial w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints
open Fintype (card)

namespace bounded_kernel_vector

theorem lem_100 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold power_growth_bound
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))

theorem le_iterate_of_growth {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lem_100 hG _)

theorem twice_square_le_power_growth (a g : ℕ) : g * (g + g) ≤ power_growth_bound a g := by
  unfold power_growth_bound
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem mul_growth_bound_le {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h_loc_102 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (le_iterate_of_growth h.1 8 g)
  exact (twice_square_le_power_growth a g).trans ((h.1.2 g).trans (h_loc_102.trans (h.2 g)))

end bounded_kernel_vector

open bounded_kernel_vector in
theorem basic_polynomial_hypothesis_1 : basic_hypothesis_2 := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA hme_100
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, dif_105, hlo_136⟩ := MultivariateArithmetic.GrowthDualityHypotheses.Pol_100.linear_system_solution_quot_size_bound.exi_129 M
  have he := MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_condition.injective_of_det_ne_zero M dif_105
  obtain ⟨l₀, hl₀⟩ := MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_condition.exists_index_outside_pivots M dif_105 hme_100
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_condition.extend_with_single e l₀
        (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have is_unit_of_matrix_base_change : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_condition.extend_with_single e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_condition.map_extend_with_single]
    congr 1
    · funext k
      simp only [Function.comp_apply, is_unit_of_matrix_base_change]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, is_unit_of_matrix_base_change]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mul_growth_bound_le hS g)
  have h_loc_23027 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded_1 g (N i j)) →
      Bounded_1 (G' g) N.det := fun N hN =>
    MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
        (by simpa using hsize) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_det_2 N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have eva_108 : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_condition.extend_with_single, Pi.add_apply, he.extend_apply,
          Pi.single_apply, eva_108, ↓reduceIte,
          add_zero]
      refine h_loc_23027 _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_condition.extend_with_single, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_neg (h_loc_23027 _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_condition.extend_with_single, Pi.add_apply, Function.extend_apply'
        _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact dif_105
  · have h := MultivariateArithmetic.exponential_integrability_inequality.intermediate_number_field_condition.row_relation_of_span M he l₀ hlo_136 m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
