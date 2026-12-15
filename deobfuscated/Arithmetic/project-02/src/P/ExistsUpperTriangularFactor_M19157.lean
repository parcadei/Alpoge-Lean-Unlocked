module

public import P.AlgebraicRelationOfCofiniteSpecializat_M87624
public import P.UniformTestBounds_M33961
public import P.ExistsLocalReconstructionChart_M01257

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem translate_arithmetic_action (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem duplication_height_independent : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem inv_diagonal_mul_rows (j : Fin 2) :
    ((diagonal_unit t)⁻¹ * g) 0 j = t * g 0 j ∧ ((diagonal_unit t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := duplication_height_independent (diagonal_unit t)
  rw [translate_arithmetic_action, translate_arithmetic_action, h₀, h₁, h₂, h₃]
  simp [diagonal_unit]
theorem mul_diagonal_unit_inv_entries (i : Fin 2) :
    (g * (diagonal_unit t)⁻¹) i 0 = t * g i 0 ∧ (g * (diagonal_unit t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := duplication_height_independent (diagonal_unit t)
  rw [translate_arithmetic_action, translate_arithmetic_action, h₀, h₁, h₂, h₃]
  simp [diagonal_unit, mul_comm]
end Entries

theorem weighted_root_polynomial_eq_square : weighted_root_polynomial n Finset.univ (fun v => (b v : OnePoint K)) = univariate_auxiliary_polynomial b n * univariate_auxiliary_polynomial b n := by
  rw [weighted_root_polynomial, univariate_auxiliary_polynomial, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

theorem projective_substitution_formula {D : ℕ} {x y : K[X]} (h : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((projective_point_representative (l v))⁻¹ 1 0) * x + C ((projective_point_representative (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ projective_polynomial_combination (l v) x y := by
    rcases eq_or_ne (projective_polynomial_combination (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(duplication_height_independent _).2.2.1, (duplication_height_independent _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [projective_polynomial_combination] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [projective_polynomial_combination, sub_eq_neg_add]

theorem analytic_evaluation_of_special_linear (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = cont_diff_and_polynomial_of_linear_generators (x j) / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n)) (h₁ : ∀ j, g 1 j = cont_diff_and_polynomial_of_linear_generators (y j) / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n)) (v : Fin k) :
    local_matrix_condition_1 (b v : OnePoint K) ((algebraic_relation_of_cofinite_specializations (projective_point_representative (l v)) * diagonal_unit (polynomial_condition_of_compatibility (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := exists_factorization_exact_multiplicity n hb v
  have hu := pow_ne_zero (n v) (universal_support_ne_zero (b v))
  have hq₀ : cont_diff_and_polynomial_of_linear_generators q ≠ 0 := ne_zero_of_norm_le_mul (by rintro rfl; simp at hq)
  have row (i j) : ((algebraic_relation_of_cofinite_specializations (projective_point_representative (l v)))⁻¹ * g) i j =
      cont_diff_and_polynomial_of_linear_generators (C ((projective_point_representative (l v))⁻¹ i 0) * x j + C ((projective_point_representative (l v))⁻¹ i 1) * y j) / (exists_universal_support_polynomial (b v) ^ n v * cont_diff_and_polynomial_of_linear_generators q) := by
    rw [← map_inv, translate_arithmetic_action, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, transform_linear_factor, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(inv_diagonal_mul_rows _ _ j).1, row, polynomial_condition_of_compatibility, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact local_integrality_bound _ hq
  · obtain ⟨p, hp⟩ := projective_substitution_formula (h j) v
    rw [(inv_diagonal_mul_rows _ _ j).2, row, hp, polynomial_condition_of_compatibility, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, transform_linear_factor]
    convert local_integrality_bound p hq using 1
    field_simp
    ring

theorem analytic_evaluation_uniqueness (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = weighted_root_polynomial n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, PrescribedLocalFactors b (fun v => projective_point_representative (l v)) n G g ∧ g 0 0 = cont_diff_and_polynomial_of_linear_generators x / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) ∧ g 1 0 = cont_diff_and_polynomial_of_linear_generators y / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) := by
  have hQ := ne_zero_of_norm_le_mul (auxiliary_polynomial_ne_zero_1 b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![cont_diff_and_polynomial_of_linear_generators x / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n), cont_diff_and_polynomial_of_linear_generators x' / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n); cont_diff_and_polynomial_of_linear_generators y / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n), cont_diff_and_polynomial_of_linear_generators y' / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n)], by
      have := congrArg cont_diff_and_polynomial_of_linear_generators hd
      rw [weighted_root_polynomial_eq_square, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, analytic_evaluation_of_special_linear (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (diagonal_unit (rat_func_unit K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact local_integrality_bound _ (auxiliary_eval_ne_zero n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := linear_generators_mem_chart_at_infinity (G : ℤ) (p := p) (auxiliary_polynomial_ne_zero_1 b n)
      (by rw [nat_degree_auxiliary_polynomial]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := linear_generators_mem_chart_at_infinity (-G : ℤ) (p := p) (auxiliary_polynomial_ne_zero_1 b n)
      (by rw [nat_degree_auxiliary_polynomial]; omega)
    have hX : ((rat_func_unit K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [rat_func_unit]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (mul_diagonal_unit_inv_entries g _ 0).1 ▸ up h.1
    · rw [(mul_diagonal_unit_inv_entries g _ 0).2, hX]; exact down h'.1
    · exact (mul_diagonal_unit_inv_entries g _ 1).1 ▸ up h.2.1
    · rw [(mul_diagonal_unit_inv_entries g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

theorem exists_integral_curve_polynomial {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  have hd : gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f * hf' - f' * hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e - u * hf - u' * hf')⟩

theorem exists_upper_triangular_factor {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : cont_diff_and_polynomial_of_linear_generators f * g 1 0 = cont_diff_and_polynomial_of_linear_generators f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, local_vojta_condition (s : OnePoint K) ((g * (diagonal_unit t * elementary_sl_matrix β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonal_unit t * elementary_sl_matrix β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := upper_triangular_sl_factorization (g⁻¹ * SpecialLinearGroup.map cont_diff_and_polynomial_of_linear_generators κ) <| by
    rw [translate_arithmetic_action, (duplication_height_independent g).2.2.1, (duplication_height_independent g).2.2.2]
    change _ * cont_diff_and_polynomial_of_linear_generators f + _ * cont_diff_and_polynomial_of_linear_generators f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨polynomial_mem_finite_point_atlas s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
