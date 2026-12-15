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
theorem translate_arithmetic_action (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem duplication_height_independent : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [adjugate_fin_two]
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
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_add, ← two_mul]; rfl

theorem projective_substitution_formula {D : ℕ} {x y : K[X]} (h : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((projective_point_representative (l v))⁻¹ 1 0) * x + C ((projective_point_representative (l v))⁻¹ 1 1) * y := by
  obtain ⟨-, -, h⟩ := h
  have key : (X - C (b v)) ^ (2 * n v) ∣ projective_polynomial_combination (l v) x y := by
    rcases h v (Finset.mem_univ v) with h | h
    · rw [h]; exact dvd_zero _
    · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)
  obtain ⟨-, -, h₁₀, h₁₁⟩ := duplication_height_independent (projective_point_representative (l v))
  rw [h₁₀, h₁₁]
  generalize l v = s at key
  induction s using OnePoint.rec with
  | infty =>
    convert key.neg_right using 1
    rw [show projective_point_representative (OnePoint.infty : OnePoint K) 1 0 = 1 from rfl,
      show projective_point_representative (OnePoint.infty : OnePoint K) 0 0 = 0 from rfl]
    simp [projective_polynomial_combination]
  | coe w =>
    convert key using 1
    rw [show projective_point_representative (w : OnePoint K) 1 0 = w from rfl, show projective_point_representative (w : OnePoint K) 0 0 = 1 from rfl]
    simp [projective_polynomial_combination]
    ring

private theorem mem_atlas_of_linear_generators {c : K} {r : RatFunc K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0)
    (h : r * cont_diff_and_polynomial_of_linear_generators q = cont_diff_and_polynomial_of_linear_generators p) : r ∈ Pol_101 (c : OnePoint K) := by
  rw [eq_div_of_mul_eq (ne_zero_of_norm_le_mul fun e => hq (by simp [e])) h]
  exact local_integrality_bound p hq

theorem analytic_evaluation_of_special_linear (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = cont_diff_and_polynomial_of_linear_generators (x j) / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n)) (h₁ : ∀ j, g 1 j = cont_diff_and_polynomial_of_linear_generators (y j) / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n)) (v : Fin k) :
    local_matrix_condition_1 (b v : OnePoint K) ((algebraic_relation_of_cofinite_specializations (projective_point_representative (l v)) * diagonal_unit (polynomial_condition_of_compatibility (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, hP⟩ := exists_factorization_exact_multiplicity n hb v
  have tan_101 : cont_diff_and_polynomial_of_linear_generators q ≠ 0 := ne_zero_of_norm_le_mul fun e => hq (by simp [e])
  have hP' : cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) = exists_universal_support_polynomial (b v) ^ n v * cont_diff_and_polynomial_of_linear_generators q := by rw [hP, map_mul, map_pow, transform_linear_factor]
  have row : ∀ i j, ((algebraic_relation_of_cofinite_specializations (projective_point_representative (l v)))⁻¹ * g) i j =
      cont_diff_and_polynomial_of_linear_generators (C ((projective_point_representative (l v))⁻¹ i 0) * x j + C ((projective_point_representative (l v))⁻¹ i 1) * y j) /
        cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) := fun i j => by
    rw [translate_arithmetic_action, h₀, h₁]
    fin_cases i <;> simp [adjugate_fin_two, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] <;> ring
  rw [local_matrix_condition_1, _root_.mul_inv_rev, Fin.forall_fin_two]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · refine mem_atlas_of_linear_generators (C ((projective_point_representative (l v))⁻¹ 0 0) * x j + C ((projective_point_representative (l v))⁻¹ 0 1) * y j) hq ?_
    rw [mul_assoc, (inv_diagonal_mul_rows _ _ j).1, row, hP']
    simp only [polynomial_condition_of_compatibility, Units.val_mk0]
    field_simp [universal_support_ne_zero]
  · obtain ⟨r, hr⟩ := projective_substitution_formula (h j) v
    refine mem_atlas_of_linear_generators r hq ?_
    rw [mul_assoc, (inv_diagonal_mul_rows _ _ j).2, row, hP', hr, map_mul, map_pow, transform_linear_factor]
    simp only [polynomial_condition_of_compatibility, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [universal_support_ne_zero]
    ring

theorem analytic_evaluation_uniqueness (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = weighted_root_polynomial n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, PrescribedLocalFactors b (fun v => projective_point_representative (l v)) n G g ∧ g 0 0 = cont_diff_and_polynomial_of_linear_generators x / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) ∧ g 1 0 = cont_diff_and_polynomial_of_linear_generators y / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) := by
  have hP := ne_zero_of_norm_le_mul (auxiliary_polynomial_ne_zero_1 b n)
  have dif_105 : cont_diff_and_polynomial_of_linear_generators x * cont_diff_and_polynomial_of_linear_generators y' - cont_diff_and_polynomial_of_linear_generators x' * cont_diff_and_polynomial_of_linear_generators y = cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) * cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) := by
    rw [← map_mul cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n), ← weighted_root_polynomial_eq_square, ← hd]
    simp only [map_sub, map_mul]
    ring
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![cont_diff_and_polynomial_of_linear_generators x / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n), cont_diff_and_polynomial_of_linear_generators x' / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n);
      cont_diff_and_polynomial_of_linear_generators y / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n), cont_diff_and_polynomial_of_linear_generators y' / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n)], by
        rw [det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div, dif_105,
          div_self (mul_ne_zero hP hP)]⟩
  have h₀ : ∀ j, g 0 j = cont_diff_and_polynomial_of_linear_generators (![x, x'] j) / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) := fun j => by fin_cases j <;> rfl
  have h₁ : ∀ j, g 1 j = cont_diff_and_polynomial_of_linear_generators (![y, y'] j) / cont_diff_and_polynomial_of_linear_generators (univariate_auxiliary_polynomial b n) := fun j => by fin_cases j <;> rfl
  have hs : ∀ j, is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l
      (![∑ v, n v - G, ∑ v, n v + G] j)
      (![x, x'] j) (![y, y'] j) := fun j => by fin_cases j <;> assumption
  have hN := nat_degree_auxiliary_polynomial b n
  obtain ⟨hx, hy, -⟩ := h
  obtain ⟨hx', hy', -⟩ := h'
  refine ⟨g, ⟨fun v => ⟨_, analytic_evaluation_of_special_linear hb g hs h₀ h₁ v, (mul_inv_cancel_left _ _).symm⟩,
    fun s hs i j => ?_,
    ⟨g * (diagonal_unit (rat_func_unit K G))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩⟩, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> exact local_integrality_bound _ (auxiliary_eval_ne_zero n hs)
  · simp only [local_matrix_condition_1, Fin.forall_fin_two, mul_diagonal_unit_inv_entries, h₀, h₁, rat_func_unit, Units.val_inv_eq_inv_val,
      Units.val_mk0, ← zpow_natCast, ← _root_.zpow_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact linear_generators_mem_chart_at_infinity _ (auxiliary_polynomial_ne_zero_1 b n) (by simp; omega)

theorem exists_integral_curve_polynomial {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero ?_, ?_⟩
  · rw [Ne, gcd_eq_zero_iff]; tauto
  rw [mul_comm (x / _), mul_comm (y / _), ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y),
    ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]

theorem exists_upper_triangular_factor {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : cont_diff_and_polynomial_of_linear_generators f * g 1 0 = cont_diff_and_polynomial_of_linear_generators f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, local_vojta_condition (s : OnePoint K) ((g * (diagonal_unit t * elementary_sl_matrix β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonal_unit t * elementary_sl_matrix β)) i j) := by
  obtain ⟨a, c, hac⟩ := hf
  have h_le_8098 : cont_diff_and_polynomial_of_linear_generators a * cont_diff_and_polynomial_of_linear_generators f + cont_diff_and_polynomial_of_linear_generators c * cont_diff_and_polynomial_of_linear_generators f' = 1 := by simpa using congrArg cont_diff_and_polynomial_of_linear_generators hac
  have dif_105 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.det_coe
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = cont_diff_and_polynomial_of_linear_generators a * g 0 0 + cont_diff_and_polynomial_of_linear_generators c * g 1 0 := ⟨_, rfl⟩
  have e₀ : g 0 0 = cont_diff_and_polynomial_of_linear_generators f * ℓ := by linear_combination (-g 0 0) * h_le_8098 - cont_diff_and_polynomial_of_linear_generators c * h - cont_diff_and_polynomial_of_linear_generators f * hℓ
  have e₁ : g 1 0 = cont_diff_and_polynomial_of_linear_generators f' * ℓ := by linear_combination (-g 1 0) * h_le_8098 + cont_diff_and_polynomial_of_linear_generators a * h - cont_diff_and_polynomial_of_linear_generators f' * hℓ
  have h_ne_zero_134 : ℓ ≠ 0 := fun h0 => by simp [e₀, e₁, h0] at dif_105
  have hinv : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ h_ne_zero_134
  obtain ⟨β, hβ⟩ : ∃ β, β = -ℓ * (cont_diff_and_polynomial_of_linear_generators a * g 0 1 + cont_diff_and_polynomial_of_linear_generators c * g 1 1) := ⟨_, rfl⟩
  have hM : ∀ i j, (g * (diagonal_unit (Units.mk0 ℓ h_ne_zero_134) * elementary_sl_matrix β)) i j = cont_diff_and_polynomial_of_linear_generators (!![f, -c; f', a] i j) := by
    simp only [Fin.forall_fin_two, translate_arithmetic_action]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [diagonal_unit, elementary_sl_matrix]
    · linear_combination ℓ⁻¹ * e₀ + cont_diff_and_polynomial_of_linear_generators f * hinv
    · linear_combination (-(g 0 0) * (cont_diff_and_polynomial_of_linear_generators a * g 0 1 + cont_diff_and_polynomial_of_linear_generators c * g 1 1)) * hinv - cont_diff_and_polynomial_of_linear_generators c * dif_105
        + g 0 1 * hℓ + g 0 0 * ℓ⁻¹ * hβ
    · linear_combination ℓ⁻¹ * e₁ + cont_diff_and_polynomial_of_linear_generators f' * hinv
    · linear_combination (-(g 1 0) * (cont_diff_and_polynomial_of_linear_generators a * g 0 1 + cont_diff_and_polynomial_of_linear_generators c * g 1 1)) * hinv + cont_diff_and_polynomial_of_linear_generators a * dif_105
        + g 1 1 * hℓ + g 1 0 * ℓ⁻¹ * hβ
  have hs := congrArg (eval s) hac
  simp only [eval_add, eval_mul, eval_one] at hs
  refine ⟨Units.mk0 ℓ h_ne_zero_134, β, ⟨!![f.eval s, -c.eval s; f'.eval s, a.eval s], by
    rw [det_fin_two_of]; linear_combination hs⟩, rfl, rfl, fun i j => ?_⟩
  rw [hM]
  refine ⟨local_section_valuation_estimate.1 (polynomial_mem_finite_point_atlas s _), ?_⟩
  rw [RatFunc.eval_algebraMap]
  fin_cases i <;> fin_cases j <;> simp

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
