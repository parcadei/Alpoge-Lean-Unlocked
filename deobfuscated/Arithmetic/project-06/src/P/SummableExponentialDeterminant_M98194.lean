module
public import P.AlgebraicRelationOfCofiniteSpecializat_M84902
import all P.ExistsLargeResidueCharacterSum_M53806
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

theorem summable_exponential_determinant (τ₁ τ₂ : ℍ) {a : ℝ} (ha : 0 < a) :
    Summable fun X : {X // PrescribedLocalFactors X τ₁ τ₂} => exp (-(a * (X.1.det : ℝ))) := by
  have inj : Function.Injective fun X : {X // PrescribedLocalFactors X τ₁ τ₂} => X.1 1 := fun X Y e => by
    have e0 : X.1 1 0 = Y.1 1 0 := congrFun e 0
    have e1 : X.1 1 1 = Y.1 1 1 := congrFun e 1
    have h := X.2.2
    rw [e0, e1, ← Y.2.2] at h
    have a0 : X.1 0 0 = Y.1 0 0 := by simpa [τ₁.im_ne_zero] using congrArg Complex.im h
    have a1 : X.1 0 1 = Y.1 0 1 := by simpa [a0] using h
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  refine (((EisensteinSeries.summable_norm_eisSummand (k := 4) (by norm_num) τ₁).comp_injective inj).mul_left
    (2 * (τ₁.im / (a * τ₂.im)) ^ 2)).of_nonneg_of_le (fun _ => (exp_pos _).le) fun X => ?_
  have d : (0 : ℝ) < X.1.det := Int.cast_pos.2 X.2.1
  have re := congrArg Complex.re X.2.2
  have im := congrArg Complex.im X.2.2
  have mixed_anticommutator_eq_scaled_delta := τ₁.im_pos
  have y2 := τ₂.im_pos
  have k : ‖(X.1 1 0 : ℂ) * τ₁ + X.1 1 1‖ ^ 2 = X.1.det * τ₁.im / τ₂.im := by
    rw [eq_div_iff y2.ne', Complex.sq_norm, Complex.normSq_apply, det_fin_two]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      coe_re, coe_im] at re im ⊢
    push_cast
    linear_combination (X.1 1 0 * τ₁.im) * re - (X.1 1 0 * τ₁.re + X.1 1 1) * im
  have e : 2 * (τ₁.im / (a * τ₂.im)) ^ 2 * ‖EisensteinSeries.eisSummand 4 (X.1 1) τ₁‖ = ((a * X.1.det) ^ 2 / 2)⁻¹ := by
    rw [EisensteinSeries.eisSummand, norm_zpow, _root_.zpow_neg, show (4 : ℤ) = (2 * 2 : ℕ) from rfl, zpow_natCast,
      pow_mul, k]
    field_simp
  rw [Function.comp_apply, e, exp_neg]
  have := mul_pos ha d
  exact inv_anti₀ (by positivity) (by linarith [quadratic_le_exp_of_nonneg this.le])

theorem local_factor_weight_formula (i : ℕ) {y : ℕ} (hy : 1 ≤ y) (U : Sub p) (τ₁ τ₂ : ℍ) :
    Summable fun X : {X // PrescribedLocalFactors X τ₁ τ₂} => wt i y U (dist_le_of_rare_residue_error p X.1) X.1.det := by
  have r : 0 < √(y : ℝ) := sqrt_pos.2 (Nat.cast_pos.2 hy)
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ((summable_exponential_determinant τ₁ τ₂ (a := 2 * π / √y) (by positivity)).add
    ((summable_exponential_determinant τ₁ τ₂ (a := 2 * π * √y / p ^ 2) (by positivity)).mul_left (y / p ^ (4 - i) : ℝ))).of_nonneg_of_le
    (fun _ => wt_nonneg _ _ _ _ _) fun X => add_le_add ?_ ?_ <;> split_ifs
  · exact le_of_eq (by congr 1; ring)
  · positivity
  · exact le_of_eq (by congr 2; ring)
  · positivity

theorem modular_expansion_condition_1.coefficient_product_le_scaled_weight (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) {X : matrix_degree_condition_1} (h : 0 < X.det) :
    (polynomial_coefficient_product c ψ X : ℝ) ≤ 2 * N₀ * wt t.1 t.2 ψ (dist_le_of_rare_residue_error p X) X.det := by
  have w := wt_nonneg t.1 t.2 ψ (dist_le_of_rare_residue_error p X) X.det
  obtain ⟨-, -, -, hei_109, -, -, mem_adjoint_orbit_approximation_1, -⟩ := H.2.2 ψ hψ
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h.le
  unfold polynomial_coefficient_product
  split_ifs
  · rw [Int.cast_zero]; positivity
  rcases le_or_gt m m₀ with k | k
  · have := (mem_adjoint_orbit_approximation_1 m (dist_le_of_rare_residue_error p X) (by omega) k (by rw [PrimeValuations.H.det_approx_eq, hm, Int.cast_natCast])).2
    rwa [hm, Int.cast_natCast]
  · rw [hei_109 _ _ (by omega), Int.cast_zero]; positivity

theorem modular_expansion_condition_1.level_le_scaled_coefficient_product (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) (y2 : t.2 ≤ p ^ (4 - t.1)) {X : matrix_degree_condition_1}
    (h : 0 < X.det) (wed_100 : modular_subgroup_condition t.2 ψ X) : (N₀ : ℤ) ≤ 1200 * polynomial_coefficient_product c ψ X := by
  obtain ⟨-, -, -, -, -, -, mem_adjoint_orbit_approximation_1, -⟩ := H.2.2 ψ hψ
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h.le
  obtain ⟨a, b, d⟩ := wed_100
  rw [hm] at d
  have d' : m ^ 2 ≤ t.2 := by exact_mod_cast d
  have m0 : 0 < m := by omega
  have k : m ≤ m₀ := le_trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ((d'.trans y2).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)))) H.2.1
  unfold polynomial_coefficient_product
  rw [if_neg fun ⟨k, g, e⟩ => a (by rw [e, PrimeValuations.H.residue_algebra_map_mul]; simp)]
  have h1 := (mem_adjoint_orbit_approximation_1 m (dist_le_of_rare_residue_error p X) m0 k (by rw [PrimeValuations.H.det_approx_eq, hm, Int.cast_natCast])).1
  have r : (m : ℝ) ≤ √t.2 := le_sqrt_of_sq_le (by exact_mod_cast d')
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) < √t.2 := (Nat.cast_pos.2 m0).trans_le r
  have h2 : (600 : ℝ)⁻¹ ≤ wt t.1 t.2 ψ (dist_le_of_rare_residue_error p X) m := by
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [if_pos b]
    refine (inv_anti₀ (exp_pos _) exp_two_pi_lt_six_hundred.le).trans ?_
    rw [← exp_neg, exp_le_exp, le_div_iff₀ tendsto_inv_pow_at_top_zero]
    nlinarith [pi_pos]
  rw [hm, ← Int.cast_le (R := ℝ)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) N₀)]

theorem scaled_coefficient_sum_bound (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) (mixed_anticommutator_eq_scaled_delta : 1 ≤ t.2) (y2 : t.2 ≤ p ^ (4 - t.1)) (τ₁ τ₂ : ℍ)
    (o : ℕ∞) (lo' : ∀ s : Finset matrix_degree_condition_1, (∀ X ∈ s, PrescribedLocalFactors X τ₁ τ₂ ∧ -X ∉ s) →
      ((24 * ∑ X ∈ s, polynomial_coefficient_product c ψ X).toNat : ℕ∞) ≤ o)
    (hi : ∃ s : Finset matrix_degree_condition_1, (∀ X ∈ s, PrescribedLocalFactors X τ₁ τ₂) ∧ o ≤ (24 * ∑ X ∈ s, polynomial_coefficient_product c ψ X).toNat) :
    ∃ μ : ℕ, o = μ ∧ N₀ * lo t.2 ψ τ₁ τ₂ ≤ 100 * μ ∧ μ ≤ 100 * N₀ * encard_ge_of_short_vector t.1 t.2 ψ τ₁ τ₂ := by
  classical
  obtain ⟨s, hs, ho⟩ := hi
  lift o to ℕ using ne_top_of_le_ne_top (ENat.coe_ne_top _) ho with μ
  refine ⟨μ, rfl, ?_, ?_⟩
  · unfold lo
    by_cases f : {X | PrescribedLocalFactors X τ₁ τ₂ ∧ modular_subgroup_condition t.2 ψ X}.Finite
    swap
    · rw [Set.Infinite.ncard f]; omega
    rw [Set.ncard_eq_toFinset_card _ f]
    set S := f.toFinset
    have hS : ∀ X, X ∈ S ↔ PrescribedLocalFactors X τ₁ τ₂ ∧ modular_subgroup_condition t.2 ψ X := fun X => f.mem_toFinset
    set s' := S.filter fun X => 0 < X 0 0 ∨ X 0 0 = 0 ∧ 0 < X 1 0
    have h1 := ENat.coe_le_coe.1 (lo' s' fun X a => ⟨((hS X).1 (Finset.mem_filter.1 a).1).1, fun b => by
      have a := (Finset.mem_filter.1 a).2
      have b := (Finset.mem_filter.1 b).2
      simp only [neg_apply] at b
      omega⟩)
    have h2 : S ⊆ s' ∪ s'.image Neg.neg := fun X a => by
      obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := (hS X).1 a
      by_cases b : 0 < X 0 0 ∨ X 0 0 = 0 ∧ 0 < X 1 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨a, b⟩)
      have r : dist_le_of_rare_residue_error p (-X) = -dist_le_of_rare_residue_error p X := by ext; simp
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨-X, Finset.mem_filter.2 ⟨(hS _).2
        ⟨neg_one_smul ℤ X ▸ (PrimeValuations.H.prescribed_local_factors_smul_iff (by simp)).2 a1, r ▸ neg_ne_zero.2 a2, r ▸ neg_mem a3,
          by simpa [det_neg] using le_one_sub_inv_mul⟩, ?_⟩, neg_neg X⟩)
      have : ¬(X 0 0 = 0 ∧ X 1 0 = 0) := fun z => by simpa [det_fin_two, z] using a1.1
      simp only [neg_apply]
      omega
    have h3 : S.card ≤ s'.card + s'.card := (Finset.card_le_card h2).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    have h4 := Finset.card_nsmul_le_sum s' (fun X => 1200 * polynomial_coefficient_product c ψ X) N₀ fun X a =>
      have a := (hS X).1 (Finset.mem_filter.1 a).1
      H.level_le_scaled_coefficient_product hψ y2 a.1.1 a.2
    rw [← Finset.mul_sum, nsmul_eq_mul, ← Nat.cast_mul, mul_comm s'.card] at h4
    have := Nat.mul_le_mul_left N₀ h3
    rw [mul_add] at this
    have h5 : (24 * ∑ i ∈ s', polynomial_coefficient_product c ψ i).toNat ≤ μ ∧ ((N₀ * s'.card : ℕ) : ℤ) ≤ 1200 * ∑ i ∈ s', polynomial_coefficient_product c ψ i :=
      ⟨h1, h4⟩
    omega
  · have m0 : 0 ≤ encard_ge_of_short_vector t.1 t.2 ψ τ₁ τ₂ := tsum_nonneg fun _ => wt_nonneg _ _ _ _ _
    have h1 : ∑ X ∈ s, wt t.1 t.2 ψ (dist_le_of_rare_residue_error p X) X.det ≤ encard_ge_of_short_vector t.1 t.2 ψ τ₁ τ₂ := by
      rw [← Finset.sum_subtype_of_mem _ hs]
      exact (local_factor_weight_formula t.1 mixed_anticommutator_eq_scaled_delta ψ τ₁ τ₂).sum_le_tsum _ fun _ _ => wt_nonneg _ _ _ _ _
    have h2 := Finset.sum_le_sum fun X a => H.coefficient_product_le_scaled_weight hψ (hs X a).1
    rw [← Finset.mul_sum, ← Int.cast_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N₀)
    have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N₀) m0
    have h5 := ENat.coe_le_coe.1 ho
    generalize ∑ X ∈ s, polynomial_coefficient_product c ψ X = z at h2 h5
    rcases (by omega : μ = 0 ∨ (μ : ℤ) ≤ 24 * z) with rfl | abv_100
    · rw [Nat.cast_zero]; linarith
    · have h7 : (μ : ℝ) ≤ 24 * z := by exact_mod_cast abv_100
      linarith

end PrimeValuations.E
