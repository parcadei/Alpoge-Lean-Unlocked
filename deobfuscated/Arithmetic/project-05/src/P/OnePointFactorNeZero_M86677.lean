module

public import P.FieldRangeLeOfRatiosGenerate_M75980
import P.InfinitePlaceLogSum_M76010
import P.ExistsUniformIndepResiduePair_M41742

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem map_symmetric_power_matrix (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (symmetric_power_matrix g e).map φ = symmetric_power_matrix (g.map φ) e := PolynomialMatrices_1.map_symmetric_power_matrix φ g e
theorem map_binary_monomial_row (φ : A →+* B) (p : A × A) (e : ℕ) : (binary_monomial_row p e).map φ = binary_monomial_row (φ p.1, φ p.2) e := by
  ext u i
  simp [binary_monomial_row]
theorem map_polynomial_coefficient_matrix (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (rectangular_polynomial_matrix q e e').map φ = rectangular_polynomial_matrix (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, rectangular_polynomial_matrix, rectangular_polynomial_matrix, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
theorem linear_form_map (φ : A →+* B) (α β : A) (e : ℕ) : (linear_form_mul_matrix α β e).map φ = linear_form_mul_matrix (φ α) (φ β) e := by
  ext i j
  simp [linear_form_mul_matrix, apply_ite φ]
theorem affine_matrix_eq_coeff_matrix (α β : A) (e : ℕ) : linear_form_mul_matrix α β e = rectangular_polynomial_matrix (C α * X + C β) e (e + 1) := by
  ext i j
  rw [rectangular_polynomial_matrix, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, linear_form_mul_matrix]
theorem symmetric_power_matrix_one (e : ℕ) : symmetric_power_matrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := PolynomialMatrices_1.symmetric_power_matrix_one e
theorem symmetric_power_matrix_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    symmetric_power_matrix (g * γ) e = symmetric_power_matrix γ e * symmetric_power_matrix g e := PolynomialMatrices_1.symmetric_power_matrix_mul g γ e
theorem binary_monomial_row_mul_symmetric_power (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : binary_monomial_row p e * symmetric_power_matrix γ e =
    binary_monomial_row (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := PolynomialMatrices_1.binary_monomial_row_mul_symmetric_power γ p e
end Ring
theorem det_symmetric_power_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (symmetric_power_matrix g e).det ≠ 0 :=
  PolynomialMatrices_1.det_symmetric_power_ne_zero hg e
theorem det_projective_point_matrix (s : OnePoint K) : (projective_point_matrix s).det = 1 := by
  cases s <;> simp [projective_point_matrix]
theorem one_point_factor_ne_zero (s : OnePoint K) : field_range_le_of_ratios_generate s ≠ 0 := by
  cases s <;> simp [field_range_le_of_ratios_generate]
theorem projective_matrix_coordinates (s : OnePoint K) : matrix_coordinate_pair (projective_point_matrix s) = field_range_le_of_ratios_generate s ∨ matrix_coordinate_pair (projective_point_matrix s) = -field_range_le_of_ratios_generate s := by
  cases s <;> simp [projective_point_matrix, matrix_coordinate_pair, field_range_le_of_ratios_generate]
theorem projective_row_vanishes_iff (v s : OnePoint K) :
    projective_point_matrix v 0 0 * (field_range_le_of_ratios_generate s).1 + projective_point_matrix v 0 1 * (field_range_le_of_ratios_generate s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [projective_point_matrix, field_range_le_of_ratios_generate, add_neg_eq_zero, eq_comm]
theorem projective_sequence_ultrafilter_bound {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • field_range_le_of_ratios_generate s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [field_range_le_of_ratios_generate]⟩
  · exact ⟨(a / b : K), b, hb, by simp [field_range_le_of_ratios_generate, mul_div_cancel₀ a hb]⟩
theorem exists_smul_projective_repr [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (field_range_le_of_ratios_generate s).1 + γ 0 1 * (field_range_le_of_ratios_generate s).2, γ 1 0 * (field_range_le_of_ratios_generate s).1 + γ 1 1 * (field_range_le_of_ratios_generate s).2) = c • field_range_le_of_ratios_generate (γ • s) := by
  have dif_105 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => dif_105 (by simp [h, h']), by simp [field_range_le_of_ratios_generate, h]⟩
    · exact ⟨γ 1 0, h, by simp [field_range_le_of_ratios_generate, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => dif_105 ?_, by simp [field_range_le_of_ratios_generate, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [field_range_le_of_ratios_generate, mul_div_cancel₀ _ h]⟩
private theorem coefficient_matrix_kernel_trivial {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (rectangular_polynomial_matrix q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := PolynomialMatrices_1.exists_polynomial_of_coefficients x
  rw [PolynomialMatrices_1.dimension_mul_polynomial q hf] at hx
  rw [(mul_eq_zero.1 (PolynomialMatrices_1.eq_of_truncated_polynomial_eq (f' := 0) (PolynomialMatrices_1.degree_mul_lt_add_1 hm hf) (by simp) hx)).resolve_left hq]
  rfl
theorem polynomial_matrix_map_bound {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    int_102.Sub.exi_108 (M := M.toint_102) (rectangular_polynomial_matrix q e (e + m)) ⊥ = ⊥ :=
  int_102.Sub.comap_bot_of_trivial_kernel (coefficient_matrix_kernel_trivial hq hm)
theorem binary_monomial_bound_of_ne_zero {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    int_102.Sub.exi_108 (M := M.toint_102) (binary_monomial_row p (e + 1)) ⊥ = int_102.Sub.map (linear_form_mul_matrix p.2 (-p.1) e) ⊤ := by
  have h₀ : binary_monomial_row p (e + 1) * linear_form_mul_matrix p.2 (-p.1) e = 0 := by
    ext u j
    have h := PolynomialMatrices_1.residue_congr_mul p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1 + (e - 1) = e by have := j.2; omega, PolynomialMatrices_1.generating_point_specialization p 1, PolynomialMatrices_1.generating_point_specialization p e] at h
    rw [affine_matrix_eq_coeff_matrix]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine int_102.Sub.kernel_eq_image_of_exact h₀ (PolynomialMatrices_1.exact_of_injective_surjective h₀ ?_ ?_ (by simp))
  · rw [affine_matrix_eq_coeff_matrix]
    refine coefficient_matrix_kernel_trivial (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have : ∃ i, binary_monomial_row p (e + 1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [binary_monomial_row] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [binary_monomial_row, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y () / binary_monomial_row p (e + 1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
theorem distinct_transform_block_matrix {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (exists_uniform_weight_relation : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => induced_rectangular_matrix (g i.1) (q i.1) _ i.2 j
    int_102.Sub.map (M := M.toint_102) J ⊤ = ⊤ ∧
      int_102.Sub.exi_108 (M := M.toint_102) J ⊥ = int_102.Sub.map (rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have blo_104 : ∀ x, J.mulVec x = 0 ↔ ∀ v, (induced_rectangular_matrix (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have exists_det_difference_representation : ∀ x, J.mulVec x = 0 → ∃ y, (rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (g v) 0 ^ q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := PolynomialMatrices_1.exists_polynomial_of_coefficients x
    obtain ⟨u, hu, rfl⟩ := PolynomialMatrices_1.factor_zeros_on_open hg q exists_uniform_weight_relation hf ((blo_104 _).1 hx)
    exact ⟨_, PolynomialMatrices_1.dimension_mul_polynomial _ hu _⟩
  refine ⟨int_102.Sub.map_top_of_surjective_1 (PolynomialMatrices_1.surjective_of_ker_le_range exists_det_difference_representation (by simp)),
    int_102.Sub.kernel_eq_image_of_exact ?_ exists_det_difference_representation⟩
  ext i j
  exact congrFun ((blo_104 _).2 (PolynomialMatrices_1.mul_vec_product_eq_zero hg q (PolynomialMatrices_1.degree_pow_lt_of_fin j))) i

namespace ThresholdIndexedPath
variable (Λ : ThresholdIndexedPath K)
theorem up_specialization (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.coordinate_derivative_of_simple_root f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
theorem specialization_up (f : ℕ) (s : OnePoint K) : Λ.coordinate_derivative_of_simple_root f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
@[simp] theorem specialization_zero_identity (s : OnePoint K) : Λ.coordinate_derivative_of_simple_root 0 s = s := by
  cases s <;> rfl
@[simp] theorem specialization_eq_self (f : ℕ) (s : OnePoint K) : (tendsto_of_flat_valuation_transfer K).coordinate_derivative_of_simple_root f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
theorem specialization_succ_compatibility (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.coordinate_derivative_of_simple_root (f + 1) s) = Λ.coordinate_derivative_of_simple_root f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
theorem specialization_up_1 (f e : ℕ) (s : OnePoint K) : Λ.coordinate_derivative_of_simple_root f (Λ.up e s) = Λ.up e (Λ.coordinate_derivative_of_simple_root f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h : Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
theorem frobenius_projective_coordinates (s : OnePoint K) : field_range_le_of_ratios_generate (Λ.up 1 s) = (Λ.φ (field_range_le_of_ratios_generate s).1, Λ.φ (field_range_le_of_ratios_generate s).2) := by
  cases s <;> simp [field_range_le_of_ratios_generate, up]
end ThresholdIndexedPath
end weighted_atlas_transform
end Ari_102
