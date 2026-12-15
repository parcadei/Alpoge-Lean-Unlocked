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
  ext; simp [binary_monomial_row]
theorem map_polynomial_coefficient_matrix (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (rectangular_polynomial_matrix q e e').map φ = rectangular_polynomial_matrix (q.map φ) e e' := by
  ext; simp only [Matrix.map_apply, rectangular_polynomial_matrix, coeff_mul_X_pow', coeff_map]; split_ifs <;> simp
theorem linear_form_map (φ : A →+* B) (α β : A) (e : ℕ) : (linear_form_mul_matrix α β e).map φ = linear_form_mul_matrix (φ α) (φ β) e := by
  ext; simp only [Matrix.map_apply, linear_form_mul_matrix]; split_ifs <;> simp
theorem affine_matrix_eq_coeff_matrix (α β : A) (e : ℕ) : linear_form_mul_matrix α β e = rectangular_polynomial_matrix (C α * X + C β) e (e + 1) := by
  ext i j; simp [linear_form_mul_matrix, rectangular_polynomial_matrix, add_mul, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
theorem symmetric_power_matrix_one (e : ℕ) : symmetric_power_matrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := PolynomialMatrices_1.symmetric_power_matrix_one e
theorem symmetric_power_matrix_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    symmetric_power_matrix (g * γ) e = symmetric_power_matrix γ e * symmetric_power_matrix g e := PolynomialMatrices_1.symmetric_power_matrix_mul g γ e
theorem binary_monomial_row_mul_symmetric_power (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : binary_monomial_row p e * symmetric_power_matrix γ e =
    binary_monomial_row (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := PolynomialMatrices_1.binary_monomial_row_mul_symmetric_power γ p e
end Ring
theorem det_symmetric_power_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (symmetric_power_matrix g e).det ≠ 0 :=
  PolynomialMatrices_1.det_symmetric_power_ne_zero hg e
theorem det_projective_point_matrix (s : OnePoint K) : (projective_point_matrix s).det = 1 := by
  cases s <;> simp [projective_point_matrix, Matrix.det_fin_two]
theorem one_point_factor_ne_zero (s : OnePoint K) : field_range_le_of_ratios_generate s ≠ 0 := by
  cases s <;> simp [field_range_le_of_ratios_generate, Prod.ext_iff]
theorem projective_matrix_coordinates (s : OnePoint K) : matrix_coordinate_pair (projective_point_matrix s) = field_range_le_of_ratios_generate s ∨ matrix_coordinate_pair (projective_point_matrix s) = -field_range_le_of_ratios_generate s := by
  cases s <;> simp [matrix_coordinate_pair, projective_point_matrix, field_range_le_of_ratios_generate]
theorem projective_row_vanishes_iff (v s : OnePoint K) :
    projective_point_matrix v 0 0 * (field_range_le_of_ratios_generate s).1 + projective_point_matrix v 0 1 * (field_range_le_of_ratios_generate s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [projective_point_matrix, field_range_le_of_ratios_generate, add_neg_eq_zero, eq_comm]
theorem projective_sequence_ultrafilter_bound {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • field_range_le_of_ratios_generate s := by
  by_cases h : p.2 = 0
  · refine ⟨OnePoint.infty, p.1, fun h1 => hp (Prod.ext h1 h),
      Prod.ext (by simp [field_range_le_of_ratios_generate]) (by simp [field_range_le_of_ratios_generate, h])⟩
  · exact ⟨(p.1 / p.2 : K), p.2, h, Prod.ext (by simp [field_range_le_of_ratios_generate, mul_div_cancel₀ _ h]) (by simp [field_range_le_of_ratios_generate])⟩
theorem exists_smul_projective_repr [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (field_range_le_of_ratios_generate s).1 + γ 0 1 * (field_range_le_of_ratios_generate s).2, γ 1 0 * (field_range_le_of_ratios_generate s).1 + γ 1 1 * (field_range_le_of_ratios_generate s).2) = c • field_range_le_of_ratios_generate (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h0 => hd (by simp [h, h0]), by simp [h, field_range_le_of_ratios_generate]⟩
    · exact ⟨γ 1 0, h, by simp [h, field_range_le_of_ratios_generate, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h0 => hd ?_, by simp [h, field_range_le_of_ratios_generate]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h0
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [h, field_range_le_of_ratios_generate, mul_div_cancel₀ _ h]⟩
private theorem coefficient_matrix_kernel_trivial {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (rectangular_polynomial_matrix q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := PolynomialMatrices_1.exists_polynomial_of_coefficients x
  rw [PolynomialMatrices_1.dimension_mul_polynomial q hf] at hx
  have h0 : q * f = 0 := PolynomialMatrices_1.eq_of_truncated_polynomial_eq (PolynomialMatrices_1.degree_mul_lt_add_1 hm hf)
    (by simp) (hx.trans (funext fun _ => by simp [PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients]))
  rw [(mul_eq_zero.1 h0).resolve_left hq]; funext; simp [PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients]
theorem polynomial_matrix_map_bound {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    int_102.Sub.exi_108 (M := M.toint_102) (rectangular_polynomial_matrix q e (e + m)) ⊥ = ⊥ :=
  int_102.Sub.comap_bot_of_trivial_kernel (coefficient_matrix_kernel_trivial hq hm)
theorem binary_monomial_bound_of_ne_zero {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    int_102.Sub.exi_108 (M := M.toint_102) (binary_monomial_row p (e + 1)) ⊥ = int_102.Sub.map (linear_form_mul_matrix p.2 (-p.1) e) ⊤ := by
  have hl : C p.2 * X + C (-p.1) ≠ 0 := fun h => hp (Prod.ext (by simpa using congrArg (coeff · 0) h)
    (by simpa using congrArg (coeff · 1) h))
  have h0 : binary_monomial_row p (e + 1) * linear_form_mul_matrix p.2 (-p.1) e = 0 := by
    ext u j
    have e1 : ∀ i : Fin (e + 1), ((i : ℕ) = j + 1 ↔ i = j.succ) := fun i => by simp [Fin.ext_iff]
    have e2 : ∀ i : Fin (e + 1), ((i : ℕ) = j ↔ i = j.castSucc) := fun i => by simp [Fin.ext_iff]
    simp only [Matrix.mul_apply, binary_monomial_row, linear_form_mul_matrix, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, e1, e2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_succ, Fin.val_castSucc, Matrix.zero_apply]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt j.2
    have a1 : e + 1 - 1 - (j + 1) = k := by omega
    have a2 : e + 1 - 1 - j = k + 1 := by omega
    rw [a1, a2]; ring
  have ht : Function.Surjective (binary_monomial_row p (e + 1)).mulVec := by
    intro c
    by_cases h2 : p.2 = 0
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
      exact ⟨Pi.single (Fin.last e) (c () / p.1 ^ e), funext fun ⟨⟩ => by simp [binary_monomial_row]; field_simp⟩
    · exact ⟨Pi.single 0 (c () / p.2 ^ e), funext fun ⟨⟩ => by simp [binary_monomial_row]; field_simp⟩
  have hs : ∀ y, (linear_form_mul_matrix p.2 (-p.1) e).mulVec y = 0 → y = 0 := fun y hy =>
    coefficient_matrix_kernel_trivial hl natDegree_linear_le y (by rwa [affine_matrix_eq_coeff_matrix] at hy)
  exact int_102.Sub.kernel_eq_image_of_exact h0 (PolynomialMatrices_1.exact_of_injective_surjective h0 hs ht (by simp))
theorem distinct_transform_block_matrix {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (exists_uniform_weight_relation : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => induced_rectangular_matrix (g i.1) (q i.1) _ i.2 j
    int_102.Sub.map (M := M.toint_102) J ⊤ = ⊤ ∧
      int_102.Sub.exi_108 (M := M.toint_102) J ⊥ = int_102.Sub.map (rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have blo_104 : ∀ x, J.mulVec x = 0 ↔ ∀ v, (induced_rectangular_matrix (g v) (q v) (e + ∑ w, q w)).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun ⟨v, i⟩ => congrFun (h v) i⟩
  have hex : ∀ x, J.mulVec x = 0 → ∃ y, (rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (g v) 0 ^ q v) e (e + ∑ w, q w)).mulVec y = x := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := PolynomialMatrices_1.exists_polynomial_of_coefficients x
    obtain ⟨u, hu, rfl⟩ := PolynomialMatrices_1.factor_zeros_on_open hg q exists_uniform_weight_relation hf ((blo_104 _).1 hx)
    exact ⟨_, PolynomialMatrices_1.dimension_mul_polynomial _ hu _⟩
  have h0 : J * rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (g v) 0 ^ q v) e (e + ∑ w, q w) = 0 := by
    ext r c
    obtain ⟨u, hu, hc⟩ := PolynomialMatrices_1.exists_polynomial_of_coefficients (Pi.single c (1 : K))
    have := congrFun ((blo_104 ((rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (g v) 0 ^ q v) e _).mulVec (Pi.single c 1))).2 fun v => by
      rw [hc, PolynomialMatrices_1.dimension_mul_polynomial _ hu]; exact PolynomialMatrices_1.mul_vec_product_eq_zero hg q hu v) r
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec_single] using this
  exact ⟨int_102.Sub.map_top_of_surjective_1 (PolynomialMatrices_1.surjective_of_ker_le_range hex (by simp)),
    int_102.Sub.kernel_eq_image_of_exact h0 hex⟩

namespace ThresholdIndexedPath
variable (Λ : ThresholdIndexedPath K)
theorem up_specialization (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.coordinate_derivative_of_simple_root f s) = s := by
  cases s <;> simp [up, coordinate_derivative_of_simple_root, (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f) _]
theorem specialization_up (f : ℕ) (s : OnePoint K) : Λ.coordinate_derivative_of_simple_root f (Λ.up f s) = s := by
  cases s <;> simp [up, coordinate_derivative_of_simple_root, (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f) _]
@[simp] theorem specialization_zero_identity (s : OnePoint K) : Λ.coordinate_derivative_of_simple_root 0 s = s := by
  cases s <;> simp [coordinate_derivative_of_simple_root]
@[simp] theorem specialization_eq_self (f : ℕ) (s : OnePoint K) : (tendsto_of_flat_valuation_transfer K).coordinate_derivative_of_simple_root f s = s := by
  cases s <;> simp [coordinate_derivative_of_simple_root, tendsto_of_flat_valuation_transfer]
theorem specialization_succ_compatibility (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.coordinate_derivative_of_simple_root (f + 1) s) = Λ.coordinate_derivative_of_simple_root f s := by
  have h : ∀ x, Λ.φ (Λ.φ.symm^[f] (Λ.φ.symm x)) = Λ.φ.symm^[f] x := fun x => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', RingEquiv.apply_symm_apply]
  cases s <;> simp [up, coordinate_derivative_of_simple_root, h]
theorem specialization_up_1 (f e : ℕ) (s : OnePoint K) : Λ.coordinate_derivative_of_simple_root f (Λ.up e s) = Λ.up e (Λ.coordinate_derivative_of_simple_root f s) := by
  have hc : Function.Commute Λ.φ.symm Λ.φ := fun x => by simp
  cases s <;> simp [up, coordinate_derivative_of_simple_root, (hc.iterate_iterate f e).eq]
theorem frobenius_projective_coordinates (s : OnePoint K) : field_range_le_of_ratios_generate (Λ.up 1 s) = (Λ.φ (field_range_le_of_ratios_generate s).1, Λ.φ (field_range_le_of_ratios_generate s).2) := by
  cases s <;> simp [up, field_range_le_of_ratios_generate]
end ThresholdIndexedPath
end weighted_atlas_transform
end Ari_102
