import P.UniformLevelBound_M53159
import P.AnalyticAtMatrixOf_M58825
import P.AnalyticCoordinateData_M41451
import P.ExistsSymplecticActionWithShift_M15912
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry
open PolynomialMatrix_4 (E ContainsSpecialLinear_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def invariant_submodule_condition : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 5 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def lie_submodule_uniform_exponent_bound : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, period_matrix_bound_3 c T → lie_subspace_compatible 𝔩 T → PolynomialExpressionBound 𝔩 N →
  ∃ (q : ℕ) (v₀ : is_projective_tensor_power g r ℤ) (s₀ : IteratedIdealBounds r ℤ) (h_arg_6425 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_arg_6425 𝔩 ∧ quotient_curve_label g r ∈ h_arg_6425.normalizer ∧
    (SmallRangeSequence 𝔩 T → quotient_curve_label g r ∈ h_arg_6425) ∧ finite_index_span_condition (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425).toSubmodule ((N + 2) ^ e) ∧ finite_index_span_condition (analytic_composition_bound h_arg_6425) ((N + 2) ^ e) ∧
    finite_index_span_condition (ana_101 h_arg_6425) ((N + 2) ^ e)
def quartic_theta_matrix_submodule_condition : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔥 : Lie (g + r)) T N, period_matrix_bound_3 c T → SmallRangeSequence 𝔥 T → PolynomialExpressionBound 𝔥 N →
  ∃ (h l : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → upper_half_plane_relation (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    exists_uniform_bound_of_small_sq_integral 𝔥 = Submodule.span ℂ (Set.range fun k => toC (exists_derivation_over_algebraic_extension (h k))) ∧
    ∀ Y, Y ∈ exists_uniform_bound_of_small_sq_integral 𝔥 ↔ ∀ k, (toC (exists_derivation_over_algebraic_extension (l k)) * Y).trace = 0
namespace galois_equivariant_correspondence_growth
def matrix_submodule_condition_26 : Prop := ∃ e : ℕ, e = 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), EvenHeightInequalities j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
theorem uniform_level_bound.mono {g r M b b' : ℕ} (h : uniform_level_bound g r M b) (e : b ≤ b') : uniform_level_bound g r M b' := fun m n R hR hb =>
  h m n R hR (e.trans hb)
end galois_equivariant_correspondence_growth
end is_admissible_matrix

namespace differentiable_function_integral_estimate.R
open SiegelGeometry PolynomialMatrix_4
variable {g r M a b R₀ : ℕ} (hB₀ : ContainsSpecialLinear_1 R₀)
include hB₀
theorem exists_quartic_theta_relation (ha : a ≤ R₀) (hb : b ≤ R₀) : a + b ≤ E 1 R₀ := con_101 (k := 0) hB₀ (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
theorem card_order_ideal_le_1 (hg : g ≤ R₀) : Fintype.card (power_series_order_ideal g) ≤ E 1 R₀ := con_101 (k := 0) hB₀ (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
theorem card_index_product_le (hg : g ≤ R₀) : Fintype.card (power_series_order_ideal g × power_series_order_ideal g) ≤ E 1 R₀ := valuation_comparison_of_relations hB₀ (Le.le_card_order_ideal_pair (Le.measure_singleton_eq_zero hg))
theorem card_triple_index_le (hg : g ≤ R₀) : Fintype.card ((power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g)) ≤ E 1 R₀ := valuation_comparison_of_relations hB₀ (Le.le_card_order_ideal_quad (Le.measure_singleton_eq_zero hg))
theorem card_relation_witnesses_le (hg : g ≤ R₀) (hM : M ≤ R₀) : Fintype.card (FiniteRelationWitnesses g M) ≤ E 1 R₀ :=
  con_101 (k := 0) hB₀ (by simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
theorem card_admissible_matrices_le (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) : Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M) ≤ E 1 R₀ := by
  have : Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((Fintype.card_subtype_le _).trans (by simp)) 1)
  exact this.trans (con_101 (k := 0) hB₀ (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)))
theorem shift {j B c X Y : ℕ} (hb : b ≤ R₀) (hc : c ≤ R₀) (hY : Y ≤ 2 ^ X ^ c) (h : B ≤ E j (b + Y)) :
    B ≤ E (j + 1) (R₀ + X) := by
  have h1 := hb.trans (Nat.le_add_right R₀ X)
  have h2 := hc.trans (Nat.le_add_right R₀ X)
  have h3 := Nat.le_add_left X R₀
  replace hB₀ := hB₀.mono (Nat.le_add_right R₀ X)
  generalize R₀ + X = R at *
  rw [← exp_iterate_add]
  exact h.trans (bound_mono_right j ((Nat.add_le_add_left hY b).trans (con_101 (k := 0) hB₀ (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)))))
omit hB₀ in
theorem exists_power_bound_of_coeff (C k : ℕ) : ∃ c : ℕ, c = C + k ∧ ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, rfl, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
end differentiable_function_integral_estimate.R
