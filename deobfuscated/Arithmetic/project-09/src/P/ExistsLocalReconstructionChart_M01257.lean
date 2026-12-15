module

public import P.TangentMinorCrossIdentity_M64412
import P.ExistsIntegralCurvePolynomial_M21141

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis

section Split
variable {k : Type} [Field k] {ι : Type}
theorem exists_analytic_evaluation_pair (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ is_analytic_evaluation n N b l (∑ v ∈ N, n v - G) x y ∧
      is_analytic_evaluation n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = weighted_root_polynomial n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := FilteredRationalSections.exists_filtered_section_pair (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v - D, x, y, x', y', Nat.sub_le _ _, FilteredRationalSections.analytic_eval_iff_filtered_section.2 ?_, FilteredRationalSections.analytic_eval_iff_filtered_section.2 ?_,
    hd.trans (FilteredRationalSections.projective_factor_product_double n N b)⟩
  · rwa [show ∑ v ∈ N, n v - (∑ v ∈ N, n v - D) = D by omega]
  · rwa [show ∑ v ∈ N, n v + (∑ v ∈ N, n v - D) = D' by omega]
theorem analytic_evaluation_comparison {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N) {G : ℕ}
    {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : is_analytic_evaluation n N b l (∑ v ∈ N, n v - G) x y)
    (h' : is_analytic_evaluation n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = weighted_root_polynomial n N b) {f g : k[X]}
    (hfg : IsCoprime f g) : (f * y = g * x → weighted_order_difference (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → weighted_order_difference (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  rw [FilteredRationalSections.analytic_eval_iff_filtered_section] at h h'
  have hsum : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have has_matrix_derivative_at_ratio : x * y' - y * x' ≠ 0 := by
    rw [hd, ← FilteredRationalSections.projective_factor_product_double]
    exact FilteredRationalSections.projective_factor_product_ne_zero _ N b
  rw [FilteredRationalSections.difference_eq_sum_sub_twice_degree]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := FilteredRationalSections.degree_eq_of_coprime_relation hb h h' (by omega) has_matrix_derivative_at_ratio hfg e
    omega
  · have := FilteredRationalSections.sum_le_order_bound_of_ne hb h e
    omega
private theorem weighted_order_sum_dichotomy {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → weighted_order_sum a N f g = 2 * G) ∧ (f * y ≠ g * x → weighted_order_sum a N f g ≤ -(2 * G)) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint k → ℕ, a = fun v => 2 * n v :=
    ⟨fun v => a v / 2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_analytic_evaluation_pair n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => analytic_evaluation_comparison (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← FilteredRationalSections.projective_factor_product_double] at hd
  exact FilteredRationalSections.projective_factor_product_ne_zero _ _ _ hd.symm
theorem exists_local_reconstruction_chart (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, local_reconstruction_condition a N f g ∧ 0 ≤ weighted_order_sum a N f g := by
  obtain ⟨G, x, y, -, field_tower_derivation_property_of_uniformity⟩ := weighted_order_sum_dichotomy ha N
  obtain ⟨f, g, hfg, e⟩ := FilteredRationalSections.exists_integral_curve_polynomial x y
  have hG := (field_tower_derivation_property_of_uniformity f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [hG, (field_tower_derivation_property_of_uniformity f' g' h').1 e']
  · have := (field_tower_derivation_property_of_uniformity f' g' h').2 e'
    omega
theorem cross_mul_eq_of_positive_orders {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)} {f g f' g' : k[X]}
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < weighted_order_sum a N f g) (hp' : 0 < weighted_order_sum a N f' g') :
    f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, field_tower_derivation_property_of_uniformity⟩ := weighted_order_sum_dichotomy ha N
  have par : ∀ {f g : k[X]}, IsCoprime f g → 0 < weighted_order_sum a N f g → f * y = g * x := fun {f g} h hp => by
    by_contra e
    have := (field_tower_derivation_property_of_uniformity f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')
theorem rational_map_eq_of_cross_mul {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (e : f * g' = f' * g) :
    rational_map_apply f g = rational_map_apply f' g' := by
  obtain ⟨c, rfl, rfl⟩ := FilteredRationalSections.exists_common_factor_of_cross_mul h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (FilteredRationalSections.rational_map_scale_eq hu.ne_zero f g).symm
theorem abs_weighted_order_sum_sub_le (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |weighted_order_sum a N f g - weighted_order_sum a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  rw [weighted_order_sum, weighted_order_sum, weighted_order_difference, weighted_order_difference, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => FilteredRationalSections.prime_scale_abs_sub_le _ _ _ _ f g)
end Split

end Ari_102.PrimeLocalAnalysis
