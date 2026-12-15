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
open FilteredRationalSections in
theorem exists_analytic_evaluation_pair (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ is_analytic_evaluation n N b l (∑ v ∈ N, n v - G) x y ∧
      is_analytic_evaluation n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = weighted_root_polynomial n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := exists_filtered_section_pair (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hs
  exact ⟨∑ v ∈ N, n v - D, x, y, x', y', by omega, analytic_eval_iff_filtered_section.2 (by convert h using 1; omega),
    analytic_eval_iff_filtered_section.2 (by convert h' using 1; omega), projective_factor_product_double n N b ▸ hd⟩
open FilteredRationalSections in
theorem analytic_evaluation_comparison {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N)
    {G : ℕ} {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : is_analytic_evaluation n N b l (∑ v ∈ N, n v - G) x y)
    (h' : is_analytic_evaluation n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = weighted_root_polynomial n N b)
    {f g : k[X]} (hfg : IsCoprime f g) :
    (f * y = g * x → weighted_order_difference (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → weighted_order_difference (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  have hs : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum ..).symm
  have h0 : x * y' - y * x' ≠ 0 := hd ▸ projective_factor_product_double n N b ▸ projective_factor_product_ne_zero _ N b
  rw [difference_eq_sum_sub_twice_degree]
  have s := analytic_eval_iff_filtered_section.1 h; have s' := analytic_eval_iff_filtered_section.1 h'
  exact ⟨fun e => by have := degree_eq_of_coprime_relation hb s s' (by omega) h0 hfg e; omega,
    fun e => by have := sum_le_order_bound_of_ne hb s e; omega⟩
private theorem weighted_order_sum_dichotomy {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → weighted_order_sum a N f g = 2 * G) ∧ (f * y ≠ g * x → weighted_order_sum a N f g ≤ -(2 * G)) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ :=
    exists_analytic_evaluation_pair (fun v => a v / 2) N id id (Set.injOn_id _)
  have complex_linear_part_basis : (fun v => 2 * (a v / 2)) = a := funext fun v => Nat.two_mul_div_two_of_even (ha v)
  refine ⟨G, x, y, ?_, fun f g hfg => complex_linear_part_basis ▸ analytic_evaluation_comparison (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! hxy
  exact FilteredRationalSections.projective_factor_product_ne_zero (fun v => 2 * (a v / 2)) N id
    (by rw [FilteredRationalSections.projective_factor_product_double, ← hd, hxy.1, hxy.2]; ring)
theorem exists_local_reconstruction_chart (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, local_reconstruction_condition a N f g ∧ 0 ≤ weighted_order_sum a N f g := by
  obtain ⟨G, x, y, -, hax⟩ := weighted_order_sum_dichotomy ha N
  obtain ⟨f, g, hfg, e⟩ := FilteredRationalSections.exists_integral_curve_polynomial x y
  have hG := (hax f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [(hax f' g' h').1 e', hG]
  · have := (hax f' g' h').2 e'; omega
theorem cross_mul_eq_of_positive_orders {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)}
    {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < weighted_order_sum a N f g)
    (hp' : 0 < weighted_order_sum a N f' g') : f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, hax⟩ := weighted_order_sum_dichotomy ha N
  have e : f * y = g * x := by_contra fun e => by have := (hax _ _ h).2 e; omega
  have e' : f' * y = g' * x := by_contra fun e => by have := (hax _ _ h').2 e; omega
  rw [← sub_eq_zero]
  rcases hxy with hx | hy
  · exact (mul_eq_zero.1 (by linear_combination f' * e - f * e' :
      (f * g' - f' * g) * x = 0)).resolve_right hx
  · exact (mul_eq_zero.1 (by linear_combination g' * e - g * e' :
      (f * g' - f' * g) * y = 0)).resolve_right hy
theorem rational_map_eq_of_cross_mul {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : rational_map_apply f g = rational_map_apply f' g' := by
  obtain ⟨c, rfl, rfl⟩ :=
    FilteredRationalSections.exists_common_factor_of_cross_mul h (by rw [e, mul_comm] : f * g' = g * f')
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f)
    (dvd_mul_right c g))
  exact (FilteredRationalSections.rational_map_scale_eq hu.ne_zero f g).symm
theorem abs_weighted_order_sum_sub_le (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |weighted_order_sum a N f g - weighted_order_sum a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  simp only [weighted_order_sum, weighted_order_difference, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => FilteredRationalSections.prime_scale_abs_sub_le _ _ _ _ f g)
end Split

end Ari_102.PrimeLocalAnalysis
