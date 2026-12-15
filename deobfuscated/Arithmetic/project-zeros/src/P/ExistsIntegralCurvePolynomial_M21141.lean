module
public import P.FgAdjoinAndIsTranscendenceBasis_M15191

@[expose] public section

open Polynomial
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FilteredRationalSections

variable {k : Type} [Field k] {ι : Type}

open Classical in
def rational_function_order (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if projective_polynomial_combination l f g = 0 then 0 else a - finite_place_order b (polynomial_pair_index f g) (projective_polynomial_combination l f g)

def polynomial_pair_order (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, rational_function_order (a v) (b v) (l v) f g + polynomial_pair_index f g

theorem prime_scale_eq_sub_twice (a : ℕ) (b l : OnePoint k) (f g : k[X]) : submodule_le_of_prime_scale a b l f g = a - 2 * rational_function_order a b l f g := by
  unfold submodule_le_of_prime_scale rational_function_order
  split_ifs <;> omega

theorem difference_eq_sum_sub_twice_degree (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    weighted_order_difference a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * polynomial_pair_order a N b l f g := by
  simp only [weighted_order_difference, polynomial_pair_order, prime_scale_eq_sub_twice, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast; ring

theorem nat_degree_projective_combination_le_2 (l : OnePoint k) (f g : k[X]) : (projective_polynomial_combination l f g).natDegree ≤ polynomial_pair_index f g :=
  nat_degree_projective_combination_le (D := polynomial_pair_index f g) l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem exists_filtered_section_multiple (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ FilteredRationalSection a N b l (polynomial_pair_order a N b l f g) (c * f) (c * g) := by
  set m : ι → ℕ := fun v => rational_function_order (a v) (b v) (l v) f g
  have hc := nat_degree_factor_product_le m N b
  refine ⟨projective_factor_product m N b, projective_factor_product_ne_zero m N b, ⟨?_, ?_, fun v wed_100 => ?_⟩⟩
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_left _ _))
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_right _ _))
  rw [projective_combination_mul]
  by_cases h0 : projective_polynomial_combination (l v) f g = 0
  · rw [h0, mul_zero]; exact eq_zero_of_valuation_independence _ _ _
  have hq := nat_degree_projective_combination_le_2 (l v) f g
  refine ((padic_condition_factor_product m b wed_100).mul hc hq ((pullback_place_iff hq).2 (Or.inr le_rfl))).mono ?_
  simp only [m, rational_function_order, h0, ↓reduceIte]; omega

theorem sum_le_order_bound_of_ne (hb : Set.InjOn b N) (h : FilteredRationalSection a N b l D x y) (eva_108 : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ polynomial_pair_order a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := exists_filtered_section_multiple a N b l f g
  refine hs.bound_of_disjoint_prime_supports hb h ?_
  rw [show c * f * y - c * g * x = c * (f * y - g * x) by ring]
  exact mul_ne_zero hc (sub_ne_zero.2 eva_108)

theorem exists_common_factor_of_cross_mul (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨u, w, huw⟩ := hfg
  exact ⟨u * x + w * y, by linear_combination (-x) * huw - w * e, by linear_combination (-y) * huw + u * e⟩

theorem polynomial_pair_index_mul {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    polynomial_pair_index (c * f) (c * g) = c.natDegree + polynomial_pair_index f g := by
  have h_loc_19828 : ¬ (f = 0 ∧ g = 0) := fun ⟨hf, hg⟩ => not_isCoprime_zero_zero (hf ▸ hg ▸ hfg)
  unfold polynomial_pair_index
  by_cases hf : f = 0
  · have hg : g ≠ 0 := fun hg => h_loc_19828 ⟨hf, hg⟩
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]; omega

theorem section_index_le_of_multiple (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : FilteredRationalSection a N b l D (c * f) (c * g)) : polynomial_pair_order a N b l f g ≤ D := by
  have hl : polynomial_pair_index (c * f) (c * g) ≤ D := max_le h.has_deriv_at_linear_exp_action h.exists_gl_of_dyadic_inverse
  rw [polynomial_pair_index_mul hc hfg] at hl
  obtain ⟨E, rfl⟩ : ∃ E, D = E + polynomial_pair_index f g := ⟨D - polynomial_pair_index f g, by omega⟩
  have h_loc_15537 : c.natDegree ≤ E := by omega
  have wed_100 : ∀ v ∈ N, padic_matrix_polynomial_condition (b v) E (rational_function_order (a v) (b v) (l v) f g) c := by
    intro v wed_100
    by_cases h0 : projective_polynomial_combination (l v) f g = 0
    · simp only [rational_function_order, h0, ↓reduceIte]; exact padic_condition_zero _ _ _
    have hq := nat_degree_projective_combination_le_2 (l v) f g
    have h1 := h.exists_computable_phase_bound v wed_100
    rw [projective_combination_mul, padic_polynomial_condition_iff_le_order (mul_ne_zero hc h0) (natDegree_mul_le.trans (add_le_add h_loc_15537 hq)),
      one_point_order_mul _ h_loc_15537 hq hc h0] at h1
    rw [padic_polynomial_condition_iff_le_order hc h_loc_15537]; simp only [rational_function_order, h0, ↓reduceIte]; omega
  obtain ⟨e, -, he, -, -⟩ := exists_projective_factorization (fun v => rational_function_order (a v) (b v) (l v) f g) b N hb hc h_loc_15537 wed_100
  simp only [polynomial_pair_order]; omega

theorem degree_eq_of_coprime_relation (hb : Set.InjOn b N) (h : FilteredRationalSection a N b l D x y) (h' : FilteredRationalSection a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    polynomial_pair_order a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := exists_common_factor_of_cross_mul hfg e
  have hc : c ≠ 0 := by rintro rfl; simp at hd
  have eva_108 : f * y' ≠ g * x' := fun e' => hd (by linear_combination c * e')
  have := sum_le_order_bound_of_ne hb h' eva_108
  have := section_index_le_of_multiple hb hfg hc h
  omega

theorem exists_integral_curve_polynomial (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hx, hy, hu⟩ := extract_gcd x y
  refine ⟨f, g, (gcd_isUnit_iff f g).1 hu, ?_⟩
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  ring

theorem coordinate_mul_eval_eq_eval {u : k} (hu : u ≠ 0) (s t : k) : tangent_minor_cross_identity (u * s) (u * t) = tangent_minor_cross_identity s t := by
  unfold tangent_minor_cross_identity
  rw [mul_div_mul_left _ _ hu]
  split_ifs <;> simp_all

theorem rational_map_scale_eq {u : k} (hu : u ≠ 0) (f g : k[X]) : rational_map_apply (C u * f) (C u * g) = rational_map_apply f g := by
  funext s
  simp only [rational_map_apply, polynomial_pair_index, natDegree_C_mul hu, coeff_C_mul, eval_mul, eval_C, coordinate_mul_eval_eq_eval hu]

theorem prime_scale_abs_sub_le (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |submodule_le_of_prime_scale a b l f g - submodule_le_of_prime_scale a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold submodule_le_of_prime_scale
  split_ifs
  · exact le_rfl
  rw [abs_le, min_def, min_def]
  rcases abs_cases ((a : ℤ) - a') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> constructor <;> omega

end Ari_102.PrimeLocalAnalysis.FilteredRationalSections
