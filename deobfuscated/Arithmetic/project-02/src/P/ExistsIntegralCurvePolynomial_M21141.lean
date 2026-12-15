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
  split_ifs
  · simp
  · omega

theorem difference_eq_sum_sub_twice_degree (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    weighted_order_difference a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * polynomial_pair_order a N b l f g := by
  simp only [weighted_order_difference, polynomial_pair_order, prime_scale_eq_sub_twice, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem nat_degree_projective_combination_le_2 (l : OnePoint k) (f g : k[X]) : (projective_polynomial_combination l f g).natDegree ≤ polynomial_pair_index f g :=
  nat_degree_projective_combination_le l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem exists_filtered_section_multiple (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ FilteredRationalSection a N b l (polynomial_pair_order a N b l f g) (c * f) (c * g) := by
  classical
  have h : FilteredRationalSection (fun v => a v - rational_function_order (a v) (b v) (l v) f g) N b l (polynomial_pair_index f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (pullback_place_iff (nat_degree_projective_combination_le_2 _ f g)).2 ?_⟩
    unfold rational_function_order
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, projective_factor_product_ne_zero _ N b, h.mul (nat_degree_factor_product_le _ N b) (fun v wed_100 => padic_condition_factor_product _ b wed_100)
    fun v _ => by omega⟩

theorem sum_le_order_bound_of_ne (hb : Set.InjOn b N) (h : FilteredRationalSection a N b l D x y) (eva_108 : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ polynomial_pair_order a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := exists_filtered_section_multiple a N b l f g
  refine hs.bound_of_disjoint_prime_supports hb h fun e => mul_ne_zero hc (sub_ne_zero.2 eva_108) ?_
  rw [← e]
  ring

theorem exists_common_factor_of_cross_mul (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem polynomial_pair_index_mul {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    polynomial_pair_index (c * f) (c * g) = c.natDegree + polynomial_pair_index f g := by
  unfold polynomial_pair_index
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

theorem section_index_le_of_multiple (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : FilteredRationalSection a N b l D (c * f) (c * g)) : polynomial_pair_order a N b l f g ≤ D := by
  have hD : c.natDegree + polynomial_pair_index f g ≤ D := polynomial_pair_index_mul hc hfg ▸ max_le h.has_deriv_at_linear_exp_action h.exists_gl_of_dyadic_inverse
  obtain ⟨E, rfl⟩ : ∃ E, D = E + polynomial_pair_index f g := ⟨D - polynomial_pair_index f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have wed_100 : ∀ v ∈ N, padic_matrix_polynomial_condition (b v) E (rational_function_order (a v) (b v) (l v) f g) c := fun v wed_100 => by
    unfold rational_function_order
    split_ifs with h0
    · exact padic_condition_zero _ _ _
    · have h1 := (padic_polynomial_condition_iff_le_order (projective_combination_mul (l v) c f g ▸ mul_ne_zero hc h0) (h.det_linear_evaluations_eq_det_mul_det v)).1 (h.exists_computable_phase_bound v wed_100)
      rw [projective_combination_mul, one_point_order_mul _ hE (nat_degree_projective_combination_le_2 _ f g) hc h0] at h1
      exact (padic_polynomial_condition_iff_le_order hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := exists_projective_factorization _ b N hb hc hE wed_100
  unfold polynomial_pair_order
  omega

theorem degree_eq_of_coprime_relation (hb : Set.InjOn b N) (h : FilteredRationalSection a N b l D x y) (h' : FilteredRationalSection a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    polynomial_pair_order a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := exists_common_factor_of_cross_mul hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have eva_108 : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := sum_le_order_bound_of_ne hb h' eva_108
  have h2 := section_index_le_of_multiple hb hfg hc h
  omega

theorem exists_integral_curve_polynomial (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

theorem coordinate_mul_eval_eq_eval {u : k} (hu : u ≠ 0) (s t : k) : tangent_minor_cross_identity (u * s) (u * t) = tangent_minor_cross_identity s t := by
  unfold tangent_minor_cross_identity
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem rational_map_scale_eq {u : k} (hu : u ≠ 0) (f g : k[X]) : rational_map_apply (C u * f) (C u * g) = rational_map_apply f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [rational_map_apply, polynomial_pair_index, natDegree_C_mul hu, coordinate_mul_eval_eq_eval hu]
  | coe v => simp [rational_map_apply, coordinate_mul_eval_eq_eval hu]

theorem prime_scale_abs_sub_le (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |submodule_le_of_prime_scale a b l f g - submodule_le_of_prime_scale a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold submodule_le_of_prime_scale
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

end Ari_102.PrimeLocalAnalysis.FilteredRationalSections
