import P.ExistsChartForParameterFiber_M53904
import P.TsumProdFinEqProdTsum_M60500

open MvPolynomial

noncomputable section
namespace w_arith.witt_lift_polynomial_condition
open Ari_102.Pri_101.PolynomialElimination_2

namespace elimination_condition

variable {m : ℕ}

def exists_geometric_bound_of_generators (l : Fin 2) (j : Fin (m + 1)) : RelationTerm (exponent_vector 2 (m + 1)) := ⟨(l, j), j.2⟩

def adjoint_coordinate_exponent (b : Mat_100 (exponent_vector 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (exists_geometric_bound_of_generators l j)

def binomial_adjoint_form (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : Mat_100 (exponent_vector 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem adjoint_exponent_zero (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    adjoint_coordinate_exponent (binomial_adjoint_form c α c' α') 0 = Fin.cons c α := rfl

theorem adjoint_exponent_one (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    adjoint_coordinate_exponent (binomial_adjoint_form c α c' α') 1 = Fin.cons c' α' := rfl

theorem adjoint_exponent_origin (b : Mat_100 (exponent_vector 2 (m + 1))) :
    adjoint_coordinate_exponent b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl

theorem adjoint_exponent_ext {b b' : Mat_100 (exponent_vector 2 (m + 1))} (h : ∀ l, adjoint_coordinate_exponent b l = adjoint_coordinate_exponent b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem adjoint_exponent_decomposition (b : Mat_100 (exponent_vector 2 (m + 1))) :
    b = binomial_adjoint_form (adjoint_coordinate_exponent b 0 0) (Fin.tail (adjoint_coordinate_exponent b 0))
      (adjoint_coordinate_exponent b 1 0) (Fin.tail (adjoint_coordinate_exponent b 1)) := by
  refine adjoint_exponent_ext fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (adjoint_coordinate_exponent b 0)).symm
  · exact (Fin.cons_self_tail (adjoint_coordinate_exponent b 1)).symm

theorem pair_adjoint_exponents_eq (b : Mat_100 (exponent_vector 2 (m + 1))) {c c' : ℕ} (hc : c = adjoint_coordinate_exponent b 0 0)
    (hc' : c' = adjoint_coordinate_exponent b 1 0) :
    binomial_adjoint_form c (Fin.tail (adjoint_coordinate_exponent b 0)) c' (Fin.tail (adjoint_coordinate_exponent b 1)) = b := by
  subst hc hc'
  exact (adjoint_exponent_decomposition b).symm

theorem weight_of_column_sums {M : Type*} [AddCommMonoid M] (w : RelationTerm (exponent_vector 2 (m + 1)) → M)
    (b : Mat_100 (exponent_vector 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), adjoint_coordinate_exponent b l j • w (exists_geometric_bound_of_generators l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem valuation_approximation_eq_sum (p : ℕ) (b : Mat_100 (exponent_vector 2 (m + 1))) (l : Fin 2) :
    exists_ring_maps_with_nilpotent_images p b l = ∑ j : Fin (m + 1), adjoint_coordinate_exponent b l j * p ^ (j : ℕ) := by
  rw [exists_ring_maps_with_nilpotent_images, weight_of_column_sums]
  fin_cases l <;> simp [exists_geometric_bound_of_generators]

theorem multilinear_map_list_sum (p : ℕ) (b : Mat_100 (exponent_vector 2 (m + 1))) (l : Fin 2) :
    exists_ring_maps_with_nilpotent_images p b l = adjoint_coordinate_exponent b l 0 + compare_local_measure_profiles p (Fin.tail (adjoint_coordinate_exponent b l)) := by
  rw [valuation_approximation_eq_sum, Fin.sum_univ_succ, compare_local_measure_profiles]
  simp [Fin.tail, mul_comm]

theorem paired_exponent_first_weight (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    exists_ring_maps_with_nilpotent_images p (binomial_adjoint_form c α c' α') 0 = c + compare_local_measure_profiles p α ∧
      exists_ring_maps_with_nilpotent_images p (binomial_adjoint_form c α c' α') 1 = c' + compare_local_measure_profiles p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [multilinear_map_list_sum, adjoint_exponent_zero, adjoint_exponent_one, Fin.cons_zero,
      Fin.tail_cons]

theorem paired_weight_eq_sum_1 (p : ℕ) (b : Mat_100 (exponent_vector 2 (m + 1))) :
    exponent_weight p m b = finsum_over_fiber_eq_base_add_ite p (Fin.tail (adjoint_coordinate_exponent b 0)) + finsum_over_fiber_eq_base_add_ite p (Fin.tail (adjoint_coordinate_exponent b 1)) := by
  rw [exponent_weight, weight_of_column_sums, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [finsum_over_fiber_eq_base_add_ite, Fin.tail, exists_geometric_bound_of_generators, mul_comm]

theorem fiber_sum_paired_exponents (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    exponent_weight p m (binomial_adjoint_form c α c' α') = finsum_over_fiber_eq_base_add_ite p α + finsum_over_fiber_eq_base_add_ite p α' := by
  rw [paired_weight_eq_sum_1, adjoint_exponent_zero, adjoint_exponent_one, Fin.tail_cons,
    Fin.tail_cons]

theorem map_ne_zero_and_degree_eq (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : Mat_100 (exponent_vector 2 (m + 1))) :
    finrank_adjoin_le_card_of_galois_labels p ω b = (ω 0 * exists_ring_maps_with_nilpotent_images p b 0 + ω 1 * exists_ring_maps_with_nilpotent_images p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [finrank_adjoin_le_card_of_galois_labels, weight_of_column_sums, valuation_approximation_eq_sum, valuation_approximation_eq_sum, Fin.sum_univ_two]
  simp only [exists_monic_division_degree_bound, exponent_vector, exists_geometric_bound_of_generators, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring

theorem degree_gap_inequality {Gen_100 matrix_family_bilinear_form c s u e0 : ℕ} (hcs : c = Gen_100 + matrix_family_bilinear_form + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * Gen_100 + (c + u)) : Gen_100 + (e0 + 2) * (matrix_family_bilinear_form + s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem monomial_eq_smul_one (a : Mat_100 dep) (t : K) : monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem coeff_linear_map_sum_monomial {A : Type*} (f : Pol_101 K dep →ₗ[K] Pol_101 K dep) (u : A →₀ K) (g : A → Mat_100 dep)
    (b : Mat_100 dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq_smul_one, map_smul, coeff_smul, smul_eq_mul]

theorem exists_support_preimage_of_power_substitution (f : Pol_101 K dep →ₗ[K] Pol_101 K dep) (Q : Pol_101 K dep) {b : Mat_100 dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [monomial_eq_smul_one, map_smul, coeff_smul, smul_eq_mul] at eva_108
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul eva_108)⟩

end Linear

private def exponent_span_element (p N : ℕ) (x : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) : Mat_100 (exponent_vector 2 (m + 1)) :=
  binomial_adjoint_form x.1 x.2.1 (N * p ^ m - x.1 - compare_local_measure_profiles p x.2.1 - compare_local_measure_profiles p x.2.2) x.2.2

private def adjoint_exponent_term (p D i N : ℕ) (x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    Mat_100 (exponent_vector 2 (m + 1)) :=
  binomial_adjoint_form (D * p ^ m + i * p ^ m + x.1.2) x.2.1
    (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.2) - compare_local_measure_profiles p x.2.2) x.2.2

private def hom_congruence_of_trace_nondegenerate (p m D i : ℕ) {q : ℕ} (c : Fin q × (wit_100 p m D i ⊕ idempotent_transform_condition p m D i)) : ℕ :=
  Sum.elim (fun x => finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) (fun x => finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2)
    c.2

private def interpolation_matrix_entry (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m D i N : ℕ) {q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (wit_100 p m D i ⊕ idempotent_transform_condition p m D i)) (a : bid_100 p m N) : K :=
  Sum.elim
    (fun x => (configuration_matrix_condition p K m (B' c.1) (monomial (exponent_span_element p N a.1) 1)).coeff (exponent_span_element p N x.1))
    (fun x => (exists_chart_for_parameter_fiber p K m (x.1.1.1 + 2) (configuration_matrix_condition p K m (B' c.1)
      (monomial (exponent_span_element p N a.1) 1))).coeff (adjoint_exponent_term p D i N x.1)) c.2

private theorem interpolation_dimension_estimate (h_loc_18314 : extended_nonnegative_bound) {p m q D i N : ℕ} {T : ℝ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hT : 0 < T) (hm : 1 ≤ m) (hi : 1 ≤ i) (h_loc_2028 : FiniteMeasureScaleBounds q m D i N T) :
    ∑' c : Fin q × (wit_100 p m D i ⊕ idempotent_transform_condition p m D i), tangent_minor_cross_identity p m T ^ hom_congruence_of_trace_nondegenerate p m D i c <
      ∑' a : bid_100 p m N, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p a.1.2.1 + finsum_over_fiber_eq_base_add_ite p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (h_loc_18314 q p m D i N T hq hp hT hm hi h_loc_2028)
  rw [ENNReal.tsum_prod', tsum_congr fun _ => Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [hom_congruence_of_trace_nondegenerate, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem exists_interpolation_frame (hframe : matrix_transform_support_weight_bound) (h_loc_84 : weighted_degree_condition_1) {p : ℕ}
    [Fact p.Prime] {K : Type} [Field K] [CharP K p] {D i N q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (wit_100 p m D i ⊕ idempotent_transform_condition p m D i)) (a : bid_100 p m N)
    (h : interpolation_matrix_entry p K m D i N B' c a ≠ 0) :
    hom_congruence_of_trace_nondegenerate p m D i c ≤ finsum_over_fiber_eq_base_add_ite p a.1.2.1 + finsum_over_fiber_eq_base_add_ite p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [hom_congruence_of_trace_nondegenerate, Sum.elim_inl, exponent_span_element, fiber_sum_paired_exponents] using hx
  · obtain ⟨b, hb, hx⟩ :=
      exists_support_preimage_of_power_substitution (exists_chart_for_parameter_fiber p K m (x.1.1.1 + 2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((h_loc_84 p K m (x.1.1.1 + 2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [hom_congruence_of_trace_nondegenerate, Sum.elim_inr, exponent_span_element, adjoint_exponent_term, fiber_sum_paired_exponents] using hx'

section Poly
variable {K : Type} [Field K] {p N : ℕ}

private def polynomial_of_finsupp (p N : ℕ) (u : bid_100 p m N →₀ K) : Pol_101 K (exponent_vector 2 (m + 1)) :=
  u.sum fun a t => monomial (exponent_span_element p N a.1) t

private theorem interpolation_exponent_injective :
    Function.Injective fun a : bid_100 p m N => exponent_span_element p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => adjoint_coordinate_exponent b 0) h
  have h1 := congrArg (fun b => adjoint_coordinate_exponent b 1) h
  simp only [exponent_span_element, adjoint_exponent_zero, adjoint_exponent_one, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))

private theorem coeff_polynomial_of_finsupp (u : bid_100 p m N →₀ K) (a : bid_100 p m N) :
    (polynomial_of_finsupp p N u).coeff (exponent_span_element p N a.1) = u a := by
  rw [polynomial_of_finsupp, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ eva_108 => by simp [coeff_monomial, interpolation_exponent_injective.ne eva_108]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem polynomial_of_finsupp_ne_zero {u : bid_100 p m N →₀ K} (hu : u ≠ 0) : polynomial_of_finsupp p N u ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (coeff_polynomial_of_finsupp u a).symm)

private theorem sum_bidegrees_eq_scaled_degree {u : bid_100 p m N →₀ K} {b : Mat_100 (exponent_vector 2 (m + 1))}
    (hb : b ∈ (polynomial_of_finsupp p N u).support) : exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = N * p ^ m := by
  rw [mem_support_iff, polynomial_of_finsupp, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl : exponent_span_element p N a.1 = b := by
    by_contra eva_108
    exact ha (by simp [coeff_monomial, eva_108])
  obtain ⟨h0, h1⟩ := paired_exponent_first_weight p a.1.1 a.1.2.1
    (N * p ^ m - a.1.1 - compare_local_measure_profiles p a.1.2.1 - compare_local_measure_profiles p a.1.2.2) a.1.2.2
  rw [exponent_span_element, h0, h1]
  have := a.2
  omega

end Poly

section Bounds
variable {K : Type} [Field K] {p D i N : ℕ} {Q : Pol_101 K (exponent_vector 2 (m + 1))}

private theorem mem_weighted_subspace_of_valuation [Fact p.Prime]
    (hiso : ∀ b ∈ Q.support, exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = N * p ^ m) : Q ∈ weighted_polynomial_subspace p _ K 1 N := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine mem_weighted_polynomial_subspace_iff.2 fun b hb => ?_
  have h : (exists_ring_maps_with_nilpotent_images p b 0 : ℝ) + exists_ring_maps_with_nilpotent_images p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b hb
  have hp' : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [map_ne_zero_and_degree_eq p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']

private theorem support_valuation_lower_bound (hiso : ∀ b ∈ Q.support, exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = N * p ^ m)
    (hei_109 : ∀ x : wit_100 p m D i, Q.coeff (exponent_span_element p N x.1) = 0) :
    ∀ b ∈ Q.support, (D + i) * p ^ m ≤ exists_ring_maps_with_nilpotent_images p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [multilinear_map_list_sum] at hlt
  have h0 := hei_109 ⟨(adjoint_coordinate_exponent b 0 0, Fin.tail (adjoint_coordinate_exponent b 0), Fin.tail (adjoint_coordinate_exponent b 1)), hlt⟩
  have hc' : N * p ^ m - adjoint_coordinate_exponent b 0 0 - compare_local_measure_profiles p (Fin.tail (adjoint_coordinate_exponent b 0)) -
      compare_local_measure_profiles p (Fin.tail (adjoint_coordinate_exponent b 1)) = adjoint_coordinate_exponent b 1 0 := by
    rw [multilinear_map_list_sum, multilinear_map_list_sum] at hbt
    omega
  rw [exponent_span_element, pair_adjoint_exponents_eq b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0

private theorem mem_valuation_polynomial_submodule [Fact p.Prime]
    (hei_109 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ exists_ring_maps_with_nilpotent_images p b 0) : Q ∈ weighted_polynomial_submodule_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) (D + i) := by
  have hp : p.Prime := Fact.out
  refine mem_filtration_iff_support.2 fun b hb => ?_
  rw [map_ne_zero_and_degree_eq p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    add_zero]
  exact_mod_cast hei_109 b hb

private theorem idempotent_chart_condition (h_loc_84 : weighted_degree_condition_1) [Fact p.Prime] [CharP K p]
    (hiso : ∀ b ∈ Q.support, exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = N * p ^ m)
    (hei_109 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ exists_ring_maps_with_nilpotent_images p b 0)
    (h_loc_23654 : ∀ x : idempotent_transform_condition p m D i, (exists_chart_for_parameter_fiber p K m (x.1.1.1 + 2) Q).coeff (adjoint_exponent_term p D i N x.1) = 0)
    {e : ℕ} (he : 1 ≤ e) : polynomial_atlas_bound p K m e ((e - 1) * (D * p ^ m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := exists_support_preimage_of_power_substitution (exists_chart_for_parameter_fiber p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (h_loc_84 p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with intertwine_transformed_operator | intertwine_transformed_operator
  · obtain rfl : e = 1 := by omega
    simpa using (h_loc_84 p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
    have hlo : D * p ^ m + i * p ^ m ≤ exists_ring_maps_with_nilpotent_images p a 0 := by
      rw [← add_mul]
      exact hei_109 a ha
    have hia := hiso a ha
    rw [← adjoint_exponent_origin] at hc ⊢
    obtain ⟨s, hs⟩ : ∃ s, adjoint_coordinate_exponent b 0 0 = D * p ^ m + i * p ^ m + s :=
      ⟨exists_ring_maps_with_nilpotent_images p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [multilinear_map_list_sum p b 0] at hlt
    have h0 := h_loc_23654 ⟨((e0, s), Fin.tail (adjoint_coordinate_exponent b 0), Fin.tail (adjoint_coordinate_exponent b 1)), degree_gap_inequality hs hlt⟩
    have hb1 := multilinear_map_list_sum p b 1
    have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - compare_local_measure_profiles p (Fin.tail (adjoint_coordinate_exponent b 1)) =
        adjoint_coordinate_exponent b 1 0 := by
      omega
    rw [adjoint_exponent_term, pair_adjoint_exponents_eq b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0

end Bounds

end elimination_condition

open elimination_condition

theorem multivariate_polynomial_condition_holds : elimination_of_system_and_weighted_degree := by
  intro h_loc_18314 hframe h_loc_84 p _ K _ _ m q D i N T B' hq hT hm hi h_loc_2028
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu0, hu⟩ := MultivariatePolynomial_2.exists_nonzero_relation_of_card_lt (k := K)
    (fun a : bid_100 p m N => finsum_over_fiber_eq_base_add_ite p a.1.2.1 + finsum_over_fiber_eq_base_add_ite p a.1.2.2) (hom_congruence_of_trace_nondegenerate p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (tangent_minor_ratio_lt_one hp.two_le hT)
    (interpolation_dimension_estimate h_loc_18314 hp.two_le hq hT hm hi h_loc_2028) (interpolation_matrix_entry p K m D i N B')
    (exists_interpolation_frame hframe h_loc_84 B')
  have hiso : ∀ v, ∀ b ∈ (configuration_matrix_condition p K m (B' v) (polynomial_of_finsupp p N u)).support,
      exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := exists_support_preimage_of_power_substitution (configuration_matrix_condition p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact sum_bidegrees_eq_scaled_degree ha
  have hei_109 v := support_valuation_lower_bound (hiso v) fun x =>
    (coeff_linear_map_sum_monomial (configuration_matrix_condition p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨polynomial_of_finsupp p N u, polynomial_of_finsupp_ne_zero hu0,
    mem_weighted_subspace_of_valuation fun b => sum_bidegrees_eq_scaled_degree,
    fun v => ⟨mem_valuation_polynomial_submodule (hei_109 v), fun e he => ?_⟩⟩
  refine idempotent_chart_condition h_loc_84 (hiso v) (hei_109 v) (fun x => ?_) he
  exact (coeff_linear_map_sum_monomial ((exists_chart_for_parameter_fiber p K m (x.1.1.1 + 2)).comp (configuration_matrix_condition p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))

end w_arith.witt_lift_polynomial_condition
