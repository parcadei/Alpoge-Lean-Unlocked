import P.ExistsChartForParameterFiber_M53904

open MvPolynomial
open scoped ENNReal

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

theorem adjoint_exponent_ext {b b' : Mat_100 (exponent_vector 2 (m + 1))} (h : ∀ l, adjoint_coordinate_exponent b l = adjoint_coordinate_exponent b' l) : b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem adjoint_exponent_decomposition (b : Mat_100 (exponent_vector 2 (m + 1))) :
    b = binomial_adjoint_form (adjoint_coordinate_exponent b 0 0) (Fin.tail (adjoint_coordinate_exponent b 0)) (adjoint_coordinate_exponent b 1 0) (Fin.tail (adjoint_coordinate_exponent b 1)) := by
  refine adjoint_exponent_ext fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (adjoint_coordinate_exponent b 0)).symm
  · exact (Fin.cons_self_tail (adjoint_coordinate_exponent b 1)).symm

theorem weight_of_column_sums {M : Type*} [AddCommMonoid M] (w : RelationTerm (exponent_vector 2 (m + 1)) → M) (b : Mat_100 (exponent_vector 2 (m + 1))) :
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
    exists_ring_maps_with_nilpotent_images p (binomial_adjoint_form c α c' α') 0 = c + compare_local_measure_profiles p α ∧ exists_ring_maps_with_nilpotent_images p (binomial_adjoint_form c α c' α') 1 = c' + compare_local_measure_profiles p α' := by
  refine ⟨?_, ?_⟩ <;> simp only [multilinear_map_list_sum, adjoint_exponent_zero, adjoint_exponent_one, Fin.cons_zero, Fin.tail_cons]

theorem paired_weight_eq_sum_1 (p : ℕ) (b : Mat_100 (exponent_vector 2 (m + 1))) :
    exponent_weight p m b = finsum_over_fiber_eq_base_add_ite p (Fin.tail (adjoint_coordinate_exponent b 0)) + finsum_over_fiber_eq_base_add_ite p (Fin.tail (adjoint_coordinate_exponent b 1)) := by
  rw [exponent_weight, weight_of_column_sums, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [finsum_over_fiber_eq_base_add_ite, Fin.tail, exists_geometric_bound_of_generators, mul_comm]

theorem fiber_sum_paired_exponents (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    exponent_weight p m (binomial_adjoint_form c α c' α') = finsum_over_fiber_eq_base_add_ite p α + finsum_over_fiber_eq_base_add_ite p α' := by
  rw [paired_weight_eq_sum_1, adjoint_exponent_zero, adjoint_exponent_one, Fin.tail_cons, Fin.tail_cons]

theorem map_ne_zero_and_degree_eq (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : Mat_100 (exponent_vector 2 (m + 1))) :
    finrank_adjoin_le_card_of_galois_labels p ω b = (ω 0 * exists_ring_maps_with_nilpotent_images p b 0 + ω 1 * exists_ring_maps_with_nilpotent_images p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [finrank_adjoin_le_card_of_galois_labels, weight_of_column_sums, valuation_approximation_eq_sum, valuation_approximation_eq_sum, Fin.sum_univ_two]
  simp only [exists_monic_division_degree_bound, exponent_vector, exists_geometric_bound_of_generators, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring


theorem adjoint_exponent_origin (b : Mat_100 (exponent_vector 2 (m + 1))) : adjoint_coordinate_exponent b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := by
  simp [adjoint_coordinate_exponent, exists_geometric_bound_of_generators]

theorem pair_adjoint_exponents_eq (b : Mat_100 (exponent_vector 2 (m + 1))) {c c' : ℕ} (hc : c = adjoint_coordinate_exponent b 0 0) (hc' : c' = adjoint_coordinate_exponent b 1 0) :
    binomial_adjoint_form c (Fin.tail (adjoint_coordinate_exponent b 0)) c' (Fin.tail (adjoint_coordinate_exponent b 1)) = b := by
  subst hc hc'
  exact (adjoint_exponent_decomposition b).symm

theorem degree_gap_inequality {Gen_100 matrix_family_bilinear_form c s u e0 : ℕ} (hcs : c = Gen_100 + matrix_family_bilinear_form + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * Gen_100 + (c + u)) : Gen_100 + (e0 + 2) * (matrix_family_bilinear_form + s) < u := by
  subst hcs
  have he : e0 + 2 - 1 = e0 + 1 := rfl
  rw [he] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem coeff_linear_map_sum_monomial {A : Type*} (f : Pol_101 K dep →ₗ[K] Pol_101 K dep) (u : A →₀ K) (g : A → Mat_100 dep) (b : Mat_100 dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b = u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (g a) (u a) = u a • monomial (g a) (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

theorem exists_support_preimage_of_power_substitution (f : Pol_101 K dep →ₗ[K] Pol_101 K dep) (Q : Pol_101 K dep) {b : Mat_100 dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  have hQ : f Q = ∑ a ∈ Q.support, Q.coeff a • f (monomial a 1) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [mem_support_iff, hQ, coeff_sum] at hb
  obtain ⟨a, ha, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [coeff_smul, smul_eq_mul] at eva_108
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul eva_108)⟩

end Linear

end elimination_condition

open elimination_condition

theorem multivariate_polynomial_condition_holds : elimination_of_system_and_weighted_degree := by
  intro count frame natural_prime_condition_1 p _ K _ _ m q D i N T B' hq hT hm hi log_terms_le_fractional_powers
  classical
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hy0 : 0 < tangent_minor_cross_identity p m T := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hy1 : tangent_minor_cross_identity p m T < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hT (pow_pos (Nat.cast_pos.2 hp.pos) m))
  let h_loc_21432 : bid_100 p m N → Mat_100 (exponent_vector 2 (m + 1)) := fun a =>
    binomial_adjoint_form a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - compare_local_measure_profiles p a.1.2.1 - compare_local_measure_profiles p a.1.2.2) a.1.2.2
  let M : Fin q × (wit_100 p m D i ⊕ idempotent_transform_condition p m D i) → bid_100 p m N → K := fun c a =>
    Sum.elim
      (fun x => (configuration_matrix_condition p K m (B' c.1) (monomial (h_loc_21432 a) 1)).coeff
        (binomial_adjoint_form x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - compare_local_measure_profiles p x.1.2.1 - compare_local_measure_profiles p x.1.2.2) x.1.2.2))
      (fun x => (exists_chart_for_parameter_fiber p K m (x.1.1.1 + 2) (configuration_matrix_condition p K m (B' c.1) (monomial (h_loc_21432 a) 1))).coeff
        (binomial_adjoint_form (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - compare_local_measure_profiles p x.1.2.2) x.1.2.2)) c.2
  let level : Fin q × (wit_100 p m D i ⊕ idempotent_transform_condition p m D i) → ℕ := fun c =>
    Sum.elim (fun x => finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) (fun x => finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) c.2
  have h_loc_18314 : ∑' c, tangent_minor_cross_identity p m T ^ level c <
      ∑' a : bid_100 p m N, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p a.1.2.1 + finsum_over_fiber_eq_base_add_ite p a.1.2.2) := by
    refine lt_of_eq_of_lt ?_ (count q p m D i N T hq hp.two_le hT hm hi log_terms_le_fractional_powers)
    have hs : ∀ v : Fin q, ∑' s : wit_100 p m D i ⊕ idempotent_transform_condition p m D i, tangent_minor_cross_identity p m T ^ level (v, s) =
        ∑' x : wit_100 p m D i, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) +
          ∑' x : idempotent_transform_condition p m D i, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) := fun _ =>
      Summable.tsum_sum ENNReal.summable ENNReal.summable
    rw [ENNReal.tsum_prod', tsum_congr hs, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hM : ∀ c a, M c a ≠ 0 → level c ≤ finsum_over_fiber_eq_base_add_ite p a.1.2.1 + finsum_over_fiber_eq_base_add_ite p a.1.2.2 := by
    rintro ⟨v, x | x⟩ a h
    · have hb := mem_support_iff.2 h
      have := (frame p K m (B' v) (h_loc_21432 a) _ hb).2
      show finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2 ≤ _
      simpa only [h_loc_21432, fiber_sum_paired_exponents] using this
    · have hb := mem_support_iff.2 h
      obtain ⟨b', hb', hb⟩ := exists_support_preimage_of_power_substitution (exists_chart_for_parameter_fiber p K m (x.1.1.1 + 2)).toLinearMap _ hb
      have h1 := ((natural_prime_condition_1 p K m (x.1.1.1 + 2) b').1 _ hb).2.2
      have h2 := (frame p K m (B' v) (h_loc_21432 a) b' hb').2
      show finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2 ≤ _
      simpa only [h_loc_21432, fiber_sum_paired_exponents] using h1.trans h2
  obtain ⟨u, hu0, hu⟩ := MultivariatePolynomial_2.exists_nonzero_relation_of_card_lt (k := K) (fun a : bid_100 p m N => finsum_over_fiber_eq_base_add_ite p a.1.2.1 + finsum_over_fiber_eq_base_add_ite p a.1.2.2)
    level hy0 hy1 h_loc_18314 M hM
  set P : Pol_101 K (exponent_vector 2 (m + 1)) := u.sum fun a t => monomial (h_loc_21432 a) t with hP
  have hcoeff : ∀ (f : Pol_101 K (exponent_vector 2 (m + 1)) →ₗ[K] Pol_101 K (exponent_vector 2 (m + 1))) b,
      (f P).coeff b = u.sum fun a t => t * (f (monomial (h_loc_21432 a) 1)).coeff b :=
    fun f b => coeff_linear_map_sum_monomial f u h_loc_21432 b
  have hei_109 : ∀ v (x : wit_100 p m D i),
      (configuration_matrix_condition p K m (B' v) P).coeff
        (binomial_adjoint_form x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - compare_local_measure_profiles p x.1.2.1 - compare_local_measure_profiles p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff (configuration_matrix_condition p K m (B' v)).toLinearMap _).trans (hu (v, .inl x))
  have h_loc_23654 : ∀ v (x : idempotent_transform_condition p m D i),
      (exists_chart_for_parameter_fiber p K m (x.1.1.1 + 2) (configuration_matrix_condition p K m (B' v) P)).coeff
        (binomial_adjoint_form (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - compare_local_measure_profiles p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff ((exists_chart_for_parameter_fiber p K m (x.1.1.1 + 2)).comp (configuration_matrix_condition p K m (B' v))).toLinearMap _).trans (hu (v, .inr x))
  have h_inj_37 : Function.Injective h_loc_21432 := by
    intro a a' h
    have h0 := congrArg (fun b => adjoint_coordinate_exponent b 0) h
    have h1 := congrArg (fun b => adjoint_coordinate_exponent b 1) h
    simp only [h_loc_21432, adjoint_exponent_zero, adjoint_exponent_one, Fin.cons_inj] at h0 h1
    exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))
  have h_exists_44 : ∀ b ∈ P.support, ∃ a, b = h_loc_21432 a := by
    intro b hb
    rw [mem_support_iff, show P.coeff b = _ from hcoeff LinearMap.id b, Finsupp.sum] at hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    refine ⟨a, ?_⟩
    by_contra eva_108
    simp [coeff_monomial, Ne.symm eva_108] at ha
  have hP0 : P ≠ 0 := by
    obtain ⟨a0, ha0⟩ : ∃ a, u a ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (Finsupp.ext h)
    intro h
    have := hcoeff LinearMap.id (h_loc_21432 a0)
    rw [LinearMap.id_apply, h, Finsupp.sum, Finset.sum_eq_single a0] at this
    · simp at this
      exact ha0 this.symm
    · intro a _ eva_108
      simp [coeff_monomial, h_inj_37.ne eva_108]
    · intro h'
      simp [Finsupp.notMem_support_iff.1 h']
  have hiso : ∀ b ∈ P.support, exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = N * p ^ m := by
    intro b hb
    obtain ⟨a, rfl⟩ := h_exists_44 b hb
    obtain ⟨h0, h1⟩ := paired_exponent_first_weight p a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - compare_local_measure_profiles p a.1.2.1 - compare_local_measure_profiles p a.1.2.2) a.1.2.2
    simp only [h_loc_21432]
    rw [h0, h1]
    have := a.2
    omega
  have h_mem_1578 : ∀ v, ∀ b ∈ (configuration_matrix_condition p K m (B' v) P).support, exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := exists_support_preimage_of_power_substitution (configuration_matrix_condition p K m (B' v)).toLinearMap P hb
    rw [(frame p K m (B' v) a b hb).1]
    exact hiso a ha
  have h_le_3376 : ∀ v, ∀ b ∈ (configuration_matrix_condition p K m (B' v) P).support, (D + i) * p ^ m ≤ exists_ring_maps_with_nilpotent_images p b 0 := by
    intro v b hb
    by_contra hlt
    push Not at hlt
    have hbt := h_mem_1578 v b hb
    rw [multilinear_map_list_sum] at hlt
    have h0 := hei_109 v ⟨(adjoint_coordinate_exponent b 0 0, Fin.tail (adjoint_coordinate_exponent b 0), Fin.tail (adjoint_coordinate_exponent b 1)), hlt⟩
    have hc' : N * p ^ m - adjoint_coordinate_exponent b 0 0 - compare_local_measure_profiles p (Fin.tail (adjoint_coordinate_exponent b 0)) - compare_local_measure_profiles p (Fin.tail (adjoint_coordinate_exponent b 1)) = adjoint_coordinate_exponent b 1 0 := by
      rw [multilinear_map_list_sum, multilinear_map_list_sum] at hbt
      omega
    rw [pair_adjoint_exponents_eq b rfl hc'] at h0
    exact (mem_support_iff.1 hb) h0
  refine ⟨P, hP0, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [weighted_polynomial_subspace, mem_restrictSupport_iff]
    intro b hb
    have h' : (exists_ring_maps_with_nilpotent_images p b 0 : ℝ) + exists_ring_maps_with_nilpotent_images p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b (Finset.mem_coe.1 hb)
    show finrank_adjoin_le_card_of_galois_labels p 1 b = N
    rw [map_ne_zero_and_degree_eq p hp0]
    simp only [Pi.one_apply, one_mul]
    rw [h']
    field_simp
  · rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff]
    intro b hb
    have h := h_le_3376 v b (Finset.mem_coe.1 hb)
    show _ ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) b
    rw [map_ne_zero_and_degree_eq p hp0, le_div_iff₀ (by positivity)]
    simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    exact_mod_cast h
  · intro e he b hb
    obtain ⟨a, ha, hb'⟩ := exists_support_preimage_of_power_substitution (exists_chart_for_parameter_fiber p K m e).toLinearMap _ hb
    obtain ⟨hc, h1, -⟩ := (natural_prime_condition_1 p K m e a).1 b hb'
    rcases Nat.lt_or_ge e 2 with intertwine_transformed_operator | intertwine_transformed_operator
    · obtain rfl : e = 1 := by omega
      simpa using (natural_prime_condition_1 p K  m 1 a).2 b hb'
    · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
      have hlo : D * p ^ m + i * p ^ m ≤ exists_ring_maps_with_nilpotent_images p a 0 := by
        rw [← add_mul]
        exact h_le_3376 v a ha
      have hia := h_mem_1578 v a ha
      rw [← adjoint_exponent_origin] at hc ⊢
      obtain ⟨s, hs⟩ : ∃ s, adjoint_coordinate_exponent b 0 0 = D * p ^ m + i * p ^ m + s :=
        ⟨exists_ring_maps_with_nilpotent_images p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
      by_contra hlt
      push Not at hlt
      rw [multilinear_map_list_sum p b 0] at hlt
      have mat_106 := degree_gap_inequality hs hlt
      have h0 := h_loc_23654 v ⟨((e0, s), Fin.tail (adjoint_coordinate_exponent b 0), Fin.tail (adjoint_coordinate_exponent b 1)), mat_106⟩
      dsimp only at h0
      have hb1 := multilinear_map_list_sum p b 1
      have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - compare_local_measure_profiles p (Fin.tail (adjoint_coordinate_exponent b 1)) = adjoint_coordinate_exponent b 1 0 := by
        omega
      rw [pair_adjoint_exponents_eq b hs.symm hc'] at h0
      exact (mem_support_iff.1 hb) h0

end w_arith.witt_lift_polynomial_condition
