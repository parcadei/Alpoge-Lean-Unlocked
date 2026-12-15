import P.AffineRelationSystem_M56484
import P.MemIffSupportWeightLe_M28137

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section degrees
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
private theorem weight_eq_sum_support (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = ∑ v ∈ a.support, (a v : ℝ) * exists_monic_division_degree_bound p v := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem one_mem_weight_filtration : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K 1 0)) 0

private theorem one_mem_weighted_polynomial_subspace_1 : (1 : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K 1 0 := by
  simpa using pow_mem_weighted_polynomial_subspace (Submodule.zero_mem (weighted_polynomial_subspace p dep K 1 0)) 0

private theorem prod_pow_mem_weight_filtration_1 {σ : Type} (s : Finset σ) (f : σ → Pol_101 K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ weight_filtration_1 p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ weight_filtration_1 p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem prod_pow_mem_weighted_subspace {σ : Type} (s : Finset σ) (f : σ → Pol_101 K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ weighted_polynomial_subspace p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ weighted_polynomial_subspace p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weighted_polynomial_subspace_1
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact mul_mem_filtration_add (pow_mem_weighted_polynomial_subspace (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem mem_weight_filtration_mono_2 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K 1 γ) :
    Q ∈ weight_filtration_1 p dep K 1 γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans hγ

private theorem mem_weight_filtration_of_mem_unit_submodule {γ : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) :
    Q ∈ weight_filtration_1 p dep K 1 γ :=
  mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).le

private theorem monomial_mem_weighted_subspace (I : Mat_100 dep) :
    (monomial I 1 : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K 1 (finrank_adjoin_le_card_of_galois_labels p 1 I) :=
  mem_weighted_polynomial_subspace_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem eq_zero_of_negative_weight {γ : ℝ} (hγ : γ < 0) {Q : Pol_101 K dep}
    (hQ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := degree_nonneg_of_effective (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [mem_weighted_polynomial_subspace_iff.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)
end degrees

section values
variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (h_loc_2562 : ι' → ℕ)

theorem witt_substitution_weight_bound (z : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ weight_filtration_1 p h_loc_2562 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ∈ weight_filtration_1 p dep K 1 γ) : ev K dep z Q ∈ weight_filtration_1 p h_loc_2562 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_filtration_mono_2 ?_ (prod_pow_mem_weight_filtration_1 a.support _ a (fun v => c * exists_monic_division_degree_bound p v)
    fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * exists_monic_division_degree_bound p v) = c * finrank_adjoin_le_card_of_galois_labels p 1 a := by
        rw [weight_eq_sum_support, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hQ a ha) hc

theorem weighted_subspace_eval (z : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ weighted_polynomial_subspace p h_loc_2562 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) : ev K dep z Q ∈ weighted_polynomial_subspace p h_loc_2562 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := prod_pow_mem_weighted_subspace a.support _ a (fun v => c * exists_monic_division_degree_bound p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * exists_monic_division_degree_bound p v) = c * γ := by
    rw [← mem_weighted_polynomial_subspace_iff.1 hQ a ha, weight_eq_sum_support, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h
end values

section taylor
variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}

theorem witt_coordinate_lift_evaluation (Q : Pol_101 K fun _ : Fin N => n) {γ c : ℝ} (hQ : Q ∈ weighted_polynomial_subspace p _ K 1 γ)
    (hγ : γ ≤ k) (hc : 0 ≤ c) (first_variable_not_mem_ideal ε : WittCoordinateLift p (Fin N) (Pol_101 K fun _ : ι => n))
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (E : WittCoordinateLift p (Fin N) (Pol_101 K fun _ : κ => n))
    (h_loc_24386 : ∀ j, ∀ l < n, (first_variable_not_mem_ideal j).coeff l ∈ weight_filtration_1 p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ weighted_polynomial_subspace p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j,
      WittVector.truncate n (ε j) = WittVector.truncate n (WittCoordinateLift.map (ev K _ r).toRingHom E j)) :
    ev K _ (first_variable_not_mem_ideal + ε) Q - ∑ I ∈ (eventually_distance_bound_of_rationality p _ K Q).support with finrank_adjoin_le_card_of_galois_labels p 1 I < 1,
        ev K _ first_variable_not_mem_ideal (D p K I Q) * ev K _ ε (monomial I 1) ∈
      associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 (c * γ) := by
  classical
  rw [Ari_102.Pri_101.PolynomialElimination_2.exists_eval_sub_eq_sum first_variable_not_mem_ideal ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := derivative_mem_weighted_subspace I hQ
  by_cases h_integrable_45 : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ γ
  · have exi_115 : ev K _ ε (monomial I 1) = ev K _ r (ev K _ E (monomial I 1)) := by
      rw [Ari_102.Pri_101.PolynomialElimination_2.ev_eq_of_truncate_eq (K := K) (dep := fun _ : Fin N => n) hε,
        AlgHom.toRingHom_eq_coe, map_coordinate_eval]
    have h_loc_16511 : ev K _ E (monomial I 1) ∈ weighted_polynomial_subspace p (fun _ : κ => n) K 1 (finrank_adjoin_le_card_of_galois_labels p 1 I) := by
      have h := weighted_subspace_eval (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (monomial_mem_weighted_subspace I)
      rwa [one_mul] at h
    rw [mul_comm (ev K (fun _ : Fin N => n) first_variable_not_mem_ideal (D p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [exi_115]
      refine Submodule.mem_map_of_mem (f := (ev K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact mem_filtration_iff_support.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h_loc_16511 a ha).symm ▸ hI.2
      · exact mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h_loc_16511 a ha).trans_le (h_integrable_45.trans hγ)
    · refine mem_weight_filtration_mono_2 ?_ (witt_substitution_weight_bound (fun _ : Fin N => n) (fun _ : ι => n) first_variable_not_mem_ideal hc h_loc_24386
        (mem_weight_filtration_of_mem_unit_submodule hD))
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (degree_nonneg_of_effective (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [eq_zero_of_negative_weight (sub_neg.2 (not_le.1 h_integrable_45)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _
end taylor

end ExplicitBounds_1.EffectiveSubspace_1

end
