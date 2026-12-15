import P.IndexLeOfValuationDomination_M80774
import P.PolynomialDegreeConditionHolds_M40608
import P.PolynomialAndValuationBounds_M85002

section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_system_vanishing_condition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def masked_power_weight (v : RelationTerm (exponent_vector 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_coefficient_condition_of_variables (σ : ℤ) (t : Fin 3) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) (if t = 1 then 0 else σ) m
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < exponent_vector 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : RelationTerm (exponent_vector 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K t).coeff j = X w := by
    rw [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * masked_power_weight p m w := by
    by_cases ht : t = 1 <;> simp [masked_power_weight, w, ht]
  rw [hc, hw]
  exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (fun v => σ * masked_power_weight p m v) w

private theorem witt_map_constant_bound (σ : ℤ) (θ : WittVector p K) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) 0 m
        (WittVector.map (C : K →+* Pol_101 K (exponent_vector 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _

private theorem witt_lift_weight_bound (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) σ m (witt_coordinate_lift_of_vector_1 p K m θ e i) := by
  have h0 := witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) σ 0
  have h1 := witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) σ 1
  have h2 := witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((witt_map_constant_bound σ θ).mul h0).ideal_morphism_transport (zero_add σ)
  have hl := ((h1.pow e).mul h2).ideal_morphism_transport (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem relation_weight_eq_sum {θ : WittVector p K} {e : ℕ} {a : Mat_100 (exponent_vector 2 (m + 1))} {c : K}
    {b : Mat_100 (exponent_vector 3 (m + 1))} (hb : b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (monomial a c)).support) :
    Finsupp.weight (masked_power_weight p m) b = ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (masked_power_weight p m) b ≤ σ * ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ) := by
    intro σ
    have exi_115 : ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (monomial a c) ∈
        (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v).F (σ * ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ)) := by
      refine witt_eval_mem_filtration (K := K) (dep := exponent_vector 2 (m + 1)) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v)
          (MultivariatePolynomial_2.monotone_weight_filtration _)
        (fun c => ?_) (z := witt_coordinate_lift_of_vector_1 p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c
      · exact witt_lift_weight_bound σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 exi_115 b hb
    have hσ : Finsupp.weight (fun v => σ * masked_power_weight p m v) b = σ * Finsupp.weight (masked_power_weight p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem weight_eq_finsupp_weight {θ : WittVector p K} {e : ℕ} {I : Mat_100 (exponent_vector 2 (m + 1))}
    {P : Pol_101 K (exponent_vector 2 (m + 1))} {b : Mat_100 (exponent_vector 3 (m + 1))}
    (hb : b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support,
      finrank_adjoin_le_card_of_galois_labels p 1 a = (Finsupp.weight (masked_power_weight p m) b : ℤ) *
              ((p : ℝ) / (p : ℝ) ^ (m + 1)) + finrank_adjoin_le_card_of_galois_labels p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, hlo_166⟩ := exists_support_of_derivative_support ha'
  refine ⟨a, ha, ?_⟩
  rw [relation_weight_eq_sum hb']
  simp only [adjoint_weight_one_eq_sum, hlo_166, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem mem_witt_weight_of_support {θ : WittVector p K} {e : ℕ} {g γ : ℝ} {P P' : Pol_101 K (exponent_vector 2 (m + 1))}
    (h : P + P' ∈ witt_weight_submodule_1 p K m θ e g) (hP : ∀ a ∈ P.support, finrank_adjoin_le_card_of_galois_labels p 1 a = γ)
    (hP' : ∀ a ∈ P'.support, finrank_adjoin_le_card_of_galois_labels p 1 a ≠ γ) : P ∈ witt_weight_submodule_1 p K m θ e g := by
  simp only [witt_weight_submodule_1, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (b (relation_term_value m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (b (relation_term_value m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := weight_eq_finsupp_weight hb
    obtain ⟨a', ha', hd'⟩ := weight_eq_finsupp_weight hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end polynomial_system_vanishing_condition

open polynomial_system_vanishing_condition in
theorem polynomial_vanishing_condition_holds_1 : polynomial_system_vanishing_condition := by
  intro p _ K _ m q θ r l T s P h h0
  classical
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * exists_monic_division_degree_bound p v) (finrank_adjoin_le_card_of_galois_labels p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have h_mem_588 : ∀ a ∈ (P - P₁).support, finrank_adjoin_le_card_of_galois_labels p 1 a ≠ finrank_adjoin_le_card_of_galois_labels p 1 a₀ := fun a ha exists_weighted_homogeneous_monic_relation => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left exists_weighted_homogeneous_monic_relation, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, finrank_adjoin_le_card_of_galois_labels p 1 a₀, fun hz => ?_, ?_, mem_weighted_polynomial_subspace_iff.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  simp only [witt_family_submodule, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨mem_iff_support_weight_le.2 fun a ha => mem_iff_support_weight_le.1 h.1 a (hsupp a ha).2, fun v e he torsion_points_modular_matrix_property => ?_⟩
  refine mem_witt_weight_of_support (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_mem_588
  rw [add_sub_cancel]
  exact h.2 v e he torsion_points_modular_matrix_property

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

end

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

theorem explicit_polynomial_size_estimate (m N : ℕ) (hN : 2 * m + 3 ≤ N) : binary_homogeneous_threshold_witness m N ((N + 1) ^ (4 * m + 2)) := by
  have le : MultivariatePolynomialCoefficients.polynomial_rank_bound 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := MultivariatePolynomialCoefficients.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem computable_polynomial_degree_estimate (q : ℕ) : prime_sequence_growth q (polynomial_size_bound_add_three q) (pow_four_half_size_sub_one q) (polynomial_index q) :=
  degree_complexity_of_polynomial_condition (polynomial_bound_of_support (support_exponent_bound_of_lifting polynomial_lifting_1) prime_finsupp_condition)
      (generator_condition_of_univariate_reduction univariate_reduction_2 polynomial_vanishing_condition_holds_1)
    (fun q l => w_arith.E.ValuationOperatorBounds.InseparableResidueComparison.polynomial_degree_condition_holds_5 2 q _ _ l
      (w_arith.E.ValuationOperatorBounds.InseparableResidueComparison.height_bound_succ_pow_genus_succ 2 (q + 1) (add_four q) (polynomial_degree_growth_bound_1 q) (computability_condition_holds_2 q).1
          (computability_condition_holds_2 q).2 l))
    explicit_polynomial_size_estimate q

end w_arith.ridout_form_condition.ValuationOperatorBounds
