module
public import P.RelationTermWeight_M43982

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace polynomial_system_vanishing_condition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def masked_power_weight (v : RelationTerm (exponent_vector 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_coefficient_condition_of_variables (σ : ℤ) (t : Fin 3) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) (if t = 1 then 0 else σ) m (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K t) := by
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
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) 0 m (WittVector.map (C : K →+* Pol_101 K (exponent_vector 3 (m + 1))) θ) := by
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
      refine witt_eval_mem_filtration (K := K) (dep := exponent_vector 2 (m + 1)) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) (MultivariatePolynomial_2.monotone_weight_filtration _)
        (fun c => ?_) (z := witt_coordinate_lift_of_vector_1 p K m θ e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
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

omit [Fact p.Prime] in
private theorem multi_index_weight_eq_sum (a : Mat_100 (exponent_vector 2 (m + 1))) :
    Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a = ∑ i, exists_ring_maps_with_nilpotent_images p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [exists_ring_maps_with_nilpotent_images]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [exists_ring_maps_with_nilpotent_images]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [exists_ring_maps_with_nilpotent_images, relation_term_weight_2, Finsupp.weight_single]
    · intro i _ hi
      simp [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem exists_support_of_evaluated_derivative {θ : WittVector p K} {e : ℕ} {I : Mat_100 (exponent_vector 2 (m + 1))}
    {P : Pol_101 K (exponent_vector 2 (m + 1))} {b : Mat_100 (exponent_vector 3 (m + 1))}
    (hb : b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a : ℤ) =
      Finsupp.weight (masked_power_weight p m) b + Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, hlo_166⟩ := exists_support_of_derivative_support ha'
  refine ⟨a, ha, ?_⟩
  rw [relation_weight_eq_sum hb', multi_index_weight_eq_sum, multi_index_weight_eq_sum, hlo_166]
  simp [Finset.sum_add_distrib]

private theorem mem_witt_weight_of_support {θ : WittVector p K} {e : ℕ} {g : ℝ} {P P' : Pol_101 K (exponent_vector 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ witt_weight_submodule_1 p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a ≠ N) :
    P ∈ witt_weight_submodule_1 p K m θ e g := by
  simp only [witt_weight_submodule_1, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (b (relation_term_value m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (b (relation_term_value m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := exists_support_of_evaluated_derivative hb
    obtain ⟨a', ha', hd'⟩ := exists_support_of_evaluated_derivative hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end polynomial_system_vanishing_condition

open polynomial_system_vanishing_condition in
theorem polynomial_vanishing_condition_holds_1 : polynomial_system_vanishing_condition := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a = N ∧ a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have h_mem_588 : ∀ a ∈ (P - P₁).support, Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a ≠ N := fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [witt_family_submodule, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨mem_iff_support_weight_le.2 fun a ha => mem_iff_support_weight_le.1 h.1 a (hsupp a ha).2, fun v e he torsion_points_modular_matrix_property => ?_⟩
  refine mem_witt_weight_of_support (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_mem_588
  rw [add_sub_cancel]
  exact h.2 v e he torsion_points_modular_matrix_property

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
