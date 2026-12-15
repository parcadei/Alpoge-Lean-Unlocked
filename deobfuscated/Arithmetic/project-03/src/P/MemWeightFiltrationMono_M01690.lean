module
public import P.MemIffSupportWeightLe_M28137
public import P.ExistsResidueSpecialization_M57832

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

abbrev exponent_vector (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def joint_or_coordinate_function (v : Fin 3) (e : ℕ) : WittCoordinateLift p (Fin 2) (Pol_101 K (exponent_vector 3 (m + 1))) :=
  ![sig v e (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) 0, sig v e (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) 1]

def relation_term_value : RelationTerm (exponent_vector 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def filtered_polynomial_space (s : ℝ) : Submodule K (Pol_101 K (exponent_vector 3 (m + 1))) := restrictSupport K {a | s ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m}

def weighted_exponent_subspace (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (Pol_101 K (exponent_vector 2 (m + 1))) :=
  ⨅ I : Mat_100 (exponent_vector 2 (m + 1)), (filtered_polynomial_space p K m (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I)).comap
    ((ev K _ (joint_or_coordinate_function p K m v e)).toLinearMap ∘ₗ D p K I)

def joint_weight_filtration (r : ℕ) (l T s : ℝ) : Submodule K (Pol_101 K (exponent_vector 2 (m + 1))) :=
  (⨅ i : Fin 2, weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), weighted_exponent_subspace p K m v e (T * ((e - 1) * l - s * e))

def perturbed_joint_filtration (r : ℕ) (l T s δ : ℝ) : Submodule K (Pol_101 K (exponent_vector 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ joint_weight_filtration p K m r l T s, ∃ A ∈ weight_filtration_1 p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : Pol_101 K (exponent_vector 2 (m + 1))}

theorem mem_iff_derivative_eval_bounds {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ weighted_exponent_subspace p K m v e g ↔
    ∀ I, ev K _ (joint_or_coordinate_function p K m v e) (D p K I P) ∈ filtered_polynomial_space p K m (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  simp [weighted_exponent_subspace, Submodule.mem_iInf]

theorem mem_joint_weight_filtration_iff : P ∈ joint_weight_filtration p K m r l T s ↔ (∀ i : Fin 2, P ∈ weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ weighted_exponent_subspace p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [joint_weight_filtration, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem mem_filtered_polynomial_space_iff {Q : Pol_101 K (exponent_vector 3 (m + 1))} :
    Q ∈ filtered_polynomial_space p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem mem_filtered_polynomial_of_le {Q : Pol_101 K (exponent_vector 3 (m + 1))} (h : Q ∈ filtered_polynomial_space p K m s) (hs : s' ≤ s) :
    Q ∈ filtered_polynomial_space p K m s' :=
  mem_filtered_polynomial_space_iff.2 fun a ha => hs.trans (mem_filtered_polynomial_space_iff.1 h a ha)

omit [Fact p.Prime] in
private theorem mem_filtered_space_of_nonpos (Q : Pol_101 K (exponent_vector 3 (m + 1))) (hs : s ≤ 0) : Q ∈ filtered_polynomial_space p K m s :=
  mem_filtered_polynomial_space_iff.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem mul_mem_filtered_space {Q R : Pol_101 K (exponent_vector 3 (m + 1))} (h : Q ∈ filtered_polynomial_space p K m s) (h' : R ∈ filtered_polynomial_space p K m s') :
    Q * R ∈ filtered_polynomial_space p K m (s + s') := by
  refine mem_filtered_polynomial_space_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (mem_filtered_polynomial_space_iff.1 h b hb) (mem_filtered_polynomial_space_iff.1 h' c hc)

private theorem mem_weight_filtration_mono_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep}
    (h : Q ∈ weight_filtration_1 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hγ

private theorem one_mem_weight_filtration_zero_1 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (p := p) (ω := ω) (γ := 0) (Q := (0 : Pol_101 K dep)) (zero_mem _) 0

private theorem unit_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 a :=
  degree_nonneg_of_effective (fun _ => zero_le_one) a

private theorem weighted_exponent_subspace_antitone_1 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ weighted_exponent_subspace p K m v e g) (hg : g' ≤ g) :
    P ∈ weighted_exponent_subspace p K m v e g' :=
  mem_iff_derivative_eval_bounds.2 fun I => mem_filtered_polynomial_of_le (mem_iff_derivative_eval_bounds.1 h I) (by linarith)

private theorem mem_weighted_exponent_zero (v : Fin 3) (e : ℕ) (P : Pol_101 K (exponent_vector 2 (m + 1))) : P ∈ weighted_exponent_subspace p K m v e 0 := by
  refine mem_iff_derivative_eval_bounds.2 fun I => mem_filtered_space_of_nonpos _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I := mul_nonneg (by positivity) (unit_weight_nonneg I)
  linarith

theorem mul_mem_weighted_exponent {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ weighted_exponent_subspace p K m v e g) (h' : P' ∈ weighted_exponent_subspace p K m v e g') :
    P * P' ∈ weighted_exponent_subspace p K m v e (g + g') := by
  refine mem_iff_derivative_eval_bounds.2 fun I => ?_
  rw [derivative_mul_antidiagonal, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : finrank_adjoin_le_card_of_galois_labels p 1 I = finrank_adjoin_le_card_of_galois_labels p 1 q.1 + finrank_adjoin_le_card_of_galois_labels p 1 q.2 := by
    rw [← support_partial_degree_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine mem_filtered_polynomial_of_le (mul_mem_filtered_space (mem_iff_derivative_eval_bounds.1 h q.1) (mem_iff_derivative_eval_bounds.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring

theorem filtered_coefficient_weight_bound {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ weighted_exponent_subspace p K m v e g) (I : Mat_100 (exponent_vector 2 (m + 1))) :
    D p K I P ∈ weighted_exponent_subspace p K m v e (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  refine mem_iff_derivative_eval_bounds.2 fun J => ?_
  rw [← Module.End.mul_apply, adjoint_basis_mul_expansion, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (mem_filtered_polynomial_of_le (mem_iff_derivative_eval_bounds.1 h L) (le_of_eq ?_))
  have hlo_166 : exists_ring_maps_with_nilpotent_images p L = exists_ring_maps_with_nilpotent_images p J + exists_ring_maps_with_nilpotent_images p I := by simpa using hL
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 L = finrank_adjoin_le_card_of_galois_labels p 1 J + finrank_adjoin_le_card_of_galois_labels p 1 I := by
    simp only [adjoint_weight_one_eq_sum, hlo_166, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [exists_weighted_homogeneous_monic_relation]; ring

theorem mem_joint_filtration_zero : (1 : Pol_101 K (exponent_vector 2 (m + 1))) ∈ joint_weight_filtration p K m r l 0 s := by
  refine mem_joint_weight_filtration_iff.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact one_mem_weight_filtration_zero_1
  · rw [zero_mul]; exact mem_weighted_exponent_zero v e 1

theorem mul_mem_joint_filtration (h : P ∈ joint_weight_filtration p K m r l T s) (h' : P' ∈ joint_weight_filtration p K m r l T' s) : P * P' ∈ joint_weight_filtration p K m r l (T + T') s := by
  obtain ⟨hd, wed_100⟩ := mem_joint_weight_filtration_iff.1 h
  obtain ⟨hd', hv'⟩ := mem_joint_weight_filtration_iff.1 h'
  refine mem_joint_weight_filtration_iff.2 ⟨fun i => ?_, fun v e he torsion_points_modular_matrix_property => ?_⟩
  · rw [add_mul]; exact mul_mem_weight_filtration_add_2 (hd i) (hd' i)
  · rw [add_mul]; exact mul_mem_weighted_exponent (wed_100 v e he torsion_points_modular_matrix_property) (hv' v e he torsion_points_modular_matrix_property)

theorem deriv_mem_joint_filtration (h : P ∈ joint_weight_filtration p K m r l T s) {I : Mat_100 (exponent_vector 2 (m + 1))} (hI : 2 * (m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ T) :
    D p K I P ∈ joint_weight_filtration p K m r l T (s + 1) := by
  obtain ⟨hd, wed_100⟩ := mem_joint_weight_filtration_iff.1 h
  have hI0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := unit_weight_nonneg I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine mem_joint_weight_filtration_iff.2 ⟨fun i => mem_weight_filtration_mono_2 (derivative_mem_weight_filtration_2 I (hd i)) ?_, fun v e he torsion_points_modular_matrix_property => weighted_exponent_subspace_antitone_1 (filtered_coefficient_weight_bound (wed_100 v e he torsion_points_modular_matrix_property) I) ?_⟩
  · have : 0 ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) I := degree_nonneg_of_effective (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num) I
    linarith
  · have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 2 * (m + 1) * e * finrank_adjoin_le_card_of_galois_labels p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem joint_weight_filtration_step (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    joint_weight_filtration p K m r l T' s ≤ joint_weight_filtration p K m r l T (s + 1) := by
  intro P h
  obtain ⟨exists_weighted_homogeneous_monic_relation, wed_100⟩ := mem_joint_weight_filtration_iff.1 h
  refine mem_joint_weight_filtration_iff.2 ⟨fun i => mem_weight_filtration_mono_2 (exists_weighted_homogeneous_monic_relation i) ?_, fun v e he torsion_points_modular_matrix_property => weighted_exponent_subspace_antitone_1 (wed_100 v e he torsion_points_modular_matrix_property) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith

theorem adjoint_filtration_le_weight_filtration : joint_weight_filtration p K m r l T s ≤ weight_filtration_1 p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := mem_joint_weight_filtration_iff.1 h
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have hsum : finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) a + finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {1}) a := by
    simp [adjoint_weight_one_eq_sum, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Fin.sum_univ_two]
  have h0 := mem_iff_support_weight_le.1 (hd 0) a ha
  have h1 := mem_iff_support_weight_le.1 (hd 1) a ha
  linarith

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

private theorem joint_coordinate_filtered (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) σ m (joint_or_coordinate_function p K m v e i) := by
  have h0 := witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) σ 0
  have h1 := witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) σ 1
  have h2 := witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).ideal_morphism_transport (δ := σ) (by ring)
  have hsub := hl.add h0.exi_106
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem exponent_weight_eq_sum {v : Fin 3} {e : ℕ} {a : Mat_100 (exponent_vector 2 (m + 1))} {c : K}
    {b : Mat_100 (exponent_vector 3 (m + 1))} (hb : b ∈ (ev K _ (joint_or_coordinate_function p K m v e) (monomial a c)).support) :
    Finsupp.weight (masked_power_weight p m) b = ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (masked_power_weight p m) b ≤ σ * ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ) := by
    intro σ
    have exi_115 : ev K _ (joint_or_coordinate_function p K m v e) (monomial a c) ∈
        (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v).F (σ * ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ)) := by
      refine witt_eval_mem_filtration (K := K) (dep := exponent_vector 2 (m + 1)) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) (MultivariatePolynomial_2.monotone_weight_filtration _)
        (fun c => ?_) (z := joint_or_coordinate_function p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c
      · exact joint_coordinate_filtered σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 exi_115 b hb
    have hσ : Finsupp.weight (fun v => σ * masked_power_weight p m v) b = σ * Finsupp.weight (masked_power_weight p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem weight_eq_finsupp_weight {v : Fin 3} {e : ℕ} {I : Mat_100 (exponent_vector 2 (m + 1))} {b : Mat_100 (exponent_vector 3 (m + 1))}
    (hb : b ∈ (ev K _ (joint_or_coordinate_function p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, finrank_adjoin_le_card_of_galois_labels p 1 a = (Finsupp.weight (masked_power_weight p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + finrank_adjoin_le_card_of_galois_labels p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, hlo_166⟩ := exists_support_of_derivative_support ha'
  refine ⟨a, ha, ?_⟩
  rw [exponent_weight_eq_sum hb']
  simp only [adjoint_weight_one_eq_sum, hlo_166, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem mem_weighted_exponent_of_vanishing {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ weighted_exponent_subspace p K m v e g)
    (hP : ∀ a ∈ P.support, finrank_adjoin_le_card_of_galois_labels p 1 a = γ) (hP' : ∀ a ∈ P'.support, finrank_adjoin_le_card_of_galois_labels p 1 a ≠ γ) : P ∈ weighted_exponent_subspace p K m v e g := by
  refine mem_iff_derivative_eval_bounds.2 fun I => mem_filtered_polynomial_space_iff.2 fun b hb => mem_filtered_polynomial_space_iff.1 (mem_iff_derivative_eval_bounds.1 h I) b ?_
  have hb' : b ∉ (ev K _ (joint_or_coordinate_function p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := weight_eq_finsupp_weight hb
    obtain ⟨a', ha', hd'⟩ := weight_eq_finsupp_weight hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

theorem exists_nonzero_weight_component (h : P ∈ joint_weight_filtration p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ joint_weight_filtration p K m r l T s ∧ P₁ ∈ weighted_polynomial_subspace p _ K 1 γ := by
  classical
  obtain ⟨hd, wed_100⟩ := mem_joint_weight_filtration_iff.1 h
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
  refine ⟨P₁, finrank_adjoin_le_card_of_galois_labels p 1 a₀, fun hz => ?_, mem_joint_weight_filtration_iff.2 ⟨fun i => ?_, fun v e he torsion_points_modular_matrix_property => ?_⟩,
    mem_weighted_polynomial_subspace_iff.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact mem_iff_support_weight_le.2 fun a ha => mem_iff_support_weight_le.1 (hd i) a (hsupp a ha).2
  · refine mem_weighted_exponent_of_vanishing (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_mem_588
    rw [add_sub_cancel]
    exact wed_100 v e he torsion_points_modular_matrix_property

theorem mul_mem_perturbed_filtration (h : P ∈ perturbed_joint_filtration p K m r l T s δ) (h' : P' ∈ perturbed_joint_filtration p K m r l T' s δ') :
    P * P' ∈ perturbed_joint_filtration p K m r l (T + T') s (δ + δ') := by
  have hmul : perturbed_joint_filtration p K m r l T s δ * perturbed_joint_filtration p K m r l T' s δ' ≤ perturbed_joint_filtration p K m r l (T + T') s (δ + δ') := by
    rw [perturbed_joint_filtration, perturbed_joint_filtration, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', mul_mem_joint_filtration hQ hQ', A * A', mul_mem_weight_filtration_add_2 hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')

theorem pow_mem_perturbed_filtration (h : P ∈ perturbed_joint_filtration p K m r l T s δ) (k : ℕ) : P ^ k ∈ perturbed_joint_filtration p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, mem_joint_filtration_zero, 1, one_mem_weight_filtration_zero_1, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact mul_mem_perturbed_filtration ih h

theorem perturbed_filtration_mono (h : joint_weight_filtration p K m r l T s ≤ joint_weight_filtration p K m r l T' s') (hδ : δ ≤ δ') :
    perturbed_joint_filtration p K m r l T s δ ≤ perturbed_joint_filtration p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, mem_weight_filtration_mono_2 hA hδ, rfl⟩

end Ari_102.Pri_101.PolynomialElimination_2
