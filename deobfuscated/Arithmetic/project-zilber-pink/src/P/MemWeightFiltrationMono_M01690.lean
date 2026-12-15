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

def filtered_polynomial_space (s : ℝ) : Submodule K (Pol_101 K (exponent_vector 3 (m + 1))) :=
  restrictSupport K {a | s ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m}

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
  simp only [weighted_exponent_subspace, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply]

theorem mem_joint_weight_filtration_iff : P ∈ joint_weight_filtration p K m r l T s ↔ (∀ i : Fin 2, P ∈ weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ weighted_exponent_subspace p K m v e (T * ((e - 1) * l - s * e)) := by
  simp only [joint_weight_filtration, Submodule.mem_inf, Submodule.mem_iInf]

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
private theorem mul_mem_filtered_space {Q R : Pol_101 K (exponent_vector 3 (m + 1))} (h : Q ∈ filtered_polynomial_space p K m s)
    (h' : R ∈ filtered_polynomial_space p K m s') : Q * R ∈ filtered_polynomial_space p K m (s + s') := by
  refine mem_filtered_polynomial_space_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (mem_filtered_polynomial_space_iff.1 h b hb) (mem_filtered_polynomial_space_iff.1 h' c hc)

private theorem mem_weight_filtration_mono_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep}
    (h : Q ∈ weight_filtration_1 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hγ

private theorem one_mem_weight_filtration_zero_1 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} :
    (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

private theorem unit_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 a :=
  degree_nonneg_of_effective (fun _ => by norm_num) a

private theorem weighted_exponent_subspace_antitone_1 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ weighted_exponent_subspace p K m v e g)
    (hg : g' ≤ g) : P ∈ weighted_exponent_subspace p K m v e g' :=
  mem_iff_derivative_eval_bounds.2 fun I => mem_filtered_polynomial_of_le (mem_iff_derivative_eval_bounds.1 h I) (sub_le_sub_right hg _)

private theorem mem_weighted_exponent_zero (v : Fin 3) (e : ℕ) (P : Pol_101 K (exponent_vector 2 (m + 1))) :
    P ∈ weighted_exponent_subspace p K m v e 0 :=
  mem_iff_derivative_eval_bounds.2 fun I => mem_filtered_space_of_nonpos _ (sub_nonpos.2 (mul_nonneg (by positivity)
    (unit_weight_nonneg I)))

theorem mul_mem_weighted_exponent {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ weighted_exponent_subspace p K m v e g)
    (h' : P' ∈ weighted_exponent_subspace p K m v e g') : P * P' ∈ weighted_exponent_subspace p K m v e (g + g') := by
  classical
  refine mem_iff_derivative_eval_bounds.2 fun I => ?_
  rw [derivative_mul_antidiagonal, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [map_mul]
  refine mem_filtered_polynomial_of_le (mul_mem_filtered_space (mem_iff_derivative_eval_bounds.1 h q.1) (mem_iff_derivative_eval_bounds.1 h' q.2)) (le_of_eq ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, support_partial_degree_add]
  ring

theorem filtered_coefficient_weight_bound {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ weighted_exponent_subspace p K m v e g)
    (I : Mat_100 (exponent_vector 2 (m + 1))) : D p K I P ∈ weighted_exponent_subspace p K m v e (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  classical
  refine mem_iff_derivative_eval_bounds.2 fun J => ?_
  have hJI : D p K J (D p K I P) = (D p K J * D p K I) P := rfl
  rw [hJI, adjoint_basis_mul_expansion, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (mem_filtered_polynomial_of_le (mem_iff_derivative_eval_bounds.1 h L) (le_of_eq ?_))
  have hlo_166 : exists_ring_maps_with_nilpotent_images p (J + I) = exists_ring_maps_with_nilpotent_images p J + exists_ring_maps_with_nilpotent_images p I :=
    funext fun i => by simp only [exists_ring_maps_with_nilpotent_images, Pi.add_apply, map_add]
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 L = finrank_adjoin_le_card_of_galois_labels p 1 (J + I) := by
    rw [adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum 1 (J + I), (Set.Finite.mem_toFinset _).1 hL, hlo_166]
  rw [exists_weighted_homogeneous_monic_relation, support_partial_degree_add]
  ring

theorem mem_joint_filtration_zero : (1 : Pol_101 K (exponent_vector 2 (m + 1))) ∈ joint_weight_filtration p K m r l 0 s := by
  refine mem_joint_weight_filtration_iff.2 ⟨fun _ => mem_weight_filtration_mono_2 one_mem_weight_filtration_zero_1 (by simp), fun v e _ _ => ?_⟩
  rw [zero_mul]; exact mem_weighted_exponent_zero v e 1

theorem mul_mem_joint_filtration (h : P ∈ joint_weight_filtration p K m r l T s) (h' : P' ∈ joint_weight_filtration p K m r l T' s) :
    P * P' ∈ joint_weight_filtration p K m r l (T + T') s := by
  obtain ⟨hd, wed_100⟩ := mem_joint_weight_filtration_iff.1 h
  obtain ⟨hd', hv'⟩ := mem_joint_weight_filtration_iff.1 h'
  refine mem_joint_weight_filtration_iff.2 ⟨fun i => ?_, fun v e h1 h2 => ?_⟩
  · rw [add_mul]; exact mul_mem_weight_filtration_add_2 (hd i) (hd' i)
  · rw [add_mul]; exact mul_mem_weighted_exponent (wed_100 v e h1 h2) (hv' v e h1 h2)

theorem deriv_mem_joint_filtration (h : P ∈ joint_weight_filtration p K m r l T s) {I : Mat_100 (exponent_vector 2 (m + 1))}
    (hI : 2 * (m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ T) : D p K I P ∈ joint_weight_filtration p K m r l T (s + 1) := by
  obtain ⟨hd, wed_100⟩ := mem_joint_weight_filtration_iff.1 h
  have has_matrix_derivative_at_ratio := unit_weight_nonneg (p := p) I
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have adj_101 : 0 ≤ T := le_trans (mul_nonneg (by positivity) has_matrix_derivative_at_ratio) hI
  refine mem_joint_weight_filtration_iff.2 ⟨fun i => mem_weight_filtration_mono_2 (derivative_mem_weight_filtration_2 I (hd i)) ?_, fun v e h1 h2 =>
    weighted_exponent_subspace_antitone_1 (filtered_coefficient_weight_bound (wed_100 v e h1 h2) I) ?_⟩
  · have : 0 ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) I := degree_nonneg_of_effective (fun _ => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num) I
    nlinarith
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    have he0 : (0 : ℝ) ≤ e := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hI) he0, mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio (sub_nonneg.2 he)) hm0,
      mul_nonneg has_matrix_derivative_at_ratio (sub_nonneg.2 he), mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio he0) hm0]

theorem joint_weight_filtration_step (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    joint_weight_filtration p K m r l T' s ≤ joint_weight_filtration p K m r l T (s + 1) := by
  intro Q hQ
  obtain ⟨h_loc_1230, h_loc_18550⟩ := mem_joint_weight_filtration_iff.1 hQ
  refine mem_joint_weight_filtration_iff.2 ⟨fun i => mem_weight_filtration_mono_2 (h_loc_1230 i) ?_, fun v e h1 h2 => weighted_exponent_subspace_antitone_1 (h_loc_18550 v e h1 h2) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hT (add_nonneg hl hs)]
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.2 he),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hT) hs) (by linarith : (0 : ℝ) ≤ e)]

private theorem binary_adjoint_span_decomposition (a : Mat_100 (exponent_vector 2 (m + 1))) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) a + finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {1}) a := by
  simp [adjoint_weight_one_eq_sum, Fin.sum_univ_two, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]

theorem adjoint_filtration_le_weight_filtration : joint_weight_filtration p K m r l T s ≤ weight_filtration_1 p _ K 1 (2 * (T * (l + s))) := by
  intro Q hQ
  have hd := (mem_joint_weight_filtration_iff.1 hQ).1
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h0 := mem_iff_support_weight_le.1 (hd 0) a ha
  have h1 := mem_iff_support_weight_le.1 (hd 1) a ha
  rw [binary_adjoint_span_decomposition a]
  linarith

variable (p m) in
private def masked_power_weight (v : RelationTerm (exponent_vector 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_coefficient_condition_of_variables (σ : ℤ) (t : Fin 3) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) (if t = 1 then 0 else σ) m
      (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < exponent_vector 3 (m + 1) t := Nat.lt_succ_of_le hj
  have hc : (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K t).coeff j = X (⟨(t, j), hj'⟩ : RelationTerm (exponent_vector 3 (m + 1))) := by
    simp [exists_universal_support_polynomial, hj]
    rfl
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * masked_power_weight p m ⟨(t, j), hj'⟩ := by
    by_cases ht : t = 1 <;> simp [masked_power_weight, ht]
  rw [hc, hw]
  exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ _

private theorem joint_coordinate_filtered (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) σ m (joint_or_coordinate_function p K m v e i) := by
  have h0 : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) σ m (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0) :=
    (witt_coefficient_condition_of_variables σ 0).ideal_morphism_transport (by simp)
  have h1 : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) 0 m (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1) :=
    (witt_coefficient_condition_of_variables σ 1).ideal_morphism_transport (by simp)
  have h2 : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) σ m (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2) :=
    (witt_coefficient_condition_of_variables σ 2).ideal_morphism_transport (by simp)
  have hw : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) σ m
      (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1 ^ e * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2) :=
    ((h1.pow e).mul h2).ideal_morphism_transport (by ring)
  have hd : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) σ m
      (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1 ^ e * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2 -
        exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0) := by
    rw [sub_eq_add_neg]
    exact hw.add h0.exi_106
  fin_cases v <;> fin_cases i <;> simp [joint_or_coordinate_function, sig] <;> first | exact hw | exact h0 | exact hd

private theorem exponent_weight_eq_sum {v : Fin 3} {e : ℕ} {a : Mat_100 (exponent_vector 2 (m + 1))} {c : K}
    {b : Mat_100 (exponent_vector 3 (m + 1))} (hb : b ∈ (ev K _ (joint_or_coordinate_function p K m v e) (monomial a c)).support) :
    Finsupp.weight (masked_power_weight p m) b = ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ) := by
  have key : ∀ σ : ℤ, Finsupp.weight (fun v => σ * masked_power_weight p m v) b ≤ σ * ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ) := by
    intro σ
    refine MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 (witt_eval_mem_filtration (Q := monomial a c) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v)
      (MultivariatePolynomial_2.monotone_weight_filtration _) (fun c => ?_) (z := joint_or_coordinate_function p K m v e) (g := fun _ => σ)
      (fun i j hj => joint_coordinate_filtered σ v e i j (Nat.le_of_lt_succ hj)) ?_) b hb
    · rw [MvPolynomial.algebraMap_eq]
      exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c
    · intro a' ha'
      obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha')
      exact le_of_eq (Finset.mul_sum _ _ _).symm
  have coefficient_linear_map_3 : ∀ σ : ℤ, Finsupp.weight (fun v => σ * masked_power_weight p m v) b =
      σ * Finsupp.weight (masked_power_weight p m) b := by
    intro σ
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := key 1
  have h2 := key (-1)
  rw [coefficient_linear_map_3] at h1 h2
  linarith

private theorem weight_eq_finsupp_weight {v : Fin 3} {e : ℕ} {I : Mat_100 (exponent_vector 2 (m + 1))}
    {b : Mat_100 (exponent_vector 3 (m + 1))} (hb : b ∈ (ev K _ (joint_or_coordinate_function p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, finrank_adjoin_le_card_of_galois_labels p 1 a =
      (Finsupp.weight (masked_power_weight p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + finrank_adjoin_le_card_of_galois_labels p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, global_bound_of_local_estimates⟩ := exists_support_of_derivative_support ha'
  refine ⟨a, ha, ?_⟩
  rw [exponent_weight_eq_sum hb', adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum 1 I, global_bound_of_local_estimates]
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, one_mul, exponent_vector]
  push_cast
  ring

private theorem mem_weighted_exponent_of_vanishing {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ weighted_exponent_subspace p K m v e g)
    (hP : ∀ a ∈ P.support, finrank_adjoin_le_card_of_galois_labels p 1 a = γ) (hP' : ∀ a ∈ P'.support, finrank_adjoin_le_card_of_galois_labels p 1 a ≠ γ) :
    P ∈ weighted_exponent_subspace p K m v e g := by
  refine mem_iff_derivative_eval_bounds.2 fun I => mem_filtered_polynomial_space_iff.2 fun b hb => ?_
  refine mem_filtered_polynomial_space_iff.1 (mem_iff_derivative_eval_bounds.1 h I) b ?_
  have h0 : (ev K _ (joint_or_coordinate_function p K m v e) (D p K I P')).coeff b = 0 := by
    by_contra eva_108
    obtain ⟨a', ha', e'⟩ := weight_eq_finsupp_weight (mem_support_iff.2 eva_108)
    obtain ⟨a, ha, e⟩ := weight_eq_finsupp_weight hb
    exact hP' a' ha' (e'.trans (e.symm.trans (hP a ha)))
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0,
    add_zero]
  exact mem_support_iff.1 hb

theorem exists_nonzero_weight_component (h : P ∈ joint_weight_filtration p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ joint_weight_filtration p K m r l T s ∧ P₁ ∈ weighted_polynomial_subspace p _ K 1 γ := by
  classical
  obtain ⟨a₀, ha₀⟩ := ne_zero_iff.1 h0
  set P₁ := weightedHomogeneousComponent
    (fun v : RelationTerm (exponent_vector 2 (m + 1)) => (1 : Fin 2 → ℝ) v.1.1 * exists_monic_division_degree_bound p v) (finrank_adjoin_le_card_of_galois_labels p 1 a₀) P
  have c1 : ∀ a, finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 a₀ → P₁.coeff a = P.coeff a := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_left ha)
  have c2 : ∀ a, finrank_adjoin_le_card_of_galois_labels p 1 a ≠ finrank_adjoin_le_card_of_galois_labels p 1 a₀ → P₁.coeff a = 0 := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_right ha)
  have s1 : ∀ a ∈ P₁.support, finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 a₀ ∧ a ∈ P.support := by
    intro a ha
    have eva_108 := mem_support_iff.1 ha
    by_cases hd : finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 a₀
    · exact ⟨hd, mem_support_iff.2 (c1 a hd ▸ eva_108)⟩
    · exact absurd (c2 a hd) eva_108
  have s2 : ∀ a ∈ (P - P₁).support, finrank_adjoin_le_card_of_galois_labels p 1 a ≠ finrank_adjoin_le_card_of_galois_labels p 1 a₀ := by
    intro a ha hd
    rw [mem_support_iff, MvPolynomial.coeff_sub, c1 a hd, sub_self] at ha
    exact ha rfl
  obtain ⟨hd, wed_100⟩ := mem_joint_weight_filtration_iff.1 h
  have hsum : P₁ + (P - P₁) = P := by ring
  refine ⟨P₁, finrank_adjoin_le_card_of_galois_labels p 1 a₀, ne_zero_iff.2 ⟨a₀, by rwa [c1 a₀ rfl]⟩, mem_joint_weight_filtration_iff.2 ⟨fun i =>
    mem_iff_support_weight_le.2 fun a ha => mem_iff_support_weight_le.1 (hd i) a (s1 a ha).2, fun v e h1 h2 =>
    mem_weighted_exponent_of_vanishing (by rw [hsum]; exact wed_100 v e h1 h2) (fun a ha => (s1 a ha).1) s2⟩,
    mem_weighted_polynomial_subspace_iff.2 fun a ha => (s1 a ha).1⟩

theorem mul_mem_perturbed_filtration (h : P ∈ perturbed_joint_filtration p K m r l T s δ) (h' : P' ∈ perturbed_joint_filtration p K m r l T' s δ') :
    P * P' ∈ perturbed_joint_filtration p K m r l (T + T') s (δ + δ') := by
  have hmem := Submodule.mul_mem_mul h h'
  rw [perturbed_joint_filtration, perturbed_joint_filtration, Submodule.span_mul_span] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨P₁, h₁, A₁, hA₁, rfl⟩, _, ⟨P₂, h₂, A₂, hA₂, rfl⟩, rfl⟩
  exact ⟨P₁ * P₂, mul_mem_joint_filtration h₁ h₂, A₁ * A₂, mul_mem_weight_filtration_add_2 hA₁ hA₂, by ring⟩

theorem pow_mem_perturbed_filtration (h : P ∈ perturbed_joint_filtration p K m r l T s δ) (k : ℕ) :
    P ^ k ∈ perturbed_joint_filtration p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, mem_joint_filtration_zero, 1, one_mem_weight_filtration_zero_1, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul, add_one_mul]
    exact mul_mem_perturbed_filtration ih h

theorem perturbed_filtration_mono (h : joint_weight_filtration p K m r l T s ≤ joint_weight_filtration p K m r l T' s') (hδ : δ ≤ δ') :
    perturbed_joint_filtration p K m r l T s δ ≤ perturbed_joint_filtration p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨P₁, h₁, A, hA, rfl⟩
  exact ⟨P₁, h h₁, A, mem_weight_filtration_mono_2 hA hδ, rfl⟩

end Ari_102.Pri_101.PolynomialElimination_2
