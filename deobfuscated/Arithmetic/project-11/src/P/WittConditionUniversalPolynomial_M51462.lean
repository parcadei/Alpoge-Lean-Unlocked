import P.AdjointComponentWeight_M42929
import P.MemIffSupportWeightLe_M28137
import P.ExistsUniformTraceBound_M44118
import P.WeightSingle_M81211
import Q.ArithmeticAction_M31110

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section projective_valuation_matrix_condition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_coefficient_condition_map_const {ι : Type} {dep : ι → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (WittVector.map (C : K →+* Pol_101 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem witt_condition_universal_polynomial (m : ℕ) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l) :=
  (witt_coeff_universal_support (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).ideal_morphism_transport (by simp)

private theorem mem_weight_filtration_of_bound_1 {m : ℕ} {P : Pol_101 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 γ := by
  have h := MultivariatePolynomials_1.mem_weight_filtration_2 (p := p) (fun _ => le_rfl) hP
  simp only [MultivariatePolynomials_1.univ_coefficient_eq_one] at h
  exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hx

private theorem coordinate_mem_integral_filtration {m l : ℕ} {P : Pol_101 K fun _ : ι => m + 1}
    (hP : P ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :
    P ∈ (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F (1 * (p : ℤ) ^ l) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine MultivariatePolynomial_2.mem_weight_filtration_iff_1.2 fun a ha => ?_
  rw [MultivariatePolynomial_2.weight_int_cast, one_mul]
  have h1 := weight_mul_prime_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [MultivariatePolynomials_1.univ_coefficient_eq_one] at h1
  have h2 : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) := mem_iff_support_weight_le.1 hP a ha
  have h4 : (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℝ) * p ≤ (p : ℝ) ^ l * p := by
    rw [h1, ← pow_succ]
    calc finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) * (p :
          ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (l + 1) := div_mul_cancel₀ _ (by positivity)
  have h3 : (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℝ) ≤ (p : ℝ) ^ l :=
      le_of_mul_le_mul_right h4 hp
  exact_mod_cast h3

private theorem witt_polynomial_evaluation_bound {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : WittCoordinateLift p ι (Pol_101 K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : Pol_101 K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ weight_filtration_1 p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (witt_coefficient_filtration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : RelationTerm (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration _ MultivariatePolynomials_1.polynomial_filtration_monotone_2 (fun c' => MultivariatePolynomials_1.algebra_map_mem_witt_filtration_zero c')
      (fun v : RelationTerm (fun _ : ι => m + 1) => (c : ℤ) * (weighted_monomial_index p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (weighted_monomial_index p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [weighted_monomial_index]
      rw [hw]
      exact h
    · have h1 := weight_mul_prime_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
          (fun _ => le_rfl) Finset.univ a
      simp only [MultivariatePolynomials_1.univ_coefficient_eq_one] at h1
      have h2 : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ := mem_iff_support_weight_le.1 hQ a ha
      have h3 : (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have abv_100 : Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) =>
          (c : ℤ) * (weighted_monomial_index p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [abv_100]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine mem_weight_filtration_of_bound_1 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤
        c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring

private theorem mem_weight_filtration {κ : Type} {dep : κ → ℕ} (b : Mat_100 dep) (x : K) :
    monomial b x ∈ weight_filtration_1 p dep K 1 (finrank_adjoin_le_card_of_galois_labels p 1 b) :=
  mem_iff_support_weight_le.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_pow_mem_weight_filtration_1 {m : ℕ} {κ : Type} (s : Finset κ) (f : κ → Pol_101 K fun _ : ι => m + 1)
    (e : κ → ℕ)
    (g : κ → ℝ) (hf : ∀ k ∈ s, f k ^ e k ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 (g k)) :
    ∏ k ∈ s, f k ^ e k ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_iff_support_weight_le.2 fun a ha => ?_
    have ha' : a ∈ (monomial (0 : Mat_100 fun _ : ι => m + 1) (1 : K)).support := ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
    exact le_of_eq (map_zero _)
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact mul_mem_weight_filtration_add_2 (hf k (Finset.mem_insert_self k s))
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
end projective_valuation_matrix_condition

section AnalyticLocalSection
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

private def constant_arity_term (m : ℕ) (l : ι) : RelationTerm fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem homogeneous_mem_weight_filtration (m : ℕ) (l : ι) (e : ℕ) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 ^ e ∈
      weight_filtration_1 p (fun _ : ι => m + 1) K 1 ((e : ℝ) * p / (p : ℝ) ^ (m + 1)) := by
  rw [show (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 =
      X (constant_arity_term m l) by simp [exists_universal_support_polynomial, constant_arity_term], X_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
  exact le_of_eq
      (by simp only [exists_monic_division_degree_bound, constant_arity_term, Pi.one_apply, one_mul, zero_add, pow_one, mul_div_assoc])

private theorem witt_coordinate_substitution (r m : ℕ) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (m : ℤ) m
      (witt_vector_transform_1 p r m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l)) := by
  have hU := witt_condition_universal_polynomial (p := p) (K := K) m l
  have ht : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (WittVector.teichmuller p ((exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0)) :=
    MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (by simpa using hU 0 (Nat.zero_le m))
  have hs : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l - WittVector.teichmuller p
          ((exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hU.add ht.exi_106
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hC : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 0 m
      ((r.choose i : ℕ) : WittVector p (Pol_101 K fun _ : ι => m + 1)) := by
    rw [← map_natCast (WittVector.map (C : K →+* Pol_101 K fun _ : ι => m + 1))]
    exact witt_coefficient_condition_map_const _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) m _
  exact ((hC.mul (ht.pow (m - i))).mul (hs.pow i)).ideal_morphism_transport (by rw [Nat.cast_sub hi']; ring)

private theorem coeff_mul_universal_coordinate [CharP K p] (hS : pairing_degree_condition) {m r : ℕ} (h_loc_16964 : m ≤ r) (l : ι)
    (W : WittVector p (Pol_101 K fun _ : ι => m + 1)) {j : ℕ} (hj : j ≤ m) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l ^ r * W).coeff j =
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 ^ ((r - m) * p ^ j) *
        (witt_vector_transform_1 p r m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l) * W).coeff j := by
  have h := hS p (Pol_101 K fun _ : ι => m + 1) r m h_loc_16964 (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l)
  have ht := MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 h
  have ht' : WittVector.truncate (m + 1) (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l ^ r * W) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 ^ (r - m)) *
        (witt_vector_transform_1 p r m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l) * W)) := by
    rw [map_pow (WittVector.teichmuller p), ← mul_assoc, map_mul, map_mul, ht]
  rw [MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.1 ht' j hj, MultivariatePolynomial_2.teichmuller_mul_coeff_2, ← pow_mul]

private theorem universal_coordinate_family [CharP K p] (hS : pairing_degree_condition) {N m r : ℕ} (h_loc_16964 : m ≤ r)
    (u : Fin N → ι)
    (W : WittCoordinateLift p (Fin N) (Pol_101 K fun _ : ι => m + 1)) (a : Mat_100 fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) (fun k => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k) ^ r * W k)
        (monomial a 1) =
      (∏ k, (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * exists_ring_maps_with_nilpotent_images p a k)) *
        ev K (fun _ : Fin N => m + 1)
          (fun k => witt_vector_transform_1 p r m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)) * W k)
              (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one, map_one, mul_one]
    refine (Finset.prod_eq_one fun k _ => ?_).symm
    rw [show exists_ring_maps_with_nilpotent_images p (0 : Mat_100 fun _ : Fin N => m + 1) k = 0 from map_zero _, mul_zero, pow_zero]
  | add a b ha hb =>
    have hm : (monomial (a + b) (1 : K) : Pol_101 K fun _ : Fin N => m + 1) =
        monomial a 1 * monomial b 1 := by
      rw [monomial_mul, one_mul]
    have hlo_166 : ∀ k, exists_ring_maps_with_nilpotent_images p (a + b) k = exists_ring_maps_with_nilpotent_images p a k + exists_ring_maps_with_nilpotent_images p b k := fun k => map_add _ _ _
    have height_bound_prod : ∏ k, (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * exists_ring_maps_with_nilpotent_images p (a + b) k) =
        (∏ k, (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * exists_ring_maps_with_nilpotent_images p a k)) *
          ∏ k, (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * exists_ring_maps_with_nilpotent_images p b k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [hlo_166 k, mul_add, pow_add]
    rw [hm, map_mul, map_mul, ha, hb, height_bound_prod]
    ring
  | single v e =>
    have hlo_166 : ∀ k, exists_ring_maps_with_nilpotent_images p (Finsupp.single v e) k = if v.1.1 = k then e * p ^ v.1.2 else 0 :=
        fun k => by
      rw [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
    rw [← X_pow_eq_monomial, map_pow, map_pow, ev_variable, ev_variable]
    try beta_reduce
    rw [coeff_mul_universal_coordinate p hS h_loc_16964 (u v.1.1) (W v.1.1) (Nat.le_of_lt_succ v.2),
      Finset.prod_eq_single v.1.1 (fun k _ hk => by
          rw [hlo_166, if_neg (Ne.symm hk), mul_zero, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), hlo_166, if_pos rfl, mul_pow, ← pow_mul,
      mul_assoc, mul_comm (p ^ v.1.2) e]

private theorem support_weight_lower_bound_2 {N m c : ℕ} {Q : Pol_101 K fun _ : Fin N => m + 1} (k : Fin N)
    (hQ : Q ∈ weighted_polynomial_submodule_1 p (fun _ : Fin N => m + 1) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {k}) c) {a : Mat_100 fun _ : Fin N => m + 1}
    (ha : a ∈ Q.support) :
    p ^ m * c ≤ exists_ring_maps_with_nilpotent_images p a k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := mem_filtration_iff_support.1 hQ a ha
  rw [adjoint_weight_one_eq_sum, Finset.sum_eq_single k (fun l _ hl => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hl])
    (fun h => absurd (Finset.mem_univ k) h)] at h
  simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Finset.mem_singleton_self, ↓reduceIte, one_mul] at h
  have h2 : (c : ℝ) * (p : ℝ) ^ (m + 1) ≤ exists_ring_maps_with_nilpotent_images p a k * p := (le_div_iff₀ (by positivity)).1 h
  have h3 : (c : ℝ) * (p : ℝ) ^ m ≤ exists_ring_maps_with_nilpotent_images p a k :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← pow_succ]; exact h2) hp
  have h4 : ((p ^ m * c : ℕ) : ℝ) ≤ exists_ring_maps_with_nilpotent_images p a k := by push_cast; linarith
  exact_mod_cast h4
end AnalyticLocalSection

theorem polynomial_circuit_condition_holds : polynomial_circuit_condition := by
  unfold polynomial_circuit_condition prime_independence_condition_1
  intro hS p _ K _ _ ι _ _ N m r c u W Q γ h_loc_16964 hW h_arg_13429 one_sub_commutes_ad
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h_loc_16179 : ∀ k, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m + 1 : ℕ) : ℤ) m
      (witt_vector_transform_1 p r m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)) * W k) := fun k =>
    ((witt_coordinate_substitution p r m (u k)).mul (fun l hl =>
        coordinate_mem_integral_filtration (hW k l (Nat.lt_succ_of_le hl)))).ideal_morphism_transport
      (by push_cast; ring)
  refine ⟨∑ a ∈ Q.support, Q.coeff a • ((∏ k, (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)).coeff 0 ^
      ((r - m) * (exists_ring_maps_with_nilpotent_images p a k - p ^ m * c))) * ev K (fun _ : Fin N => m + 1)
        (fun k => witt_vector_transform_1 p r m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)) * W k)
            (monomial a 1)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ := mem_iff_support_weight_le.1 h_arg_13429 a ha
    have has_matrix_derivative_at_ratio : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := degree_nonneg_of_effective (fun _ => zero_le_one) a
    have hmem := mul_mem_weight_filtration_add_2
      (prod_pow_mem_weight_filtration_1 Finset.univ (fun k => (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)).coeff 0)
        (fun k => (r - m) * (exists_ring_maps_with_nilpotent_images p a k - p ^ m * c))
        (fun k => (((r - m) * (exists_ring_maps_with_nilpotent_images p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))
        (fun k _ => homogeneous_mem_weight_filtration p m (u k) _))
      (witt_polynomial_evaluation_bound _ (m + 1) h_loc_16179 (mem_weight_filtration (p := p) a (1 : K)))
    have hsum : ∑ k, (((r - m) * (exists_ring_maps_with_nilpotent_images p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1) ≤
        ((r - m : ℕ) : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 a := by
      rw [adjoint_weight_one_eq_sum]
      simp only [Pi.one_apply, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (((r - m) * (exists_ring_maps_with_nilpotent_images p a k - p ^ m * c) : ℕ) : ℝ) ≤ ((r - m : ℕ) : ℝ) * exists_ring_maps_with_nilpotent_images p a k := by
        exact_mod_cast Nat.mul_le_mul_left (r - m) (Nat.sub_le _ _)
      calc (((r - m) * (exists_ring_maps_with_nilpotent_images p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)
          ≤ ((r - m : ℕ) : ℝ) * exists_ring_maps_with_nilpotent_images p a k * p / (p : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp.le) (by positivity)
        _ = ((r - m : ℕ) : ℝ) * ((exists_ring_maps_with_nilpotent_images p a k : ℝ) * p / (p : ℝ) ^ (m + 1)) := by ring
    have hr : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub h_loc_16964
    have h5 : ((r : ℝ) + 1) * finrank_adjoin_le_card_of_galois_labels p 1 a ≤ ((r : ℝ) + 1) * γ :=
        mul_le_mul_of_nonneg_left exists_weighted_homogeneous_monic_relation (by positivity)
    refine mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hmem b hb).trans ?_
    rw [hr] at hsum
    have hm1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm1]
    nlinarith [hsum, h5, has_matrix_derivative_at_ratio]
  · have hmono : ∀ a : Mat_100 fun _ : Fin N => m + 1,
        (monomial a (Q.coeff a) : Pol_101 K fun _ : Fin N => m + 1) =
        Q.coeff a • monomial a 1 := fun a => by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmono, map_smul, mul_smul_comm, universal_coordinate_family p hS h_loc_16964 u W a, ← mul_assoc,
        ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X (u k)) =
        (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ p ^ m from by
      rw [disjoint_average_norm_dist_bounds, aeval_X, Nat.add_sub_cancel], ← pow_mul, ← pow_add]
    congr 1
    have hle := Nat.mul_le_mul_left (r - m) (support_weight_lower_bound_2 p k (one_sub_commutes_ad k) ha)
    rw [mul_tsub, show p ^ m * ((r - m) * c) = (r - m) * (p ^ m * c) by ring, Nat.add_sub_of_le hle]

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
