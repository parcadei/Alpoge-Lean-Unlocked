import P.AtlasEndomorphism_M69338
import Q.ArithmeticAction_M31110

open scoped BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem relation_weight_bound {σ : Type} (c : σ → ℕ) (a : Mat_100 (fun _ : σ => n)) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : RelationTerm (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb =>
    simp only [finrank_adjoin_le_card_of_galois_labels, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, exists_monic_division_degree_bound, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

private theorem mem_weight_filtration_of_graded_bound {σ : Type} (c : σ → ℕ) {x : ℤ}
    {Q : Pol_101 K (fun _ : σ => n)}
    (h : Q ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ weight_filtration_1 p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
  rw [MultivariatePolynomial_2.weight_int_cast] at h1
  have h2 : ((Finsupp.weight (fun v : RelationTerm (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ)
      ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), relation_weight_bound]
  exact mul_le_mul_of_nonneg_right h2 hp.le

private theorem weight_add_mul_1 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    mul_left_comm]

private theorem weight_single_eq_apply {σ : Type} (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (Finsupp.single w (1 : ℤ)) a = a w := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h <;> simp_all

variable {ι φ : Type} {s : ℕ}

private def tower_terminal_weight : tower_index ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

private theorem augmented_witt_coefficient_condition_1 (u : RelationTerm (fun _ : tower_index ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    MultivariatePolynomial_2.witt_coefficient_condition (p := p) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 0 m
      (c : WittVector p (Pol_101 K (fun _ : tower_index ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (Pol_101 K (fun _ : tower_index ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
    ← map_intCast (C : K →+* Pol_101 K (fun _ : tower_index ι φ s => n))]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 u _

omit [Fact p.Prime] in
private theorem universal_support_polynomial_filtration (u : RelationTerm (fun _ : tower_index ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) γ m (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K (Sum.inl l)) :=
  fun j _ => by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with hj
  · exact MultivariatePolynomial_2.monotone_weight_filtration u (h j hj) (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration u _)
  · exact zero_mem _

omit [Fact p.Prime] in
private theorem weighted_witt_polynomial_condition (u : RelationTerm (fun _ : tower_index ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(distinguished_tower_index, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) γ m (tower_witt_vector (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [tower_witt_vector, WittVector.coeff_mk]
  split_ifs with hj
  · exact MultivariatePolynomial_2.monotone_weight_filtration u (h j hj) (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration u _)
  · exact zero_mem _

private theorem weighted_polynomial_coefficient (u : RelationTerm (fun _ : tower_index ι φ s => n) → ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (m j : ℕ)
    (hν : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) γ j (tower_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) (((n : ℤ) - 1) * γ) j
      (tower_witt_polynomial (ι := ι) (φ := φ) (s := s) p K n m) := by
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((augmented_witt_coefficient_condition_1 u j _).mul (hν.pow i)).ideal_morphism_transport (zero_add _)).mono (MultivariatePolynomial_2.monotone_weight_filtration u)
    (mul_le_mul_of_nonneg_right hi' hγ)

private theorem tower_relation_support_bound
    (u : RelationTerm (fun _ : tower_index ι φ s => n) → ℤ) (h_arg_14222 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι) (m j : ℕ)
    (hx : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) h_arg_14222 j (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K (Sum.inl l)))
    (hν : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) γ j (tower_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) :
    (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K (Sum.inl l) * tower_witt_polynomial p K n m).coeff j ∈
      (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F ((h_arg_14222 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (weighted_polynomial_coefficient u hγ m j hν)) j le_rfl

private theorem tower_relation_product_bound (k : ℕ) (τ : ι → ℝ)
    (u : RelationTerm (fun _ : tower_index ι φ s => n) → ℤ) (G : RelationTerm (fun _ : ι => n) → ℤ)
    (hG : ∀ v : RelationTerm (fun _ : ι => n), (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K (Sum.inl v.1.1) *
      tower_witt_polynomial p K n (weighted_coordinate_degree n k τ v.1.1)).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (G v))
    (a : Mat_100 (fun _ : ι => n)) (c : K) :
    specialize_option_vars (s := s) (φ := φ) p K n k τ (monomial a c) ∈
      (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (Finsupp.weight G a) := by
  have hC : ∀ c : K, algebraMap K (Pol_101 K (fun _ : tower_index ι φ s => n)) c ∈
      (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact MultivariatePolynomial_2.constant_mem_weight_zero_2 u c
  exact MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) (MultivariatePolynomial_2.monotone_weight_filtration u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

private theorem tower_weight_nonpositive_estimate (k : ℕ) (τ : ι → ℝ)
    (u : RelationTerm (fun _ : tower_index ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(distinguished_tower_index, j), hj.2⟩ ≤ 0) (P : Pol_101 K (fun _ : ι => n)) :
    specialize_option_vars (s := s) (φ := φ) p K n k τ P ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h := tower_relation_product_bound (p := p) (K := K) k τ u (fun _ => 0) (fun v =>
    MultivariatePolynomial_2.monotone_weight_filtration u (le_of_eq (by simp))
      (tower_relation_support_bound u 0 le_rfl v.1.1 _ v.1.2
        (universal_support_polynomial_filtration u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (weighted_witt_polynomial_condition u 0 (fun j hj => (hν j hj).trans (by simp)) _))) a (P.coeff a)
  rwa [show Finsupp.weight (fun _ : RelationTerm (fun _ : ι => n) => (0 : ℤ)) a = 0 by
    simp [Finsupp.weight_apply]] at h

private theorem specialize_adjoint_span (k : ℕ) (τ : ι → ℝ) (bounded_weighted_family_estimate : tower_index ι φ s → ℕ)
    (c : ι → ℕ) (g : ℕ) (hc : ∀ l, bounded_weighted_family_estimate (Sum.inl l) ≤ c l) (hg : bounded_weighted_family_estimate distinguished_tower_index ≤ g)
    (a : Mat_100 (fun _ : ι => n)) (c₀ : K) :
    specialize_option_vars (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ weight_filtration_1 p _ K (fun l => (bounded_weighted_family_estimate l : ℝ))
      (finrank_adjoin_le_card_of_galois_labels p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * finrank_adjoin_le_card_of_galois_labels p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : RelationTerm (fun _ : tower_index ι φ s => n) → ℤ := fun v => ((bounded_weighted_family_estimate v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
    with hu
  have hG : ∀ v : RelationTerm (fun _ : ι => n),
      (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K (Sum.inl v.1.1) *
        tower_witt_polynomial p K n (weighted_coordinate_degree n k τ v.1.1)).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F
        (((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) + ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) := fun v =>
    MultivariatePolynomial_2.monotone_weight_filtration u (le_of_eq (by push_cast; ring))
      (tower_relation_support_bound u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (universal_support_polynomial_filtration u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (weighted_witt_polynomial_condition u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := mem_weight_filtration_of_graded_bound bounded_weighted_family_estimate (tower_relation_product_bound k τ u _ hG a c₀)
  rw [weight_add_mul_1, MultivariatePolynomial_2.weight_int_cast, MultivariatePolynomial_2.weight_int_cast] at h
  refine mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 h b hb).trans (le_of_eq ?_)
  have phase_pair_condition := relation_weight_bound (p := p) c a
  have period_growth_condition_1 := relation_weight_bound (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -phase_pair_condition - ((n : ℝ) - 1) * period_growth_condition_1

private theorem level_indices_of_pos (hn : 0 < n) (m : ℕ) :
    (tower_witt_polynomial (ι := ι) (φ := φ) (s := s) p K n m).coeff 0 = 1 := by
  have hν : WittVector.constantCoeff (tower_witt_vector (ι := ι) (φ := φ) (s := s) p K n) = 0 := by
    simp [tower_witt_vector]
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [← WittVector.constantCoeff_apply, tower_witt_polynomial, map_sum, Finset.sum_range_succ']
  simp [-WittVector.constantCoeff_apply, hν]

private theorem specialize_weight_variables (k : ℕ) (τ : ι → ℝ) :
    (specialize_option_vars (s := s) (φ := φ) p K n k τ).comp (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K) =
      (disjoint_average_norm_dist_bounds p (fun _ : tower_index ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : specialize_option_vars (s := s) (φ := φ) p K n k τ ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0) =
      (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K (Sum.inl l)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ (σ : Type) (l : σ), (exists_universal_support_polynomial p (fun _ : σ => 0) K l).coeff 0 = 0 := by
        simp [exists_universal_support_polynomial]
      rw [h0, h0, map_zero]
    · calc specialize_option_vars (s := s) (φ := φ) p K n k τ ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0)
          _ = specialize_option_vars (s := s) (φ := φ) p K n k τ (X ⟨(l, 0), hn⟩) := by
            rw [show (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 = X ⟨(l, 0), hn⟩ by simp [exists_universal_support_polynomial, hn]]
          _ = (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K (Sum.inl l) *
              tower_witt_polynomial p K n (weighted_coordinate_degree n k τ l)).coeff 0 := by
            exact aeval_X _ _
          _ = _ := by rw [WittVector.mul_coeff_zero, level_indices_of_pos hn, mul_one]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow, e]

end

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (k : ℕ)
  (τ : ι → ℝ)

theorem specialize_option_vars_atlas (hn : 0 < n) (P : Pol_101 K (fun _ : ι => n)) :
    specialize_option_vars (s := s) (φ := φ) p K n k τ P ∈
      restrictSupport K {a | a (uniform_relation_term n hn) = 0} := by
  have h := tower_weight_nonpositive_estimate (s := s) (φ := φ) (p := p) (K := K) k τ
    (Finsupp.single (uniform_relation_term n hn) 1)
    (fun l j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : RelationTerm (fun _ : tower_index ι φ s => n) => v.1.1) h) Sum.inl_ne_inr).le)
    (fun j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : RelationTerm (fun _ : tower_index ι φ s => n) => v.1.2) h) hj.1.ne').le) P
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h b hb
  rw [weight_single_eq_apply] at h1
  change b (uniform_relation_term n hn) = 0
  omega

theorem specialize_atlas_variables (P : Pol_101 K (fun _ : ι => n)) :
    specialize_option_vars (s := s) (φ := φ) p K n k τ P ∈ weight_filtration_1 p _ K tower_last_indicator 0 := by
  have h := mem_weight_filtration_of_graded_bound (p := p) tower_terminal_weight
    (tower_weight_nonpositive_estimate (s := s) (φ := φ) (p := p) (K := K) k τ _
      (fun l j hj => by simp [tower_terminal_weight])
      (fun j hj => by simp [tower_terminal_weight, distinguished_tower_index]) P)
  have hω : ∀ l, tower_last_indicator (ι := ι) (φ := φ) (s := s) l ≤ (tower_terminal_weight l : ℝ) := by
    rintro (l | _ | _) <;> simp [tower_last_indicator, tower_terminal_weight]
  exact mem_iff_support_weight_le.2 fun b hb => (adjoint_bound_mono hω b).trans ((mem_iff_support_weight_le.1 h b hb).trans (by simp))

theorem specialize_option_vars_filtration {P : Pol_101 K (fun _ : ι => n)} {d e : ℝ} (hn : 0 < n)
    (hd : P ∈ weight_filtration_1 p _ K 1 d) (he : P ∈ weight_filtration_1 p _ K (fun l => (weighted_coordinate_degree n k τ l : ℝ)) e) :
    specialize_option_vars (s := s) (φ := φ) p K n k τ P ∈ weight_filtration_1 p _ K (prime_family_weight n k τ) (e + (n - 1) * d) ∧
      specialize_option_vars (s := s) (φ := φ) p K n k τ P ∈ weight_filtration_1 p _ K 1 (n * d) := by
  rw [P.as_sum, map_sum]
  constructor
  · refine sum_mem fun a ha => ?_
    have h := specialize_adjoint_span (s := s) (φ := φ) (p := p) (K := K) k τ
      (extended_weight_3 n k τ) (weighted_coordinate_degree n k τ) 1 (fun l => le_rfl)
      (by simp [extended_weight_3, distinguished_tower_index]) a (P.coeff a)
    rw [Nat.cast_one] at h
    have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hn)
    have hω : ∀ l, prime_family_weight (ι := ι) (φ := φ) (s := s) n k τ l ≤
        (extended_weight_3 n k τ l : ℝ) := by
      rintro (l | _ | _) <;> simp [prime_family_weight, extended_weight_3]
    refine mem_iff_support_weight_le.2 fun b hb => (adjoint_bound_mono hω b).trans ((mem_iff_support_weight_le.1 h b hb).trans ?_)
    exact add_le_add (mem_iff_support_weight_le.1 he a ha) (mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hd a ha) hn1)
  · refine sum_mem fun a ha => ?_
    have h := specialize_adjoint_span (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun _ => 1) (fun _ => 1) 1 (fun l => le_rfl) le_rfl a (P.coeff a)
    rw [Nat.cast_one] at h
    refine mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 h b hb).trans ?_
    calc finrank_adjoin_le_card_of_galois_labels p 1 a + ((n : ℝ) - 1) * finrank_adjoin_le_card_of_galois_labels p 1 a = n * finrank_adjoin_le_card_of_galois_labels p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hd a ha) n.cast_nonneg

theorem specialize_integer_polynomial (U : MvPolynomial ι ℤ) :
    specialize_option_vars (s := s) (φ := φ) p K n k τ (disjoint_average_norm_dist_bounds p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
      disjoint_average_norm_dist_bounds p _ K (MvPolynomial.map (Int.castRingHom K)
        (rename (Sum.inl : ι → tower_index ι φ s) U)) := by
  rw [map_rename]
  exact AlgHom.congr_fun (specialize_weight_variables k τ) _

end

end ExplicitBounds_1.polynomial_lifting_property
