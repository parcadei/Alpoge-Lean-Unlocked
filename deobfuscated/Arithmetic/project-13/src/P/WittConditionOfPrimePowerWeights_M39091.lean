import P.ExistsNonzeroIntegerSpecialization_M38878
import Q.ArithmeticAction_M31110

section

open scoped BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem relation_weight_bound {σ : Type} (c : σ → ℕ) (a : Mat_100 (fun _ : σ => n)) :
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

theorem mem_weight_filtration_of_graded_bound {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : Pol_101 K (fun _ : σ => n)}
    (h : Q ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ weight_filtration_1 p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
  rw [MultivariatePolynomial_2.weight_int_cast] at h1
  have h2 : ((Finsupp.weight (fun v : RelationTerm (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) :
      ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), relation_weight_bound]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem weight_add_mul_1 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring

theorem weight_zero_function {σ : Type} (a : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]

theorem weight_indicator_eq_apply {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp

variable {ι φ : Type} {s : ℕ}

def auxiliary_variable_weight : augmented_variable_index ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

theorem augmented_witt_coefficient_condition_1 (u : RelationTerm (fun _ : augmented_variable_index ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    MultivariatePolynomial_2.witt_coefficient_condition (p := p) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 0 m (c : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n))) :=
        fun j _ => by
  have e : (c : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
      ← map_intCast (C : K →+* Pol_101 K (fun _ : augmented_variable_index ι φ s => n))]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 u _

theorem universal_support_polynomial_filtration (u : RelationTerm (fun _ : augmented_variable_index ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) γ m (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with hj
  · exact MultivariatePolynomial_2.monotone_weight_filtration u (h j hj) (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration u _)
  · exact zero_mem _

theorem augmented_witt_filtration_eval (u : RelationTerm (fun _ : augmented_variable_index ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(aeval_sum_eq_zero_iff, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) γ m (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [augmented_witt_vector, WittVector.coeff_mk]
  split_ifs with hj
  · exact MultivariatePolynomial_2.monotone_weight_filtration u (h j hj) (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration u _)
  · exact zero_mem _

theorem augmented_witt_vector_mem_filtration (u : RelationTerm (fun _ : augmented_variable_index ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (transfer_of_algebraic_independent_images m : ℕ)
    (hν : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) γ m (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) (((n : ℤ) - 1) * γ) m (augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p K n transfer_of_algebraic_independent_images) := by
  unfold augmented_witt_coordinate
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((augmented_witt_coefficient_condition_1 u m _).mul (hν.pow i)).ideal_morphism_transport (zero_add _)).mono (MultivariatePolynomial_2.monotone_weight_filtration u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem augmented_support_bound (u : RelationTerm (fun _ : augmented_variable_index ι φ s => n) → ℤ) (h_arg_14222 : ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (l : ι)
    (transfer_of_algebraic_independent_images j : ℕ) (hx : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) h_arg_14222 j (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l)))
    (hν : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) γ j (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) :
    (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l) * augmented_witt_coordinate p K n transfer_of_algebraic_independent_images).coeff j ∈
      (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F ((h_arg_14222 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (augmented_witt_vector_mem_filtration u hγ transfer_of_algebraic_independent_images j hν)) j le_rfl

theorem augmented_variable_hom_auxiliary (k : ℕ) (τ : ι → ℝ) :
    augmented_variable_hom (s := s) (φ := φ) p K n k τ = aeval fun v : RelationTerm (fun _ : ι => n) =>
      (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl v.1.1) * augmented_witt_coordinate p K n (exists_integral_lift_of_integer n k τ v.1.1)).coeff
          v.1.2 := rfl

theorem augmented_variable_hom_coordinate (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    augmented_variable_hom (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : RelationTerm (fun _ : ι => n))) =
      (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l) * augmented_witt_coordinate p K n (exists_integral_lift_of_integer n k τ l)).coeff j :=
  aeval_X _ _

theorem augmented_coordinate_product_bound (k : ℕ) (τ : ι → ℝ) (u : RelationTerm (fun _ : augmented_variable_index ι φ s => n) → ℤ)
    (G : RelationTerm (fun _ : ι => n) → ℤ)
    (hG : ∀ v : RelationTerm (fun _ : ι => n), (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl v.1.1) *
      augmented_witt_coordinate p K n (exists_integral_lift_of_integer n k τ v.1.1)).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (G v))
    (a : Mat_100 (fun _ : ι => n)) (c : K) :
    augmented_variable_hom (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (Finsupp.weight G a) := by
  rw [augmented_variable_hom_auxiliary]
  have hC : ∀ c : K, algebraMap K (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) c ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F 0 :=
      fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact MultivariatePolynomial_2.constant_mem_weight_zero_2 u c
  exact MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) (MultivariatePolynomial_2.monotone_weight_filtration u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem weighted_augmented_polynomial_bound (k : ℕ) (τ : ι → ℝ) (u : RelationTerm (fun _ : augmented_variable_index ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(aeval_sum_eq_zero_iff, j), hj.2⟩ ≤ 0) (P : Pol_101 K (fun _ : ι => n)) :
    augmented_variable_hom (s := s) (φ := φ) p K n k τ P ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : RelationTerm (fun _ : ι => n), (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl v.1.1) *
      augmented_witt_coordinate p K n (exists_integral_lift_of_integer n k τ v.1.1)).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F ((fun _ => 0) v) := fun v =>
    MultivariatePolynomial_2.monotone_weight_filtration u (le_of_eq (by simp))
      (augmented_support_bound u 0 le_rfl v.1.1 _ v.1.2
        (universal_support_polynomial_filtration u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (augmented_witt_filtration_eval u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := augmented_coordinate_product_bound k τ u _ hG a (P.coeff a)
  rwa [weight_zero_function] at h

theorem augmented_variable_hom_monomial (k : ℕ) (τ : ι → ℝ) (bounded_weighted_family_estimate : augmented_variable_index ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, bounded_weighted_family_estimate (Sum.inl l) ≤ c l) (hg : bounded_weighted_family_estimate aeval_sum_eq_zero_iff ≤ g) (a : Mat_100 (fun _ : ι => n)) (c₀ : K) :
    augmented_variable_hom (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ weight_filtration_1 p _ K (fun l => (bounded_weighted_family_estimate l : ℝ))
      (finrank_adjoin_le_card_of_galois_labels p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * finrank_adjoin_le_card_of_galois_labels p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : RelationTerm (fun _ : augmented_variable_index ι φ s => n) → ℤ := fun v => ((bounded_weighted_family_estimate v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : RelationTerm (fun _ : ι => n), (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl v.1.1) *
      augmented_witt_coordinate p K n (exists_integral_lift_of_integer n k τ v.1.1)).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F
        ((fun v : RelationTerm (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    MultivariatePolynomial_2.monotone_weight_filtration u (le_of_eq (by push_cast; ring))
      (augmented_support_bound u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (universal_support_polynomial_filtration u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (augmented_witt_filtration_eval u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := mem_weight_filtration_of_graded_bound bounded_weighted_family_estimate (augmented_coordinate_product_bound k τ u _ hG a c₀)
  rw [weight_add_mul_1, MultivariatePolynomial_2.weight_int_cast, MultivariatePolynomial_2.weight_int_cast] at h
  refine mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 h b hb).trans (le_of_eq ?_)
  have phase_pair_condition := relation_weight_bound (p := p) c a
  have period_growth_condition_1 := relation_weight_bound (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -phase_pair_condition - ((n : ℝ) - 1) * period_growth_condition_1

theorem augmented_witt_coordinate_coeff (hn : 0 < n) (transfer_of_algebraic_independent_images : ℕ) :
    (augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p K n transfer_of_algebraic_independent_images).coeff 0 = 1 := by
  let c₀ : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) →+* Pol_101 K (fun _ : augmented_variable_index ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (augmented_witt_vector p K n) = 0 := by simp [c₀, augmented_witt_vector]
  have e : (augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p K n transfer_of_algebraic_independent_images).coeff 0 = c₀ (augmented_witt_coordinate p K n transfer_of_algebraic_independent_images) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, augmented_witt_coordinate, map_sum, Finset.sum_range_succ']
  simp [hν]

theorem witt_variable_coeff_zero {σ : Type} (hn : 0 < n) (l : σ) :
    (exists_universal_support_polynomial p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : RelationTerm (fun _ : σ => n)) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  exact dif_pos hn

theorem augmented_variable_hom_initial_coeff (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (augmented_variable_hom (s := s) (φ := φ) p K n k τ).comp (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K) =
      (disjoint_average_norm_dist_bounds p (fun _ : augmented_variable_index ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : augmented_variable_hom (s := s) (φ := φ) p K n k τ ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0) =
      (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (witt_variable_coeff_zero hn l)).trans (augmented_variable_hom_coordinate k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, augmented_witt_coordinate_coeff hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow, e]

end

open Classical in
theorem polynomial_presentation_2 : mv_polynomial_presentation_condition := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := weighted_augmented_polynomial_bound (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = adjoint_relation_of_comparison n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h b hb
    rw [weight_indicator_eq_apply] at h1
    show b (adjoint_relation_of_comparison n hn) = 0
    omega
  ·
    have h := weighted_augmented_polynomial_bound (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((auxiliary_variable_weight (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
          (fun l j hj => by simp [auxiliary_variable_weight])
      (fun j hj => by simp [auxiliary_variable_weight, aeval_sum_eq_zero_iff]) P
    have h' := mem_weight_filtration_of_graded_bound auxiliary_variable_weight h
    have hω : ∀ l, algebraic_independent_rat (ι := ι) (φ := φ) (s := s) l ≤ (auxiliary_variable_weight l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [algebraic_independent_rat, auxiliary_variable_weight]
    refine mem_iff_support_weight_le.2 fun b hb => (adjoint_bound_mono hω b).trans
        ((mem_iff_support_weight_le.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, augmented_weights (ι := ι) (φ := φ) (s := s) n k τ l ≤ (augmented_exponent n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [augmented_weights, augmented_exponent]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : augmented_variable_hom (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weight_filtration_1 p _ K
        (fun l => (augmented_exponent n k τ l : ℝ))
        (finrank_adjoin_le_card_of_galois_labels p (fun l => (exists_integral_lift_of_integer n k τ l : ℝ)) a + ((n : ℝ) - 1) * finrank_adjoin_le_card_of_galois_labels p 1 a) := by
      have := augmented_variable_hom_monomial (s := s) (φ := φ) (p := p) (K := K) k τ (augmented_exponent n k τ)
          (exists_integral_lift_of_integer n k τ) 1
        (fun l => le_rfl) (by simp [augmented_exponent, aeval_sum_eq_zero_iff]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine mem_iff_support_weight_le.2 fun b hb => (adjoint_bound_mono hω b).trans ((mem_iff_support_weight_le.1 h b hb).trans ?_)
    exact add_le_add (mem_iff_support_weight_le.1 he a ha) (mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : augmented_variable_hom (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weight_filtration_1 p _ K 1
        (finrank_adjoin_le_card_of_galois_labels p 1 a + ((n : ℝ) - 1) * finrank_adjoin_le_card_of_galois_labels p 1 a) := by
      have := augmented_variable_hom_monomial (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1)
          (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 h b hb).trans ?_
    calc finrank_adjoin_le_card_of_galois_labels p 1 a + ((n : ℝ) - 1) * finrank_adjoin_le_card_of_galois_labels p 1 a = n * finrank_adjoin_le_card_of_galois_labels p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (augmented_variable_hom_initial_coeff hn k τ) _

end w_arith.E.finsupp_integer_weight_compatibility

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace PolynomialSubstitution_22

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def augmented_relation_term_weight (v : RelationTerm (fun _ : augmented_variable_index ι φ s => n)) : ℤ := ((augmented_exponent n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def augmented_atlas_filtration : MultivariatePolynomial_2.Mri_100 (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
      (augmented_relation_term_weight (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : Pol_101 K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem relation_weight_eq_monomial_index (a : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) :
    Finsupp.weight (augmented_relation_term_weight p n k τ) a = (weighted_monomial_index p n k τ a : ℤ) := by
  rw [weighted_monomial_index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [augmented_relation_term_weight]

theorem weighted_membership_of_augmented_filtration {F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} {N : ℕ}
    (h : F ∈ (augmented_atlas_filtration p K n k τ).F N) : F ∈ weighted_polynomial_submodule p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [weighted_polynomial_submodule, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [relation_weight_eq_monomial_index] at h'
  exact_mod_cast h'

theorem witt_condition_of_prime_power_weights (l : augmented_variable_index ι φ s) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (augmented_atlas_filtration p K n k τ) (augmented_exponent n k τ l) m (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K l) := by
  intro j _
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (augmented_relation_term_weight p n k τ) (⟨(l, j), h⟩ : RelationTerm (fun _ : augmented_variable_index ι φ s =>
      n)) using 1
    simp [augmented_relation_term_weight]
  · exact zero_mem _

theorem augmented_weight_bound (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E) :
    Finsupp.weight (augmented_exponent (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (aeval_sum_eq_zero_iff : augmented_variable_index ι φ s)
          (E - Finsupp.weight (exists_integral_lift_of_integer n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
        Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • exists_integral_lift_of_integer n k τ l) + (E - Finsupp.weight (exists_integral_lift_of_integer n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem augmented_exponent_sum_eq_weight (S : augmented_variable_index ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (augmented_exponent n k τ v : ℤ) = (Finsupp.weight (augmented_exponent n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}

theorem witt_coefficient_condition_prod_pow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, MultivariatePolynomial_2.witt_coefficient_condition Φ (γ v) m (f v)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | insert v t wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end PolynomialSubstitution_22

end w_arith.E.finsupp_integer_weight_compatibility

end

end
