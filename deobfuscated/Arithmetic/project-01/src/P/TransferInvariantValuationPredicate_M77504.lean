import P.ExistsUniformAdjointResidualBound_M47487

noncomputable section

open Polynomial Complex

namespace ProjectiveVarieties_1.centralizes_rational_vector.bounded_integral_relation_of_rational

section alg
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem aeval_intertwines {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on with
  | C a => simp only [aeval_C]; exact Algebra.commutes a X
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial m a hm =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval T), aeval_X, aeval_X, mul_assoc, h, ← mul_assoc, hm, mul_assoc]

theorem mat_110 {x y : A} (h : x + x = y + y) : x = y := by
  have h2 : (2 : ℂ) • x = (2 : ℂ) • y := by rw [two_smul, two_smul, h]
  have := congrArg (fun z => (2 : ℂ)⁻¹ • z) h2
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using this

theorem analytic_order_add_involution {m : ℕ} {T t : A} (hT : analytic_order_condition m T) (ht : t * t = 1) (hc : Commute T t) : analytic_order_condition (m + 1) (T + t) := by
  unfold analytic_order_condition at hT ⊢
  have e1 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (prime_ideal_extension_step (m + 1))).comp (X + 1) =
      Lagrange.nodal (Finset.range (m + 1)) (prime_ideal_extension_step m) * (X - C (prime_ideal_extension_step m (m + 1))) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, ← Finset.prod_range_succ (fun i => X - C (prime_ideal_extension_step m i)), Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    have : prime_ideal_extension_step (m + 1) j = prime_ideal_extension_step m j + 1 := by simp only [prime_ideal_extension_step]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_add, map_one]
    ring
  have e2 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (prime_ideal_extension_step (m + 1))).comp (X - 1) =
      Lagrange.nodal (Finset.range (m + 1)) (prime_ideal_extension_step m) * (X - C (prime_ideal_extension_step (m + 1) 0)).comp (X - 1) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_range_succ', mul_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have : prime_ideal_extension_step (m + 1) (j + 1) = prime_ideal_extension_step m j - 1 := by simp only [prime_ideal_extension_step]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_sub, map_one]
    ring
  have f1 := congrArg (aeval T) e1
  have f2 := congrArg (aeval T) e2
  rw [aeval_comp, map_mul, hT, zero_mul] at f1 f2
  simp only [map_add, map_sub, aeval_X, map_one] at f1 f2
  have g1 : (T + t) * (1 + t) = (1 + t) * (T + 1) := by
    linear_combination (norm := noncomm_ring) ht + hc.eq
  have g2 : (T + t) * (1 - t) = (1 - t) * (T - 1) := by
    linear_combination (norm := noncomm_ring) - ht - hc.eq
  have shifted_commutator_sandwich_eq_zero := aeval_intertwines g1 (Lagrange.nodal (Finset.range (m + 1 + 1)) (prime_ideal_extension_step (m + 1)))
  have mul_106 := aeval_intertwines g2 (Lagrange.nodal (Finset.range (m + 1 + 1)) (prime_ideal_extension_step (m + 1)))
  rw [f1, mul_zero] at shifted_commutator_sandwich_eq_zero
  rw [f2, mul_zero] at mul_106
  apply mat_110
  linear_combination (norm := noncomm_ring) shifted_commutator_sandwich_eq_zero + mul_106

theorem analytic_order_sum {ι : Type} (t : ι → A) (ht : ∀ j, t j * t j = 1) (hc : ∀ j k, j ≠ k → Commute (t j) (t k)) (s : Finset ι) :
    analytic_order_condition s.card (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analytic_order_condition, Lagrange.nodal_eq, prime_ideal_extension_step]
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm (t i)]
    exact analytic_order_add_involution ih (ht i) (Commute.sum_left _ _ _ fun j hj => hc j i fun e => hi (e ▸ hj))

theorem commutator_of_anticommutators (p q y : A) (α β : ℂ) (h1 : y * p + p * y = α • 1) (h2 : y * q + q * y = β • 1) :
    (p * q - 1) * y - y * (p * q - 1) = β • p - α • q := by
  have e1 : (y * p + p * y) * q = α • q := by rw [h1, smul_mul_assoc, one_mul]
  have e2 : p * (y * q + q * y) = β • p := by rw [h2, mul_smul_comm, mul_one]
  rw [← e1, ← e2]
  noncomm_ring

theorem anticommutator_smul_add {x₁ x₂ y₁ y₂ : A} (h_loc_5274 : x₁ * y₁ + y₁ * x₁ = 0) (h12 : x₁ * y₂ + y₂ * x₁ = 0) (h21 : x₂ * y₁ + y₁ * x₂ = 0)
    (h_loc_5346 : x₂ * y₂ + y₂ * x₂ = 0) (r s s' : ℂ) :
    (r • (x₁ + s • x₂)) * (r • (y₁ + s' • y₂)) + (r • (y₁ + s' • y₂)) * (r • (x₁ + s • x₂)) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  linear_combination (norm := module) (r * r) • h_loc_5274 + (r * r * s') • h12 + (r * r * s) • h21 + (r * r * s * s') • h_loc_5346

def det_linear_evaluations_eq_det_mul_det {n : ℕ} (j k : Fin n) : ℂ := if j = k then 1 else 0

theorem coordinate_derivative_symm {n : ℕ} (j k : Fin n) : det_linear_evaluations_eq_det_mul_det j k = det_linear_evaluations_eq_det_mul_det k j := by simp only [det_linear_evaluations_eq_det_mul_det, eq_comm]

structure PairedAnticommutationRelations {n : ℕ} (a b a' b' : Fin n → A) : Prop where
  directional_valuation_bounds : ∀ j k, a j * a k + a k * a j = 0
  norm_bound_operator_action : ∀ j k, a j * b k + b k * a j = 0
  map_polynomial_family_comp : ∀ j k, b j * b k + b k * b j = 0
  pairwise_anticommute : ∀ j k, a' j * a' k + a' k * a' j = 0
  mixed_anticommute_1 : ∀ j k, a' j * b' k + b' k * a' j = 0
  b_prime_anticommute : ∀ j k, b' j * b' k + b' k * b' j = 0
  aa' : ∀ j k, a j * a' k + a' k * a j = det_linear_evaluations_eq_det_mul_det j k • 1
  adjoint_mul_initial_eq_zero : ∀ j k, a j * b' k + b' k * a j = 0
  mixed_anticommute : ∀ j k, b j * a' k + a' k * b j = 0
  mixed_anticommutator : ∀ j k, b j * b' k + b' k * b j = det_linear_evaluations_eq_det_mul_det j k • 1

variable {n : ℕ} {a b a' b' : Fin n → A}

theorem PairedAnticommutationRelations.mixed_generators_anticommute (h : PairedAnticommutationRelations a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a k - b' k) + (a k - b' k) * (a j + s • b' j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.directional_valuation_bounds j k - h.adjoint_mul_initial_eq_zero j k + s • h.adjoint_mul_initial_eq_zero k j - s • h.b_prime_anticommute j k

theorem PairedAnticommutationRelations.deformed_anticommutator (h : PairedAnticommutationRelations a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a' k - b k) + (a' k - b k) * (a j + s • b' j) = ((1 - s) * det_linear_evaluations_eq_det_mul_det j k) • 1 := by
  have e := h.mixed_anticommutator k j
  rw [coordinate_derivative_symm] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aa' j k - h.norm_bound_operator_action j k + s • h.mixed_anticommute_1 k j - s • e

theorem PairedAnticommutationRelations.mixed_anticommutator_eq_scaled_delta (h : PairedAnticommutationRelations a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a k - b' k) + (a k - b' k) * (a' j + s • b j) = ((1 - s) * det_linear_evaluations_eq_det_mul_det j k) • 1 := by
  have e := h.aa' k j
  rw [coordinate_derivative_symm] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) e - h.mixed_anticommute_1 j k + s • h.norm_bound_operator_action k j - s • h.mixed_anticommutator j k

theorem PairedAnticommutationRelations.paired_anticommutator_eq_zero (h : PairedAnticommutationRelations a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a' k - b k) + (a' k - b k) * (a' j + s • b j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.pairwise_anticommute j k - h.mixed_anticommute k j + s • h.mixed_anticommute j k - s • h.map_polynomial_family_comp j k

def hom_200 (a b a' b' : Fin n → A) (k : Fin n) : A := (a k - b' k) * (a' k - b k) - 1

theorem PairedAnticommutationRelations.exists_nonarchimedean_product_approximation (h : PairedAnticommutationRelations a b a' b') (s : ℂ) (j k : Fin n) :
    hom_200 a b a' b' k * (a j + s • b' j) - (a j + s • b' j) * hom_200 a b a' b' k = ((1 - s) * det_linear_evaluations_eq_det_mul_det j k) • (a k - b' k) := by
  rw [hom_200, commutator_of_anticommutators _ _ _ _ _ (h.mixed_generators_anticommute s j k) (h.deformed_anticommutator s j k), zero_smul, sub_zero]

theorem PairedAnticommutationRelations.lie_projection_bound_mono (h : PairedAnticommutationRelations a b a' b') (s : ℂ) (j k : Fin n) :
    hom_200 a b a' b' k * (a' j + s • b j) - (a' j + s • b j) * hom_200 a b a' b' k = -(((1 - s) * det_linear_evaluations_eq_det_mul_det j k) • (a' k - b k)) := by
  rw [hom_200, commutator_of_anticommutators _ _ _ _ _ (h.mixed_anticommutator_eq_scaled_delta s j k) (h.paired_anticommutator_eq_zero s j k), zero_smul, zero_sub]

theorem PairedAnticommutationRelations.lie_congruence_specialization (h : PairedAnticommutationRelations a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, hom_200 a b a' b' k) * (a j + s • b' j) - (a j + s • b' j) * ∑ k, hom_200 a b a' b' k = (1 - s) • (a j - b' j) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.exists_nonarchimedean_product_approximation s j k]
  simp [det_linear_evaluations_eq_det_mul_det]

theorem PairedAnticommutationRelations.SelfAdjointLieProjection (h : PairedAnticommutationRelations a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, hom_200 a b a' b' k) * (a' j + s • b j) - (a' j + s • b j) * ∑ k, hom_200 a b a' b' k = -((1 - s) • (a' j - b j)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.lie_projection_bound_mono s j k]
  simp [det_linear_evaluations_eq_det_mul_det]

theorem PairedAnticommutationRelations.transfer_invariant_valuation_predicate (h : PairedAnticommutationRelations a b a' b') : analytic_order_condition n (∑ k, hom_200 a b a' b' k) := by
  have := analytic_order_sum (hom_200 a b a' b') (fun j => ?_) (fun j k hjk => ?_) Finset.univ
  · simpa only [Finset.card_univ, Fintype.card_fin] using this
  · have e1 := h.mixed_generators_anticommute (-1) j j
    have e2 := h.deformed_anticommutator (-1) j j
    have spe_100 : ((1 - -1) * det_linear_evaluations_eq_det_mul_det j j : ℂ) • (1 : A) = 1 + 1 := by
      rw [det_linear_evaluations_eq_det_mul_det, if_pos rfl, mul_one, sub_neg_eq_add, add_smul, one_smul]
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at e1 e2
    rw [spe_100] at e2
    rw [zero_smul] at e1
    have finite_prime_condition_of_max_valuation_diff : (a j - b' j) * (a j - b' j) = 0 := mat_110 (by rw [e1, add_zero])
    unfold hom_200
    generalize a j - b' j = p at *
    generalize a' j - b j = q at *
    linear_combination (norm := noncomm_ring) p * e2 * q - finite_prime_condition_of_max_valuation_diff * q * q
  · have e1 := h.exists_nonarchimedean_product_approximation (-1) k j
    have e2 := h.lie_projection_bound_mono (-1) k j
    rw [neg_smul, one_smul, ← sub_eq_add_neg, det_linear_evaluations_eq_det_mul_det, if_neg hjk.symm, mul_zero, zero_smul] at e1 e2
    rw [neg_zero] at e2
    have c1 : Commute (hom_200 a b a' b' j) (a k - b' k) := sub_eq_zero.1 e1
    have c2 : Commute (hom_200 a b a' b' j) (a' k - b k) := sub_eq_zero.1 e2
    exact (c1.mul_right c2).sub_right (Commute.one_right _)

theorem PairedAnticommutationRelations.root_weight_of_positive_form (hP : height_data_analytic_differential_condition) (h : PairedAnticommutationRelations a b a' b') (j : Fin n) (σ : A) (hσ : σ = exists_combined_theta_data n (∑ k, hom_200 a b a' b' k)) :
    σ * a j = b' j * σ ∧ σ * b' j = a j * σ ∧ σ * a' j = b j * σ ∧ σ * b j = a' j * σ := by
  obtain ⟨p1, -, projection_eq_of_bracket_eq_zero, -⟩ := hP A n (∑ k, hom_200 a b a' b' k)
  obtain ⟨-, -, -, -, -, -, bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := projection_eq_of_bracket_eq_zero h.transfer_invariant_valuation_predicate
  have e1 := h.lie_congruence_specialization 1 j
  have e2 := h.SelfAdjointLieProjection 1 j
  have spe_100 := h.lie_congruence_specialization (-1) j
  have finite_prime_condition_of_max_valuation_diff := h.SelfAdjointLieProjection (-1) j
  rw [one_smul, sub_self, zero_smul] at e1 e2
  rw [neg_zero] at e2
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_neg_eq_add, one_add_one_eq_two] at spe_100 finite_prime_condition_of_max_valuation_diff
  rw [← neg_smul] at finite_prime_condition_of_max_valuation_diff
  have f1 := (p1 _ _ (sub_eq_zero.1 e1)).2
  have f2 := (p1 _ _ (sub_eq_zero.1 e2)).2
  have map_ring_bifiltration_exp_mul_exp := (definable_formula_exists_arrays _ spe_100).2.2
  have lie_bracket_matrix_intertwine := (bracket_quadratic_form_le _ finite_prime_condition_of_max_valuation_diff).2.2
  rw [← hσ] at f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine
  refine ⟨mat_110 ?_, mat_110 ?_, mat_110 ?_, mat_110 ?_⟩
  · linear_combination (norm := noncomm_ring) f1 + map_ring_bifiltration_exp_mul_exp
  · linear_combination (norm := noncomm_ring) f1 - map_ring_bifiltration_exp_mul_exp
  · linear_combination (norm := noncomm_ring) f2 + lie_bracket_matrix_intertwine
  · linear_combination (norm := noncomm_ring) f2 - lie_bracket_matrix_intertwine

theorem theta_intertwines_lefschetz (hP : height_data_analytic_differential_condition) {L Λ h N : A} (hs : LefschetzTriple L Λ h) (c1 : Commute N L) (c2 : Commute N Λ)
    (hg : analytic_order_condition n (N + I • (L - Λ))) : exists_combined_theta_data n (N + I • (L - Λ)) * Λ = -(L * exists_combined_theta_data n (N + I • (L - Λ))) := by
  obtain ⟨p1, -, projection_eq_of_bracket_eq_zero, -⟩ := hP A n (N + I • (L - Λ))
  obtain ⟨-, -, -, -, -, -, bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := projection_eq_of_bracket_eq_zero hg
  have curve_point_vanishing_of_fiber_hypotheses : Commute N h := hs.lefschetz_commutator ▸ (c1.mul_right c2).sub_right (c2.mul_right c1)
  have r1 := hs.lefschetz_commutator
  have r2 : h * L - L * h = (2 : ℂ) • L := hs.hL
  have add_le_mul_add_div : h * Λ - Λ * h = (-2 : ℂ) • Λ := hs.hΛ
  have hI : (I * I) • (L + Λ) = -(L + Λ) := by rw [I_mul_I, neg_smul, one_smul]
  have e0 : (N + I • (L - Λ)) * (L - Λ) = (L - Λ) * (N + I • (L - Λ)) :=
    ((c1.sub_right c2).add_left ((Commute.refl _).smul_left I)).eq
  have e1 : DifferentialHeightData (N + I • (L - Λ)) (L + Λ + I • h) 2 := by
    unfold DifferentialHeightData
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq + I • curve_point_vanishing_of_fiber_hypotheses.eq + (2 * I) • r1 - (I * I) • r2 + (I * I) • add_le_mul_add_div - (2 : ℂ) • hI
  have e2 : DifferentialHeightData (N + I • (L - Λ)) (L + Λ - I • h) (-2) := by
    unfold DifferentialHeightData
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq - I • curve_point_vanishing_of_fiber_hypotheses.eq + (2 * I) • r1 + (I * I) • r2 - (I * I) • add_le_mul_add_div + (2 : ℂ) • hI
  have pair_eq_code_of_equality := (p1 _ _ e0).2
  have f1 := (definable_formula_exists_arrays _ e1).2.2
  have f2 := (bracket_quadratic_form_le _ e2).2.2
  generalize exists_combined_theta_data n (N + I • (L - Λ)) = σ at *
  generalize I • h = h' at *
  refine mat_110 (mat_110 ?_)
  linear_combination (norm := noncomm_ring) f1 + f2 - pair_eq_code_of_equality - pair_eq_code_of_equality

end alg

theorem anticommuting_operator_pairing {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] (x x' : ι → V →L[ℂ] V)
    (H : V → V →L[ℂ] ℂ) (hxx : ∀ i k, x i * x k + x k * x i = 0) (hd : ∀ i, x i * x' i + x' i * x i = 1)
    (ho : ∀ i k, i ≠ k → x i * x' k + x' k * x i = 0)
    (h1 : ∀ i u v, H (x i u) v = H u (x' i v)) (h2 : ∀ i u v, H (x' i u) v = H u (x i v))
    (h0 : ∀ u, u ≠ 0 → (∀ i, x i u = 0) → 0 < (H u u).re) (u : V) (hu : u ≠ 0) : 0 < (H u u).re := by
  classical
  suffices key : ∀ s : Finset ι, ∀ u, u ≠ 0 → (∀ i, i ∉ s → x i u = 0) → 0 < (H u u).re from
    key Finset.univ u hu fun i hi => absurd (Finset.mem_univ i) hi
  have sq : ∀ i v, x i (x i v) = 0 := fun i v => by
    have : x i * x i = 0 := mat_110 (by rw [hxx, add_zero])
    exact congrArg (fun f : V →L[ℂ] V => f v) this
  have dec : ∀ i v, x i (x' i v) + x' i (x i v) = v := fun i v => congrArg (fun f : V →L[ℂ] V => f v) (hd i)
  have shifted_commutator_sandwich_eq_zero : ∀ i k v, x k v = 0 → x k (x i v) = 0 := fun i k v wed_100 => by
    have : x k (x i v) + x i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (hxx k i)
    rwa [wed_100, map_zero, add_zero] at this
  have mul_106 : ∀ i k v, k ≠ i → x k v = 0 → x k (x' i v) = 0 := fun i k v hk wed_100 => by
    have : x k (x' i v) + x' i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (ho k i hk)
    rwa [wed_100, map_zero, add_zero] at this
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun u hu h => h0 u hu fun i => h i (Finset.notMem_empty i)
  | insert i s hi ih =>
    intro u hu h
    have ih' : ∀ u, (∀ i, i ∉ s → x i u = 0) → 0 ≤ (H u u).re := fun u h => by
      by_cases e : u = 0
      · rw [e, map_zero, zero_re]
      · exact (ih u e h).le
    have m1 : ∀ k, k ∉ s → x k (x i u) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact shifted_commutator_sandwich_eq_zero _ _ _ (h k (by simp [e, hk]))
    have dot_product_singleton_words : ∀ k, k ∉ s → x k (x i (x' i u)) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact shifted_commutator_sandwich_eq_zero _ _ _ (mul_106 _ _ _ e (h k (by simp [e, hk])))
    have e : H u u = H (x i (x' i u)) (x i (x' i u)) + H (x i u) (x i u) := by
      have : x i (x' i (x i (x' i u))) = x i (x' i u) := by
        have := dec i (x i (x' i u))
        rwa [sq, map_zero, add_zero] at this
      rw [h1, h2, this, h1, ← map_add, dec]
    rw [e, add_re]
    by_cases z : x i u = 0
    · have : x i (x' i u) ≠ 0 := by
        have := dec i u
        rw [z, map_zero, add_zero] at this
        rwa [this]
      exact add_pos_of_pos_of_nonneg (ih _ this dot_product_singleton_words) (ih' _ m1)
    · exact add_pos_of_nonneg_of_pos (ih' _ dot_product_singleton_words) (ih _ z m1)

end ProjectiveVarieties_1.centralizes_rational_vector.bounded_integral_relation_of_rational
