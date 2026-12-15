import P.TruncateMulEqTeichmullerPow_M72622
import P.TorusApproximationOfLinearMaps_M47533

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Weight

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def relation_term_weight_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : Mat_100 dep) : ℕ :=
  Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) I

omit [Fact p.Prime] in
theorem weight_at_one {ι : Type} (I : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 I = (relation_term_weight_2 p I : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem multi_index_weight_le_1 {ι : Type} (hn : 0 < n) {I : Mat_100 fun _ : ι => n} {k : ℕ}
    (h : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ k) : relation_term_weight_2 p I ≤ p ^ (n - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [weight_at_one, pow_succ, div_mul_eq_div_div_swap, div_self hp.ne',
    ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h.trans_eq (mul_comm _ _)

def bounded_adjoint_spans_1 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) :
    Finset (Mat_100 dep) :=
  (finite_bounded_adjoint_span (p := p) (dep := dep) b).toFinset

def bounded_adjoint_indices (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) :
    Finset (Mat_100 dep) :=
  (bounded_adjoint_spans_1 p dep t).filter fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < t

theorem mem_weight_ball_iff {ι : Type} [Finite ι] {dep : ι → ℕ} {b : ℝ} {I : Mat_100 dep} :
    I ∈ bounded_adjoint_spans_1 p dep b ↔ finrank_adjoin_le_card_of_galois_labels p 1 I ≤ b := by
  rw [bounded_adjoint_spans_1, Set.Finite.mem_toFinset]
  rfl

theorem mem_prime_finset_iff_rank_lt {ι : Type} [Finite ι] {dep : ι → ℕ} {t : ℝ} {I : Mat_100 dep} :
    I ∈ bounded_adjoint_indices p dep t ↔ finrank_adjoin_le_card_of_galois_labels p 1 I < t := by
  rw [bounded_adjoint_indices, Finset.mem_filter, mem_weight_ball_iff]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

end Weight

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem eq_zero_of_mem_support_const {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  exact (ite_ne_right_iff.1 h).1.symm

theorem weighted_rank_zero (ω : ι → ℝ) : finrank_adjoin_le_card_of_galois_labels p ω (0 : Mat_100 dep) = 0 := by
  rw [finrank_adjoin_le_card_of_galois_labels, map_zero]

theorem adjoin_rank_subadditivity (ω : ι → ℝ) (a b : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p ω (a + b) = finrank_adjoin_le_card_of_galois_labels p ω a + finrank_adjoin_le_card_of_galois_labels p ω b := by
  rw [finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, map_add]

theorem weight_single_relation (v : RelationTerm dep) : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v 1) = exists_monic_division_degree_bound p v := by
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]

variable [Fact p.Prime]

theorem constant_mem_unit_weight_filtration {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun a ha => by rwa [eq_zero_of_mem_support_const ha, weighted_rank_zero]

theorem mem_weighted_polynomial_submodule {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω γ :=
  mem_filtration_iff_support.2 fun a ha => by rwa [eq_zero_of_mem_support_const ha, weighted_rank_zero]

theorem one_mem_weight_filtration_zero_1 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ := by
  simpa using constant_mem_unit_weight_filtration (1 : K) hγ

theorem one_mem_weighted_submodule {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω γ := by
  simpa using mem_weighted_polynomial_submodule (1 : K) hγ

theorem variable_mem_weight_filtration_const_two [Nontrivial K] {γ : ℝ} (v : RelationTerm dep) (h : exists_monic_division_degree_bound p v ≤ γ) :
    (X v : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 γ :=
  mem_iff_support_weight_le.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, weight_single_relation]

theorem mem_unit_weight_polynomial_submodule [Nontrivial K] {γ : ℝ} (v : RelationTerm dep) (h : γ ≤ exists_monic_division_degree_bound p v) :
    (X v : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K 1 γ :=
  mem_filtration_iff_support.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, weight_single_relation]

theorem mem_weight_filtration_mono_2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem weighted_submodule_mono {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : weighted_polynomial_submodule_1 p dep K ω γ ≤ weighted_polynomial_submodule_1 p dep K ω γ' :=
  fun _ hQ => mem_filtration_iff_support.2 fun a ha => h.trans (mem_filtration_iff_support.1 hQ a ha)

end Degrees

section Filtration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def real_weight_polynomial_complexity_filtration {ι : Type} (ω : ι → ℝ) (u : ℝ) : MultivariatePolynomial_2.Mri_100 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) where
  F x := (weight_filtration_1 p _ K ω (x * u)).toAddSubgroup
  one := by
    change (1 : IntegralPolynomialModel.polynomial_coordinate_index K n ι) ∈ weight_filtration_1 p _ K ω (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact (mem_restrictSupport_iff K).2 fun a ha => by
      rw [eq_zero_of_mem_support_const ha, Set.mem_ofPred_eq, weighted_rank_zero]
  mul {x y A B} hA hB := by
    classical
    change A * B ∈ weight_filtration_1 p _ K ω (((x + y : ℤ) : ℝ) * u)
    refine (mem_restrictSupport_iff K).2 fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hc)
    rw [Set.mem_ofPred_eq, adjoin_rank_subadditivity, Int.cast_add, add_mul]
    exact add_le_add ((mem_restrictSupport_iff K).1 hA ha) ((mem_restrictSupport_iff K).1 hB hb)

variable {p K n}

omit [Fact p.Prime] in
theorem mem_scaled_filtration_iff_1 {ι : Type} {ω : ι → ℝ} {u : ℝ} {x : ℤ}
    {A : IntegralPolynomialModel.polynomial_coordinate_index K n ι} :
    A ∈ (real_weight_polynomial_complexity_filtration p K n ω u).F x ↔ A ∈ weight_filtration_1 p _ K ω (x * u) := Iff.rfl

theorem scaled_filtration_monotone {ι : Type} (ω : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (real_weight_polynomial_complexity_filtration p K n ω u).F :=
  fun _ _ hxy _ hA => mem_weight_filtration_mono_2 (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hA

end Filtration

section System

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def extend_polynomial_index {ζ : Type} (k : ℕ) (R : IntegralPolynomialModel.polynomial_coordinate_index K n ζ) :
    IntegralPolynomialModel.polynomial_coordinate_index K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((exists_universal_support_polynomial p (fun _ : Option ζ => n) K none).coeff 0 ^
      (n * (p ^ (n - 1) * k - relation_term_weight_2 p a)) *
    ev K _ (fun w => exists_universal_support_polynomial p (fun _ : Option ζ => n) K (some w) *
      witt_component_operator n (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none)) (monomial a 1))

def witt_weight_submodule_3 {ι κ : Type} (w : ℝ) (r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n ι)) :
    Submodule K (IntegralPolynomialModel.polynomial_coordinate_index K n ι) :=
  (weighted_polynomial_subspace p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def sum_indexed_witt_vector : WittVector p (IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β)) :=
  IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den

def extended_variable_polynomial : WittCoordinateLift p (α ⊕ β) (IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β)) :=
  Sum.elim 0 fun l =>
    IntegralPolynomialModel.right_witt_coordinate_lift p K n den num l * -witt_component_operator n (sum_indexed_witt_vector p K n den)

def polynomial_index_endomorphism [Finite α] [Finite β] (t : ℕ) :
    IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β) →ₗ[K] IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β) :=
  ∑ I ∈ bounded_adjoint_indices p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((sum_indexed_witt_vector p K n den).coeff 0 ^
        (n * (p ^ (n - 1) * t - relation_term_weight_2 p I)) *
      ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) ∘ₗ D p K I

omit [CharP K p] in
theorem cleared_witt_coefficient_formula [Finite α] [Finite β] (t : ℕ)
    (A : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β)) :
    polynomial_index_endomorphism p K n den num t A =
      ∑ I ∈ bounded_adjoint_indices p (fun _ : α ⊕ β => n) t, D p K I A *
        ((sum_indexed_witt_vector p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - relation_term_weight_2 p I)) *
          ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) := by
  simp [polynomial_index_endomorphism, LinearMap.sum_apply, mul_assoc]

def polynomial_model_submodule {ι : Type} (T : IntegralPolynomialModel.polynomial_coordinate_index K n ι →ₗ[K] IntegralPolynomialModel.polynomial_coordinate_index K n ι)
    (θ a : ℕ) (P : IntegralPolynomialModel.polynomial_coordinate_index K n ι) :
    Submodule K (IntegralPolynomialModel.polynomial_coordinate_index K n ι) :=
  Submodule.span K
    {x | ∃ I : Mat_100 fun _ : ι => n, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

end System

def pullback_polynomial_size_bound (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def polynomial_degree_bound_49 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def finite_place_index_2 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def polynomial_height_bound_18 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def polynomial_order_bound_2 (n k θ a : ℕ) : ℕ :=
  (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def polynomial_size_bound_21 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def exists_homogeneous_threshold_ideal_witness (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : Pol_101 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ weighted_polynomial_subspace p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        disjoint_average_norm_dist_bounds p dep K h ∈ polynomial_threshold_ideal p (2 * S) Q

end ExplicitBounds_1.PolynomialDegreeBounds_1
