import P.BlockPolynomialEvaluation_M21775
import P.WittAtlasCriterion_M85772
import P.MemWeightFiltrationMono_M09450

noncomputable section
namespace w_arith.Flat.One
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (witt_atlas_condition polynomial_relation_hypothesis_3)

namespace finite_place_sum_bounds

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (p K ι m) in
def witt_weight_bound (ω : ι → ℝ) (lam : ℝ) (x : WittVector p (Pol_101 K (constant_multi_index ι m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ weight_filtration_1 p (constant_multi_index ι m) K ω (lam * p ^ j / p ^ m)

theorem mem_weight_filtration_mono_2 {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K (constant_multi_index ι m)} (h : Q ∈ weight_filtration_1 p (constant_multi_index ι m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weight_filtration_1 p (constant_multi_index ι m) K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hγ

theorem witt_weight_bound.mono {ω : ι → ℝ} {lam h_loc_24045 : ℝ} {x : WittVector p (Pol_101 K (constant_multi_index ι m))}
    (h : witt_weight_bound p K ι m ω lam x) (hle : lam ≤ h_loc_24045) : witt_weight_bound p K ι m ω h_loc_24045 x := fun j hj =>
  mem_weight_filtration_mono_2 (h j hj) (by gcongr)

variable {ω : ι → ℝ}

theorem witt_weight_bound.mul (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (Pol_101 K (constant_multi_index ι m))}
    (homogeneous_pred : 0 ≤ lam) (h_loc_24055 : 0 ≤ mu) (hx : witt_weight_bound p K ι m ω lam x) (hy : witt_weight_bound p K ι m ω mu y) :
    witt_weight_bound p K ι m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (constant_multi_index ι m) m ω hω).1 x y lam mu homogeneous_pred h_loc_24055 hx hy j hj).1

theorem witt_weight_bound.add (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (Pol_101 K (constant_multi_index ι m))}
    (homogeneous_pred : 0 ≤ lam) (h_loc_24055 : 0 ≤ mu) (hx : witt_weight_bound p K ι m ω lam x) (hy : witt_weight_bound p K ι m ω mu y) :
    witt_weight_bound p K ι m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (constant_multi_index ι m) m ω hω).1 x y lam mu homogeneous_pred h_loc_24055 hx hy j hj).2.1

theorem witt_weight_bound.fg_adjoin_and_is_transcendence_basis (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (Pol_101 K (constant_multi_index ι m))}
    (homogeneous_pred : 0 ≤ lam) (h_loc_24055 : 0 ≤ mu) (hx : witt_weight_bound p K ι m ω lam x) (hy : witt_weight_bound p K ι m ω mu y) :
    witt_weight_bound p K ι m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (constant_multi_index ι m) m ω hω).1 x y lam mu homogeneous_pred h_loc_24055 hx hy j hj).2.2

theorem witt_weight_bound.const (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    witt_weight_bound p K ι m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (constant_multi_index ι m) m ω hω).2.2.1 c j

theorem witt_weight_bound.exists_universal_support_polynomial (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) (l : ι) :
    witt_weight_bound p K ι m ω (ω l) (exists_universal_support_polynomial p (constant_multi_index ι m) K l) :=
  (hW p K (constant_multi_index ι m) m ω hω).2.2.2 l rfl

theorem witt_weight_bound.witt_weight_bound_teichmuller (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (homogeneous_pred : 0 ≤ lam) {c : Pol_101 K (constant_multi_index ι m)}
    (hc : c ∈ weight_filtration_1 p (constant_multi_index ι m) K ω (lam / p ^ m)) : witt_weight_bound p K ι m ω lam (WittVector.teichmuller p c) :=
  (hW p K (constant_multi_index ι m) m ω hω).2.1 c lam homogeneous_pred hc

omit [Fact p.Prime] in
theorem witt_weight_bound.coeff_zero_mem_weight_filtration {lam : ℝ} {x : WittVector p (Pol_101 K (constant_multi_index ι m))} (h : witt_weight_bound p K ι m ω lam x) :
    x.coeff 0 ∈ weight_filtration_1 p (constant_multi_index ι m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem witt_weight_bound.pow (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (homogeneous_pred : 0 ≤ lam)
    {x : WittVector p (Pol_101 K (constant_multi_index ι m))} (hx : witt_weight_bound p K ι m ω lam x) (n : ℕ) :
    witt_weight_bound p K ι m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := witt_weight_bound.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) homogeneous_pred hx

theorem witt_weight_bound.witt_filtration_finset_prod (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (homogeneous_pred : 0 ≤ lam) {τ' : Type}
    (s : Finset τ') (f : τ' → WittVector p (Pol_101 K (constant_multi_index ι m))) (hf : ∀ i ∈ s, witt_weight_bound p K ι m ω lam (f i)) :
    witt_weight_bound p K ι m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := witt_weight_bound.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω homogeneous_pred (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem exists_scaled_log_approximation [CharP K p] (hInv : witt_atlas_condition) (y : WittVector p (Pol_101 K (constant_multi_index ι m))) :
    ∃ w : WittVector p (Pol_101 K (constant_multi_index ι m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      ∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → witt_weight_bound p K ι m ω lam y →
        witt_weight_bound p K ι m ω (m * lam) w := by
  classical
  obtain ⟨w, h1, h2, -⟩ := hInv p K (constant_multi_index ι m) m y
  exact ⟨w, h1, fun ω lam homogeneous_pred hω hy j hj => h2 ω lam homogeneous_pred hω hy j hj⟩

end Algebra

section h_arg_3001
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (ι m) in
abbrev constant_arity_term (y : ι) : RelationTerm (constant_multi_index ι m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem symbol_variable_pow (y : ι) (N : ℕ) :
    disjoint_average_norm_dist_bounds p (constant_multi_index ι m) K (X y) ^ N =
      monomial (Finsupp.single (constant_arity_term ι m y) (p ^ m * N)) 1 := by
  have h : disjoint_average_norm_dist_bounds p (constant_multi_index ι m) K (X y) = X (constant_arity_term ι m y) ^ p ^ m := by
    simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, constant_multi_index, constant_arity_term]
  rw [h, ← pow_mul, X_pow_eq_monomial]

omit [Fact p.Prime] in
theorem weight_single_prime_pow [Fact p.Prime] (y : ι) (N : ℕ) (ω : ι → ℝ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (constant_arity_term ι m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
  simp only [exists_monic_division_degree_bound, constant_multi_index, constant_arity_term]
  push_cast
  field_simp
  ring

theorem mem_weight_filtration_of_degree_le (ω : ι → ℝ) (y : ι) : disjoint_average_norm_dist_bounds p (constant_multi_index ι m) K (X y) ∈ weight_filtration_1 p (constant_multi_index ι m) K ω (ω y) := by
  have h := symbol_variable_pow (p := p) (K := K) (m := m) y 1
  rw [pow_one] at h
  rw [h]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), weight_single_prime_pow]
  simp

theorem mem_weight_filtration_of_mul_pow_1 (y : ι) (N : ℕ) {Q R : Pol_101 K (constant_multi_index ι m)} (ω : ι → ℝ) (γ : ℝ)
    (hQ : Q = disjoint_average_norm_dist_bounds p (constant_multi_index ι m) K (X y) ^ N * R) (hmem : Q ∈ weight_filtration_1 p (constant_multi_index ι m) K ω γ) :
    R ∈ weight_filtration_1 p (constant_multi_index ι m) K ω (γ - N * ω y) := by
  rw [weight_filtration_1, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (constant_arity_term ι m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, symbol_variable_pow, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (constant_arity_term ι m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [support_partial_degree_add, weight_single_prime_pow] at exists_weighted_homogeneous_monic_relation
  show finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ - N * ω y
  linarith

end h_arg_3001

end finite_place_sum_bounds
end w_arith.Flat.One
