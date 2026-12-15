import P.ExistsNonzeroIntegerSpecialization_M38878
import P.ExistsIntegralLiftOfInteger_M71588
import P.TensorMapOfPureTensorFormula_M05968

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ConstantTuple_1 ConstantTuple_1.submodule_growth_condition

namespace PolynomialRelations_3
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem deriv_mul_eventually {L : Type} (v : RelationTerm fun _ : L => m + 1) : exists_monic_division_degree_bound p v * (p : ℝ) ^ m =
    (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [exists_monic_division_degree_bound]
  field_simp
  ring

theorem augmented_weight_mul_pow_eq_index (a : Mat_100 fun _ : augmented_variable_index ι φ s => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p (augmented_weights (m + 1) k τ) a * (p : ℝ) ^ m = weighted_monomial_index p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels, weighted_monomial_index]
  | add a b ha hb => rw [support_partial_degree_add, add_mul, ha, hb, weighted_monomial_index, weighted_monomial_index, weighted_monomial_index, map_add, Nat.cast_add]
  | single v c =>
    have e : augmented_weights (m + 1) k τ v.1.1 = augmented_exponent (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [augmented_weights, augmented_exponent]
    rw [MultivariatePolynomials_1.weight_single_1, weighted_monomial_index, Finsupp.weight_single, mul_assoc, mul_assoc, deriv_mul_eventually, e,
        smul_eq_mul]
    push_cast
    rfl

theorem mem_weighted_submodule_iff_filtration {N : ℕ} {F : Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1} :
    F ∈ augmented_weight_submodule p K (m + 1) k τ N ↔ F ∈ weight_filtration_1 p _ K (augmented_weights (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show weighted_monomial_index p (m + 1) k τ a ≤ N ↔ finrank_adjoin_le_card_of_galois_labels p _ a ≤ _
  rw [le_div_iff₀ hp, augmented_weight_mul_pow_eq_index, Nat.cast_le]

theorem specialization_mem_augmented_weight {N : ℕ} {T : Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1} (h : T ∈ weighted_polynomial_submodule p K (m + 1) k τ N) :
    exists_nonzero_integer_specialization K (m + 1) m.succ_pos T ∈ augmented_weight_submodule p K (m + 1) k τ N := by
  classical
  have key := (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : augmented_variable_index ι φ s => m + 1) =>
      ((augmented_exponent (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).eval_mem_complexity_filtration (MultivariatePolynomial_2.constant_mem_weight_zero_2 _)
    (fun v => ((augmented_exponent (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => exists_nonzero_integer_specialization K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [exists_nonzero_integer_specialization, aeval_X]
      split_ifs
      · exact MultivariatePolynomial_2.monotone_weight_filtration _ (Int.natCast_nonneg _) (MultivariatePolynomial_2.Mri_100.one _)
      · exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ v)
    fun a ha => by rw [MultivariatePolynomial_2.weight_int_cast]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => exists_nonzero_integer_specialization K (m + 1) m.succ_pos (X v)) T = exists_nonzero_integer_specialization K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 (e ▸ key) a ha
  rw [MultivariatePolynomial_2.weight_int_cast] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def theta_relations_of_base (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem right_variable_mem_weighted_submodule {x : ℝ} {B : Pol_101 K fun _ : κ => m + 1} (h : B ∈ weighted_polynomial_submodule_1 p _ K 1 1 ⊓ weight_filtration_1 p _ K 1 x) :
    ev K _ (fun i => exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K
        (.inr i)) B ∈
      weighted_polynomial_submodule_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (theta_relations_of_base κ)) 1 ⊓ weight_filtration_1 p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨submodule_growth_condition.tensor_map_of_pure_tensor_formula _ fun a ha => ?_, MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (fun _ : κ ⊕ κ => m + 1) K (m + 1) (theta_relations_of_base κ)
        (0 : WittCoordinateLift p _ K))
        (if y ∈ theta_relations_of_base κ then -1 else 0) m (exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := witt_coordinate_difference (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (theta_relations_of_base κ)
          (0 : WittCoordinateLift p _ K) y
        (Nat.lt_succ_self m)
      simpa [WittCoordinateLift.map] using this
    have h1 := MultivariatePolynomials_1.valuation_bound_monomial_eval (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).ideal_morphism_transport (by simp [theta_relations_of_base])) a
    rw [period_action_zero, AlgHom.id_apply] at h1
    exact mem_filtration_iff_support.2 fun b hb => (mem_filtration_iff_support.1 h.1 a ha).trans (mem_filtration_iff_support.1 h1 b hb)
  · exact ((witt_coeff_universal_support (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (witt_coeff_universal_support (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).ideal_morphism_transport
          (by simp)

theorem exists_upper_triangular_factor {b : WittCoordinateLift p κ (Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1)}
    {r : WittCoordinateLift p (base_or_paired_fiber_index κ φ s) (Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ augmented_weight_submodule p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : Mat_100 (fun _ : augmented_variable_index ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = aeval_sum_eq_zero_iff ∧
          0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ weighted_polynomial_submodule p K (m + 1) k τ (e i * p ^ j))
    (a : Mat_100 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1) (a' : Mat_100 fun _ : base_or_paired_fiber_index κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (exists_nonzero_integer_specialization K (m + 1) m.succ_pos).toRingHom
          (r (.inl i))) (monomial a 1) =
        exists_nonzero_integer_specialization K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ weighted_polynomial_submodule p K (m + 1) k τ N ∧ finrank_adjoin_le_card_of_galois_labels p 1 a' = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (theta_relations_of_base κ)) a ∧
      (N : ℝ) ≤ c * finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m ∧
      β ∈ weight_filtration_1 p _ K (augmented_weights (m + 1) k τ) (m * finrank_adjoin_le_card_of_galois_labels p 1 a) ∧ β ∈ weight_filtration_1 p _ K 1 (m * finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : augmented_variable_index ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1) ∈ weight_filtration_1 p _ K ω x :=
    fun ω x hx => wef_100 hx (by simpa using pow_mem_weight_filtration_4 (Q := 0) (γ := x) (p := p) (ω := ω)
                                    (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : base_or_paired_fiber_index κ φ s => m + 1) r (monomial 0 1) ∈ weighted_polynomial_submodule p K (m + 1) k τ 0 :=
      fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v =>
      (Finsupp.single v 1 : Mat_100 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [finrank_adjoin_le_card_of_galois_labels], by simp [finrank_adjoin_le_card_of_galois_labels], one _ (by simp [finrank_adjoin_le_card_of_galois_labels]),
              one _ (by simp [finrank_adjoin_le_card_of_galois_labels])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := hx
    obtain ⟨N', β', a'', f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) =
        monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, wed_100, rfl⟩ := exists_add_of_mem_mul_support hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 wed_100))
    · rw [support_partial_degree_add, support_partial_degree_add, spe_100, map_ring_bifiltration_exp_mul_exp]
    · rw [support_partial_degree_add, Nat.cast_add]
      linarith
    · rw [support_partial_degree_add, mul_add]
      exact mul_mem_weight_filtration_add_2 integral_polynomial_hypothesis_of_aux_conditions bracket_eq_zero_of_fixed
    · rw [support_partial_degree_add, mul_add]
      exact mul_mem_weight_filtration_add_2 eval_zero_combination_eq_sq bracket_map_of_fixed_vector
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := deriv_mul_eventually (p := p) v
    have h0 := (monic_division_degree_bound_pos (p := p) v).le
    simp only [MultivariatePolynomials_1.weight_single_1 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : Pol_101 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_variable]
    generalize wed_100 : exists_monic_division_degree_bound p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := mem_weighted_submodule_iff_filtration.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [finrank_adjoin_le_card_of_galois_labels, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, theta_relations_of_base],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_iff_support_weight_le.2 fun z hz => le_trans (le_of_eq ?_) (mem_iff_support_weight_le.1 h1 z hz)⟩
      simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : RelationTerm fun _ : base_or_paired_fiber_index κ φ s => m + 1, w.1 = (.inl i, j) :=
          ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have weighted_idempotent_presentation : ev K (fun _ : base_or_paired_fiber_index κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : Pol_101 K fun _ : base_or_paired_fiber_index κ φ s => m + 1) = X w from rfl,
            ev_variable, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [weighted_idempotent_presentation, mul_one]; rfl, weighted_idempotent_presentation ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [MultivariatePolynomials_1.weight_single_1, ← wed_100]
        simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, theta_relations_of_base, exists_monic_division_degree_bound, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end PolynomialRelations_3
open PolynomialRelations_3

end w_arith.E.finsupp_integer_weight_compatibility

end

end

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial MultivariatePolynomial_2

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def weighted_exponent_set_1 (N : ℤ) : Set (Mat_100 (fun _ : augmented_variable_index ι φ s => n)) :=
  {a | (weighted_monomial_index p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = aeval_sum_eq_zero_iff ∧ 0 < v.1.2}

def augmented_polynomial_filtration : Mri_100 (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) where
  F N := (restrictSupport K (weighted_exponent_set_1 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [weighted_monomial_index], fun v wed_100 => absurd rfl wed_100⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := exists_add_of_mem_mul_support hc
    obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := ha hd
    obtain ⟨he1, intertwine_transformed_operator⟩ := hb he
    refine ⟨?_, fun v wed_100 => ?_⟩
    · have : weighted_monomial_index p n k τ (d + e) = weighted_monomial_index p n k τ d + weighted_monomial_index p n k τ e := by
        unfold weighted_monomial_index; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add exists_normalized_moment_derivative he1
    · rw [Finsupp.add_apply] at wed_100
      by_cases h : d v = 0
      · exact intertwine_transformed_operator v (by rw [h, zero_add] at wed_100; exact wed_100)
      · exact has_deriv_at_linear_mul_difference v h

variable {p K n k τ}

theorem filtration_membership_iff_support_condition {N : ℤ} {x : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} :
    x ∈ (augmented_polynomial_filtration p K n k τ).F N ↔ ∀ a ∈ x.support,
        a ∈ weighted_exponent_set_1 (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem monotone_witt_filtration : Monotone (augmented_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [filtration_membership_iff_support_condition] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem witt_coefficient_condition_int (m : ℕ) (c : ℤ) :
    witt_coefficient_condition (augmented_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m
            (c : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n))) := by
  have e : (c : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n))) = algebraic_relation_of_cofinite_specializations p ℤ _ (c : WittVector p ℤ) := by
    rw [MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, map_intCast]
  classical
  rw [e]
  refine witt_coefficient_condition.algebraic_relation_of_cofinite_specializations (fun d => ?_) _
  rw [filtration_membership_iff_support_condition]
  intro a ha
  have hC : algebraMap ℤ (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [weighted_monomial_index], fun v wed_100 => absurd rfl wed_100⟩

theorem witt_coefficient_condition_nat (m : ℕ) : witt_coefficient_condition (augmented_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m
    (augmented_witt_vector p K n) := by
  classical
  intro j _
  rw [augmented_witt_vector, WittVector.coeff_mk]
  split_ifs with h
  · rw [filtration_membership_iff_support_condition]
    intro a ha
    have ha' : Finsupp.single (⟨(aeval_sum_eq_zero_iff, j), h.2⟩ : RelationTerm (fun _ : augmented_variable_index ι φ s => n)) 1 = a := by
      by_contra eva_108
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg eva_108])
    subst ha'
    refine ⟨?_, fun v wed_100 => ?_⟩
    · unfold weighted_monomial_index
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [augmented_exponent, aeval_sum_eq_zero_iff]
    · erw [Finsupp.single_apply] at wed_100
      split_ifs at wed_100 with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl wed_100
  · exact zero_mem _

theorem witt_coefficient_condition_of_independence (m transfer_of_algebraic_independent_images : ℕ) :
    witt_coefficient_condition (augmented_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (augmented_witt_coordinate p K n transfer_of_algebraic_independent_images) := by
  unfold augmented_witt_coordinate
  refine witt_coefficient_condition.pol_100 fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have ten_101 := ((witt_coefficient_condition_nat (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) m).pow i).mono
    monotone_witt_filtration (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((witt_coefficient_condition_int m _).mul ten_101).ideal_morphism_transport (zero_add _)

end

theorem polynomial_conversion_condition_holds_1 : integer_specialization_conversion_condition := by
  intro ι φ _ _ n s k τ p _ K _ transfer_of_algebraic_independent_images j hj
  have h := witt_coefficient_condition_of_independence (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) j transfer_of_algebraic_independent_images j le_rfl
  rw [filtration_membership_iff_support_condition] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold augmented_weight_submodule
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show weighted_monomial_index p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end w_arith.E.finsupp_integer_weight_compatibility

end

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def binary_index_map (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem weighted_homogeneous_witt_term {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ)
    (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem weighted_homogeneous_witt_sum {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i))
        (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact weighted_homogeneous_witt_term p w (f i) e i n hi' (hf i hi')

theorem weighted_homogeneous_renamed_witt_polynomial (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (binary_index_map p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := weighted_homogeneous_witt_sum p (binary_index_map p b) (fun i => X (c, i))
      (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (binary_index_map p b) (c, i) using 1
      simp only [binary_index_map]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem witt_mul_weighted_homogeneous (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (binary_index_map p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h_loc_758 : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
          (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at h_loc_758
  have hA := weighted_homogeneous_renamed_witt_polynomial p b 0 n
  have hB := weighted_homogeneous_renamed_witt_polynomial p b 1 n
  have hAB : IsWeightedHomogeneous (binary_index_map p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
          (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (binary_index_map p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := weighted_homogeneous_witt_term p (binary_index_map p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (binary_index_map p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n)
      (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← h_loc_758]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

theorem finite_prime_polynomial_bound_3 : matrix_transform_condition_1 := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have wed_100 : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j wed_100
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := witt_mul_weighted_homogeneous p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • binary_index_map p b x)
          (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [binary_index_map, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega

end w_arith.E.finsupp_integer_weight_compatibility

end
