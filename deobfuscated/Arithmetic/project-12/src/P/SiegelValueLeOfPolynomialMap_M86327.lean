module

public import P.ExistsBoundAfterMatrixMap_M00506
import P.FinrankAdjoinLeCardOfGaloisLabels_M61983
import P.ExistsIntegralMatrixOfRealRoots_M52881

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem polynomial_kernel_relation.polynomial_matrix_specialization (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, polynomial_kernel_relation A e S T → exists_uniform_valuation_bound_of_is_algebraic n S = ∑ j, map_sum_bilinear_columns (B j) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  refine ⟨FinitePolynomialFamilies.finrank_adjoin_le_card_of_galois_labels A, fun n => ⟨fun j v a b => (if v = o then (FinitePolynomialFamilies.polynomial_growth_and_local_extension j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (FinitePolynomialFamilies.prime_ideal_extension_step j), fun j v wed_100 a ha x y => ?_, fun S T h => funext fun x => ?_⟩⟩
  · simp only [ite_eq_right wed_100, ha, Polynomial.eval_C, one_mul]
  · simp only [FinitePolynomialFamilies.bilinear_column_leading_coeff h n x, Finset.sum_apply, FinitePolynomialFamilies.bilinear_column_sum_scale_one]

theorem MonotoneTensorFunctional.siegel_value_le_of_polynomial_map {P : Type} (F : MonotoneTensorFunctional P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : polynomial_kernel_relation A e S T) (y : V → P) : F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · rw [F.number_field_polynomial_of_local_data S y fun u => hV.elim u, F.number_field_polynomial_of_local_data T y fun u => hV.elim u]
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.nonneg_of_invariant_approximation _
  obtain ⟨D, hD⟩ := polynomial_kernel_relation.polynomial_matrix_specialization A e o
  refine FinitePolynomialFamilies.le_of_linear_le_add_log_1 D (F.g_nonneg_1 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  have hsum := F.bound_of_disjoint_prime_supports (fun j => map_sum_bilinear_columns (B j) (exists_uniform_valuation_bound_of_is_algebraic n T)) y (s := F.val (is_term_eval_section (exists_uniform_valuation_bound_of_is_algebraic n T) y))
    (fun j _ => F.exists_residue_specialization ⟨B j, fun _ => rfl⟩ y) (hB S T h ▸ siegel_pow_ne_zero hS n)
  rw [← hB S T h, F.pow, F.pow, Fintype.card_fin] at hsum
  exact_mod_cast hsum

def variable_condition_extend {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then T fun v => (z v).1 else 0

theorem exists_polynomial_matrix_family [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty) (q : V)
    (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        polynomial_kernel_relation A e (variable_condition_extend S q c T) (exists_bounded_integer_kernel_generators T (finite_product_integrality (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨FinitePolynomialFamilies.transition_polynomial_entry (insert q S) (FinitePolynomialFamilies.exists_integral_matrix_of_real_roots _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v wed_100 a b => ite_eq_right wed_100, fun T hT x i hi => ?_⟩
  rw [FinitePolynomialFamilies.sum_product_kernel_transform (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [variable_condition_extend, h0]
  · rw [FinitePolynomialFamilies.coefficient_bound_of_equal_coordinates hq hs c x (hT _ h0) rfl hi]
    simp only [variable_condition_extend, ite_mul, one_mul, zero_mul]

private def marked_configuration_weight {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem tensor_bound_of_constant_support_labels {P : Type} (F : MonotoneTensorFunctional P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : marked_configuration_weight S q c T ≠ 0) :
    F.val (is_term_eval_section (marked_configuration_weight S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (is_term_eval_section T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := exists_polynomial_matrix_family (Fintype.card M) S hS q hq fun v a => e (c v a)
  have exists_weighted_homogeneous_monic_relation := F.siegel_value_le_of_polynomial_map (hA T fun x hx u hu v wed_100 => congrArg e (hc x hx u hu v wed_100)) y
  have hres : BasedComparisonFamily (exists_bounded_integer_kernel_generators (marked_configuration_weight S q c T) (finite_product_integrality (A := M) S)) (variable_condition_extend S q (fun v a => e (c v a)) T) := by
    refine BasedComparisonFamily.sub' (fun v z => (z.1.1, e (if v = q then z.1.2 else z.2))) fun z => ?_
    have hu : (∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) = if v = q then (z v).1.2 else (z v).2) ↔
        ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v wed_100 => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem wed_100 hq)]
    simp only [exists_bounded_integer_kernel_generators, marked_configuration_weight, finite_product_integrality, variable_condition_extend, e.apply_eq_iff_eq, ite_true, hu, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have h1 := F.exists_residue_specialization hres y
  have h2 := F.mat_101 T (finite_product_integrality (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.mul _ _ y h0 (finite_assignment_bound S), F.eval_section_val] at h1
  rw [F.eval_section_val, Fintype.card_fin] at h2
  exact h1.trans (exists_weighted_homogeneous_monic_relation.trans h2)

omit [∀ v, Fintype (X v)] in
private theorem marked_configuration_weight_reindex {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (n : ℕ) (z : ∀ v, Fin n → X v × M) : exists_uniform_valuation_bound_of_is_algebraic n (marked_configuration_weight S q c T) z =
      marked_configuration_weight S q (fun v a i => c v (a i)) (exists_uniform_valuation_bound_of_is_algebraic n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  have h : (∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔ ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [marked_configuration_weight, exists_uniform_valuation_bound_of_is_algebraic, Fintype.prod_ite_zero, funext_iff, h]

private theorem log_scaled_pow_add_one_le {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  linarith

private theorem tensor_comparison_of_constant_support_labels {P : Type} (F : MonotoneTensorFunctional P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : marked_configuration_weight S q c T ≠ 0) :
    F.val (is_term_eval_section (marked_configuration_weight S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (is_term_eval_section T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (Fintype.card M) := by
  refine FinitePolynomialFamilies.le_of_all_nat_mul_le_add (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1))
    fun n => ?_
  have hres : BasedComparisonFamily (exists_uniform_valuation_bound_of_is_algebraic n (marked_configuration_weight S q c T)) (marked_configuration_weight S q (fun v a i => c v (a i)) (exists_uniform_valuation_bound_of_is_algebraic n T)) :=
    BasedComparisonFamily.sub' (fun v a => (fun i => (a i).1, fun i => (a i).2)) (marked_configuration_weight_reindex S q c T n)
  have uniform_point_valuation_bound : ∀ x, exists_uniform_valuation_bound_of_is_algebraic n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
    fun x hx u hu v wed_100 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v wed_100
  have h1 := tensor_bound_of_constant_support_labels F (exists_uniform_valuation_bound_of_is_algebraic n T) y hS uniform_point_valuation_bound hq (hres.local_factor_congruence (siegel_pow_ne_zero h0 n))
  have h2 := F.exists_residue_specialization hres y
  have h3 := mul_le_mul_of_nonneg_left (log_scaled_pow_add_one_le (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.g_nonneg_1 fun v : (insert q S : Finset V) => y v)
  rw [F.pow] at h2
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem MonotoneTensorFunctional.tensor_value_of_common_color {P : Type} (F : MonotoneTensorFunctional P) {M : Type} [Fintype M] [DecidableEq M] (T : (∀ v, X v) → ℚ)
    (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (is_term_eval_section (fun z : ∀ v, X v × M => if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (is_term_eval_section T y) +
        ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  change F.val (is_term_eval_section (marked_configuration_weight S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.growth_subalgebra_mono_1 fun _ ⟨v, wed_100⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, wed_100⟩
  have h_loc_3226 := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases h0 : marked_configuration_weight S q c T = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg_of_invariant_approximation _) h_loc_3226
  by_cases hq : q ∈ S
  · refine (F.exists_residue_specialization (BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1) (fun _ a => a.1)
      fun z => ?_) y).trans (le_add_of_nonneg_right h_loc_3226)
    by_cases hz : T (fun v => (z v).1) = 0
    · simp [marked_configuration_weight, hz]
    · rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
      exact if_congr ⟨fun h => h q hq, fun h u hu => (hc _ hz u hu q hq).trans h⟩ rfl rfl
  · obtain ⟨z, -⟩ := Function.ne_iff.1 h0
    have : Nonempty M := ⟨(z q).2⟩
    have := tensor_comparison_of_constant_support_labels F T y hS hc hq h0
    linarith

end Ari_102
