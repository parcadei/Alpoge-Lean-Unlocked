module

public import P.ExistsBoundAfterMatrixMap_M00506
import P.FinrankAdjoinLeCardOfGaloisLabels_M61983
import P.ExistsIntegralMatrixOfRealRoots_M52881

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem polynomial_kernel_relation.polynomial_matrix_specialization (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, polynomial_kernel_relation A e S T → exists_uniform_valuation_bound_of_is_algebraic n S = ∑ j, map_sum_bilinear_columns (B j) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  refine ⟨FinitePolynomialFamilies.finrank_adjoin_le_card_of_galois_labels A, fun n => ⟨fun j v a b => (if v = o then (FinitePolynomialFamilies.polynomial_growth_and_local_extension j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (FinitePolynomialFamilies.prime_ideal_extension_step j), fun j v wed_100 a ha x y => by simp [wed_100, ha], fun S T h =>
        ?_⟩⟩
  funext x
  rw [Finset.sum_apply, FinitePolynomialFamilies.bilinear_column_leading_coeff h n x]
  exact Finset.sum_congr rfl fun j _ => (FinitePolynomialFamilies.bilinear_column_sum_scale_one o _ _ _ x).symm

theorem MonotoneTensorFunctional.siegel_value_le_of_polynomial_map {P : Type} (F : MonotoneTensorFunctional P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X
    v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : polynomial_kernel_relation A e S T) (y : V → P) : F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact (F.number_field_polynomial_of_local_data S y fun u => isEmptyElim u).le.trans (F.nonneg_of_invariant_approximation _)
  obtain ⟨D, hD⟩ := polynomial_kernel_relation.polynomial_matrix_specialization A e o
  refine FinitePolynomialFamilies.le_of_linear_le_add_log_1 D (F.g_nonneg_1 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  rw [← F.pow, ← F.pow, hB S T h]
  by_cases h0 : ∑ j, map_sum_bilinear_columns (B j) (exists_uniform_valuation_bound_of_is_algebraic n T) = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg_of_invariant_approximation _) (mul_nonneg (F.g_nonneg_1 y)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
  · simpa using
      F.bound_of_disjoint_prime_supports (fun j => map_sum_bilinear_columns (B j) (exists_uniform_valuation_bound_of_is_algebraic n T)) y (fun j _ => F.exists_residue_specialization ⟨B j, fun _ => rfl⟩ y) h0

def variable_condition_extend {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then
    T fun v => (z v).1 else 0

theorem exists_polynomial_matrix_family [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        polynomial_kernel_relation A e (variable_condition_extend S q c T)
          (exists_bounded_integer_kernel_generators T (finite_product_integrality (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨FinitePolynomialFamilies.transition_polynomial_entry (insert q S) (FinitePolynomialFamilies.exists_integral_matrix_of_real_roots _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v wed_100 a b => by simp [FinitePolynomialFamilies.transition_polynomial_entry, wed_100],
    fun T hT x i hi => ?_⟩
  rw [FinitePolynomialFamilies.sum_product_kernel_transform (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [variable_condition_extend, h0]
  rw [FinitePolynomialFamilies.coefficient_bound_of_equal_coordinates hq hs c x (hT _ h0) rfl hi]
  simp only [variable_condition_extend]
  split_ifs <;> simp_all

private def marked_configuration_weight {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem tensor_bound_of_constant_support_labels {P : Type} (F : MonotoneTensorFunctional P) {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    {c : ∀ v, X v → M} (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V}
    (hq : q ∉ S) (h0 : marked_configuration_weight S q c T ≠ 0) :
    F.val (is_term_eval_section (marked_configuration_weight S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (is_term_eval_section T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := exists_polynomial_matrix_family (Fintype.card M) S hS q hq fun v x => e (c v x)
  have hd := F.siegel_value_le_of_polynomial_map (hA T fun x hx u hu v wed_100 => congrArg e (hc x hx u hu v wed_100)) y
  have hu : finite_product_integrality (A := Fin (Fintype.card M)) S ≠ 0 := fun h => by
    simpa [finite_product_integrality] using congrFun h fun _ => 0
  have hq' : ∀ u ∈ S, u ≠ q := fun u hu h => hq (h ▸ hu)
  have hr : BasedComparisonFamily (exists_bounded_integer_kernel_generators (marked_configuration_weight S q c T) (finite_product_integrality (A := Fin (Fintype.card M)) S))
      (variable_condition_extend S q (fun v x => e (c v x)) T) :=
    BasedComparisonFamily.sub' (fun v w => (w.1.1, if v = q then e w.1.2 else w.2)) fun w => by
      have e2 : ∀ u ∈ S, (if u = q then e (w u).1.2 else (w u).2) = (w u).2 := fun u hu =>
        by simp [hq' u hu]
      simp +contextual only [exists_bounded_integer_kernel_generators, marked_configuration_weight, variable_condition_extend, finite_product_integrality, e2, ite_true, EmbeddingLike.apply_eq_iff_eq]
      rw [ite_and]
      split_ifs <;> first | contradiction | simp
  have h1 := F.mul _ _ y h0 hu
  have h2 := F.mat_101 T (finite_product_integrality (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.eval_section_val, Fintype.card_fin] at h1 h2
  linarith [F.exists_residue_specialization hr y]

private theorem log_scaled_pow_add_one_le {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast hm.ne'))]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

private theorem tensor_comparison_of_constant_support_labels {P : Type} (F : MonotoneTensorFunctional P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S)
    (h0 : marked_configuration_weight S q c T ≠ 0) :
    F.val (is_term_eval_section (marked_configuration_weight S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (is_term_eval_section T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (Fintype.card M) := by
  classical
  refine FinitePolynomialFamilies.le_of_all_nat_mul_le_add
    (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1)) fun n => ?_
  have hp : exists_uniform_valuation_bound_of_is_algebraic n (marked_configuration_weight S q c T) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact Function.ne_iff.2 ⟨fun v _ => x v, Finset.prod_ne_zero_iff.2 fun _ _ => by simpa using hx⟩
  have hr : BasedComparisonFamily (exists_uniform_valuation_bound_of_is_algebraic n (marked_configuration_weight S q c T))
      (marked_configuration_weight S q (fun v (x : Fin n → X v) i => c v (x i)) (exists_uniform_valuation_bound_of_is_algebraic n T)) :=
    BasedComparisonFamily.sub' (fun v z => (fun i => (z i).1, fun i => (z i).2)) fun z => by
      simp only [exists_uniform_valuation_bound_of_is_algebraic, marked_configuration_weight, Fintype.prod_ite_zero, funext_iff]
      congr 1
      exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  have h := tensor_bound_of_constant_support_labels F (exists_uniform_valuation_bound_of_is_algebraic n T) y hS (c := fun v (x : Fin n → X v) i => c v (x i))
    (fun x hx u hu v wed_100 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v wed_100)
    hq (hr.local_factor_congruence hp)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, F.pow] at h
  have h3 := F.exists_residue_specialization hr y
  rw [F.pow] at h3
  have hl := mul_le_mul_of_nonneg_left (log_scaled_pow_add_one_le (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.g_nonneg_1 fun v : (insert q S : Finset V) => y v)
  linarith

theorem MonotoneTensorFunctional.tensor_value_of_common_color {P : Type} (F : MonotoneTensorFunctional P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (is_term_eval_section (fun z : ∀ v, X v × M =>
        if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (is_term_eval_section T y) + ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  change F.val (is_term_eval_section (marked_configuration_weight S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.growth_subalgebra_mono_1 fun _ ⟨v, wed_100⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, wed_100⟩
  by_cases h0 : marked_configuration_weight S q c T = 0
  · have := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
    rw [h0, F.zero]
    linarith [F.nonneg_of_invariant_approximation (is_term_eval_section T y)]
  obtain ⟨z, -⟩ := Function.ne_iff.1 h0
  have : Nonempty M := ⟨(z q).2⟩
  by_cases hq : q ∈ S
  · rw [insert_eq_of_mem hq, sub_self, zero_mul, add_zero]
    refine F.exists_residue_specialization (BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun v x => if v = q then if c v x.1 = x.2 then 1 else 0 else 1)
      (fun _ x => x.1) fun x => ?_) y
    by_cases hT : T (fun v => (x v).1) = 0
    · simp [marked_configuration_weight, hT]
    have e : (∀ u ∈ S, c u (x u).1 = (x q).2) ↔ c q (x q).1 = (x q).2 :=
      ⟨fun h => h q hq, fun h u hu => (hc _ hT u hu q hq).trans h⟩
    simp [marked_configuration_weight, e]
  · linarith [tensor_comparison_of_constant_support_labels F T y hS hc hq h0]

end Ari_102
