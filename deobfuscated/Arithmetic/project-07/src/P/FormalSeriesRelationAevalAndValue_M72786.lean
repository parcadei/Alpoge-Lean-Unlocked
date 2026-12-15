module
public import P.FgAdjoinAndIsTranscendenceBasis_M24844

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem value_mul_and_algebra_map (hV : ded_100) (O : poi_100 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, value_1 O (x + y) = value_1 O x + value_1 O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, value_1 O (x * y) = value_1 O x * value_1 O y) ∧
    ∀ c : F, value_1 O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

private theorem formal_series_relation_aeval_and_value (hV : ded_100) (O : poi_100 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ value_1 O (aeval t p) = p.eval (value_1 O t) := by
  obtain ⟨log_height_add_le_of_finrank_le, hmul, hc⟩ := value_mul_and_algebra_map hV O
  have ten_101 : ∀ n : ℕ, t ^ n ∈ O.1 ∧ value_1 O (t ^ n) = value_1 O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, log_height_add_le_of_finrank_le _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (ten_101 n).1, by rw [hmul _ ha _ (ten_101 n).1, hc, (ten_101 n).2]⟩

private theorem function_field_specialization (hV : ded_100) (O : poi_100 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_1 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_1 O (f i) := by
  classical
  obtain ⟨log_height_add_le_of_finrank_le, -, hc⟩ := value_mul_and_algebra_map hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [log_height_add_le_of_finrank_le _ (hf a) _ ih.1, ih.2]⟩

private theorem dual_basis_regular (hV : ded_100) (𝓑 : Med_100 F K) (O : poi_100 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (h_loc_16134 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    value_1 O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (iterated_derivative_numerator_1 𝓑.m 𝓑.table l k a).eval (value_1 O 𝓑.t) * value_1 O (𝓑.ω a)) /
        (field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := value_mul_and_algebra_map hV O
  have h_loc_11490 : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact h_loc_16134 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  obtain ⟨hδ, h_le_4695⟩ := formal_series_relation_aeval_and_value hV O ht (field_auxiliary_poly 𝓑.m 𝓑.table)
  have h_mem_1783 : ∀ n : ℕ, aeval 𝓑.t (field_auxiliary_poly 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      value_1 O (aeval 𝓑.t (field_auxiliary_poly 𝓑.m 𝓑.table) ^ n) =
        (field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := formal_series_relation_aeval_and_value hV O ht (field_auxiliary_poly 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have h_loc_5629 : ∀ a, aeval 𝓑.t (iterated_derivative_numerator_1 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (formal_series_relation_aeval_and_value hV O ht _).1 (hω a)
  have h := congrArg (value_1 O) (iterated_derivative_basis_expansion 𝓑 l k)
  rw [hmul _ (h_mem_1783 (k + 1)).1 _ (h_loc_11490 k), (h_mem_1783 (k + 1)).2,
    (function_field_specialization hV O Finset.univ _ h_loc_5629).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (formal_series_relation_aeval_and_value hV O ht _).1 _ (hω a), (formal_series_relation_aeval_and_value hV O ht _).2]

end Values

theorem number_field_polynomial_bound_24 : arithmetic_polynomial_bound_condition := by
  intro hV G G' hL hR F K _ _ _ _ 𝓑 P₀ y g H O hS hP l k
  obtain ⟨derivation_mem_2, hdisc, h_ne_126⟩ := hP
  obtain ⟨h_mem_1748, h_le_1525⟩ := h_ne_126 𝓑.t (Or.inl rfl)
  have hω : ∀ a, 𝓑.ω a ∈ O.1 ∧ ht (value_1 O (𝓑.ω a)) ≤ H := fun a =>
    h_ne_126 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have h_loc_16134 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (h_ne_126 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hH : 0 ≤ H := (ht_nonneg_of_number_field _).trans h_le_1525
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.transition_compatibility l l' a h
      have := hS.degree_le_card_standard_monomials l
      have := hS.degree_le_card_standard_monomials l'
      omega
  rw [dual_basis_regular hV 𝓑 O derivation_mem_2 h_mem_1748 (fun a => (hω a).1) h_loc_16134 hdisc l k]
  refine (basis_bound_of_table_bounds hL.1 𝓑.m 𝓑.table g H (value_1 O 𝓑.t)
    (fun a => value_1 O (𝓑.ω a)) hm hd hS.table h_le_1525 (fun a => (hω a).2) l k).trans ?_
  gcongr
  exact_mod_cast hL.2 (g + k)

end Corollaries_1.Curves_1
