import P.IsPolynomialMap_M46160
import P.TruncateEqIffCoeffEq_M14500

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace binary_form_membership

section projective_valuation_matrix_condition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem one_mem_weight_filtration_zero_1 (ω : ι → ℝ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

theorem mem_weight_filtration_mono_2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem fin_prod_mem_weight_filtration_mul {σ : Type} (s : Finset σ) (f : σ → Pol_101 K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ weight_filtration_1 p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ weight_filtration_1 p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using one_mem_weight_filtration_zero_1 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weight_filtration_add_2 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem map_homogeneous_mem_weight_filtration {σ : Type} (φ : MvPolynomial σ K →ₐ[K] Pol_101 K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ weight_filtration_1 p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ weight_filtration_1 p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← exists_weighted_homogeneous_monic_relation, Finset.sum_mul]
  exact fin_prod_mem_weight_filtration_mul _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_weight_filtration_4 (hX i) (e i)

omit [Fact p.Prime] in
theorem weight_single_1 (ω : ι → ℝ) (v : RelationTerm dep) (k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v k) = k * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem lifted_variable_mem_weight_filtration_one (ω : ι → ℝ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) ∈ weight_filtration_1 p (fun _ : ι => m + 1) K ω (ω l) := by
  have wed_100 : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), wed_100⟩ : RelationTerm (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [disjoint_average_norm_dist_bounds, aeval_X, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) wed_100]
    rfl
  rw [e]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (weight_single_1 (p := p) ω _ _).trans ?_
  simp only [exists_monic_division_degree_bound, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end projective_valuation_matrix_condition

section DifferentialExactness
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem multi_index_average_norm_bound (ω : SevenIndexConstraint r × Fin d → ℝ) {M : ℝ} (h : Fin d → MvPolynomial (Fin 2) K) {δ : ℕ}
    (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ≤ M) (hb : ω (SevenIndexConstraint.exists_common_polynomial_denominator, i) ≤ M) :
    disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (enlarged_index_coordinate_polynomial K d r h i) ∈ weight_filtration_1 p (polynomial_multi_index d r m) K ω (δ * M) := by
  refine map_homogeneous_mem_weight_filtration
    ((disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K).comp (aeval ![X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i), X (SevenIndexConstraint.exists_common_polynomial_denominator, i)])) ?_ hh
  intro k
  fin_cases k
  · simpa using mem_weight_filtration_mono_2 ha (lifted_variable_mem_weight_filtration_one (p := p) (K := K) (m := m) ω (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i))
  · simpa using mem_weight_filtration_mono_2 hb (lifted_variable_mem_weight_filtration_one (p := p) (K := K) (m := m) ω (SevenIndexConstraint.exists_common_polynomial_denominator, i))

theorem denominator_average_norm_bound (ω : SevenIndexConstraint r × Fin d → ℝ) {M : ℝ} (mem_of_pow_mem_2 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K)
    {δ : ℕ} (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ≤ M)
    (hb : ω (SevenIndexConstraint.exists_common_polynomial_denominator, i) ≤ M) :
    disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (indexed_bivariate_polynomial_1 K d r mem_of_pow_mem_2 h i) ∈
      weight_filtration_1 p (polynomial_multi_index d r m) K ω (((mem_of_pow_mem_2 : ℝ) + δ) * M) := by
  rw [indexed_bivariate_polynomial_1, map_mul, map_pow]
  refine mem_weight_filtration_mono_2 (le_of_eq (by ring)) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (mem_weight_filtration_mono_2 ha
    (lifted_variable_mem_weight_filtration_one (p := p) (K := K) (m := m) ω (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i))) mem_of_pow_mem_2) (multi_index_average_norm_bound ω h i hh ha hb))

theorem coordinate_mem_weight_filtration (ω : SevenIndexConstraint r × Fin d → ℝ) {M : ℝ} (mem_of_pow_mem_2 E : ℕ) (δ : Fin d → ℕ) (i : Fin d)
    (ha : ∀ i', ω (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i') ≤ M) :
    disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (distinguished_coordinate_monomial K d r mem_of_pow_mem_2 E δ i) ∈
      weight_filtration_1 p (polynomial_multi_index d r m) K ω (((mem_of_pow_mem_2 : ℝ) + δ i) * M + E * (((d : ℝ) - 1) * M)) := by
  rw [distinguished_coordinate_monomial, map_mul, map_pow, map_pow, map_prod]
  have hP := fin_prod_mem_weight_filtration_mul (p := p) (Finset.univ.erase i)
    (fun i' => disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i'))) (fun _ => M)
    fun i' _ => mem_weight_filtration_mono_2 (ha i') (lifted_variable_mem_weight_filtration_one (p := p) (K := K) (m := m) ω (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i'))
  have hd : 1 ≤ d := Fin.pos i
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one] at hP
  have H := mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (mem_weight_filtration_mono_2 (ha i) (lifted_variable_mem_weight_filtration_one (p := p) (K := K) (m := m) ω (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i)))
    (mem_of_pow_mem_2 + δ i)) (pow_mem_weight_filtration_4 hP E)
  refine mem_weight_filtration_mono_2 (le_of_eq ?_) H
  push_cast
  ring

theorem sum_fin_filter_lt_eq_range {j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_filtered_constants_eq_mul {j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ =>
    show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
      split_ifs <;> first | omega | simp]
  simp

theorem homogeneous_weight_estimate_1 (ω : SevenIndexConstraint r × Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) (mem_of_pow_mem_2 κ : ℕ) (E : ℕ → ℕ)
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (hh : ∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ)
    (ha : ∀ i, ω (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ≤ M) (hb : ∀ i, ω (SevenIndexConstraint.exists_common_polynomial_denominator, i) ≤ M) {j : ℕ} (hj : j ≤ d) :
    disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (auxiliary_coefficient_polynomial_1 K d r mem_of_pow_mem_2 E h δ j) ∈ weight_filtration_1 p (polynomial_multi_index d r m) K ω
      (((d : ℝ) * ((mem_of_pow_mem_2 : ℝ) + κ) + ((d : ℝ) - 1) * ∑ i ∈ Finset.range j, (E (i + 1) : ℝ)) * M) := by
  have hδ : ∀ i, ((mem_of_pow_mem_2 : ℝ) + δ i) * M ≤ ((mem_of_pow_mem_2 : ℝ) + κ) * M := fun i =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left (hh i).2 mem_of_pow_mem_2) hM
  rw [auxiliary_coefficient_polynomial_1, map_mul, map_prod, map_prod]
  have h1 := fin_prod_mem_weight_filtration_mul (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (indexed_bivariate_polynomial_1 K d r mem_of_pow_mem_2 h i)) (fun _ => ((mem_of_pow_mem_2 : ℝ) + κ) * M)
    fun i _ => mem_weight_filtration_mono_2 (hδ i) (denominator_average_norm_bound ω mem_of_pow_mem_2 h i (hh i).1 (ha i) (hb i))
  have h2 := fin_prod_mem_weight_filtration_mul (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (distinguished_coordinate_monomial K d r mem_of_pow_mem_2 (E ((i : ℕ) + 1)) δ i))
    (fun i => ((mem_of_pow_mem_2 : ℝ) + κ) * M + (E ((i : ℕ) + 1) : ℝ) * (((d : ℝ) - 1) * M))
    fun i _ => mem_weight_filtration_mono_2 (add_le_add_left (hδ i) _) (coordinate_mem_weight_filtration ω mem_of_pow_mem_2 (E ((i : ℕ) + 1)) δ i ha)
  refine mem_weight_filtration_mono_2 (le_of_eq ?_) (mul_mem_weight_filtration_add_2 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, sum_filtered_constants_eq_mul,
    sum_fin_filter_lt_eq_range hj (fun i => (E (i + 1) : ℝ) * (((d : ℝ) - 1) * M)), ← Finset.sum_mul]
  ring

end DifferentialExactness

theorem geometric_stage_le_theta_table_size {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j + 1 ≤ d) :
    d * (lifting_degree_bound q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), geometric_stage_bound d q s l m κ (i + 1) ≤
      theta_table_size d q r s l m κ := by
  set P := (8 * d) ^ d * arithmetic_growth_bound_1 q s l m κ with h_loc_20177
  have ten_101 : 1 ≤ (8 * d) ^ d := Nat.one_le_pow _ _ (by omega)
  have hK : lifting_degree_bound q s l m + κ ≤ P := by
    have : lifting_degree_bound q s l m + κ ≤ arithmetic_growth_bound_1 q s l m κ := by unfold arithmetic_growth_bound_1; omega
    exact this.trans (Nat.le_mul_of_pos_left _ ten_101)
  have h_loc_5629 : ∀ i ∈ Finset.range (j + 1), geometric_stage_bound d q s l m κ (i + 1) ≤ P := fun i hi => by
    have hi' : i + 1 ≤ d := by have := Finset.mem_range.1 hi; omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi')
  have hS : ∑ i ∈ Finset.range (j + 1), geometric_stage_bound d q s l m κ (i + 1) ≤ d * P := by
    refine (Finset.sum_le_card_nsmul _ _ _ h_loc_5629).trans ?_
    rw [Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hj
  have hlast : geometric_stage_bound d q s l m κ (d + 1) = 8 * d * P := by
    simp only [geometric_stage_bound, h_loc_20177, pow_succ]
    ring
  have hqr : 1 ≤ q * r ^ 4 := Nat.mul_le_mul hq (Nat.one_le_pow _ _ (by omega))
  have h_loc_15676 : 100 * d * q * r ^ 4 * geometric_stage_bound d q s l m κ (d + 1) ≤ theta_table_size d q r s l m κ := by
    unfold theta_table_size
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hsub : (d - 1) * ∑ i ∈ Finset.range (j + 1), geometric_stage_bound d q s l m κ (i + 1) ≤ d * (d * P) :=
    Nat.mul_le_mul (Nat.sub_le d 1) hS
  have hdP : d * P + d * (d * P) ≤ 100 * d * q * r ^ 4 * (8 * d * P) := by
    have e1 : d * P ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have e2 : d * (d * P) ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have spe_100 : 2 * (d * (8 * d * P)) ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) :=
      Nat.mul_le_mul_right _ (by omega)
    calc d * P + d * (d * P) ≤ 2 * (d * (8 * d * P)) := by omega
      _ ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) := spe_100
      _ = 100 * d * q * r ^ 4 * (8 * d * P) := by ring
  rw [hlast] at h_loc_15676
  calc d * (lifting_degree_bound q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), geometric_stage_bound d q s l m κ (i + 1)
      ≤ d * P + d * (d * P) := Nat.add_le_add (Nat.mul_le_mul_left _ hK) hsub
    _ ≤ _ := hdP.trans h_loc_15676

end binary_form_membership

open binary_form_membership in
theorem binary_form_membership_1 : binary_form_membership := by
  intro q s l m κ d r hd hq hr p _ K _ h δ hh τ hτ j hj1 h_loc_2026
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have H := homogeneous_weight_estimate_1 (p := p) (K := K) (r := r) (m := m) (1 : SevenIndexConstraint r × Fin d → ℝ) zero_le_one
      (lifting_degree_bound q s l m) κ (geometric_stage_bound d q s l m κ) h δ hh (fun _ => le_rfl) (fun _ => le_rfl) h_loc_2026
    refine mem_weight_filtration_mono_2 ?_ H
    have hN := geometric_stage_le_theta_table_size (s := s) (l := l) (m := m) (κ := κ) hd hq hr (j := j) h_loc_2026
    have hR : ((d * (lifting_degree_bound q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), geometric_stage_bound d q s l m κ (i + 1) : ℕ) :
        ℝ) ≤ (theta_table_size d q r s l m κ : ℝ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub hd] at hR
    linarith
  · have hM : 0 ≤ family_evaluation q r τ := (hτ _).trans (le_max_left _ _)
    have H := homogeneous_weight_estimate_1 (p := p) (K := K) (d := d) (r := r) (m := m) (fun x => τ x.1) hM
      (lifting_degree_bound q s l m) κ (geometric_stage_bound d q s l m κ) h δ hh (fun _ => le_max_left _ _)
      (fun _ => (le_max_left _ _).trans (le_max_right _ _)) h_loc_2026
    refine mem_weight_filtration_mono_2 (le_of_eq ?_) H
    simp only [recursive_weight_bound_1]

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
