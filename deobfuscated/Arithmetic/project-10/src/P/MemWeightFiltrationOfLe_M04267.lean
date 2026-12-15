import P.MappedPolynomialMemWittRelationSpan_M63488
import P.ConfigurationSubgroupMono_M54125
import P.TruncateEqIffCoeffEq_M14500

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem one_mem_weight_filtration_zero (ω : ι → ℝ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

theorem mem_weight_filtration_of_le_2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem prod_mem_weight_filtration_1 {σ : Type} (s : Finset σ) (f : σ → Pol_101 K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ weight_filtration_1 p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ weight_filtration_1 p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using one_mem_weight_filtration_zero (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weight_filtration_add_2 (h a (Finset.mem_insert_self a s)) (ih fun i enlarged_index_coordinate_polynomial => h i (Finset.mem_insert_of_mem enlarged_index_coordinate_polynomial))

theorem homogeneous_image_mem_weight_filtration {σ : Type} (φ : MvPolynomial σ K →ₐ[K] Pol_101 K dep) {ω : ι → ℝ} {M : ℝ}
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
  exact prod_mem_weight_filtration_1 _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_weight_filtration_4 (hX i) (e i)

omit [Fact p.Prime] in
theorem weight_single_eq (ω : ι → ℝ) (v : RelationTerm dep) (k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v k) = k * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem variable_image_mem_weight_filtration (ω : ι → ℝ) (l : ι) :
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
  refine (weight_single_eq (p := p) ω _ _).trans ?_
  simp only [exists_monic_division_degree_bound, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end gen

section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem indexed_coordinate_mem_filtration (ω : IntegralLieBracketBasis r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (IntegralLieBracketBasis.a, i) ≤ M) (hc : ω (IntegralLieBracketBasis.c, i) ≤ M) :
    disjoint_average_norm_dist_bounds p (presentation_degree d r m) K (enlarged_index_coordinate_polynomial K d r h i) ∈ weight_filtration_1 p (presentation_degree d r m) K ω (δ * M) := by
  refine homogeneous_image_mem_weight_filtration ((disjoint_average_norm_dist_bounds p (presentation_degree d r m) K).comp (aeval ![X (IntegralLieBracketBasis.a, i), X (IntegralLieBracketBasis.c, i) - X (IntegralLieBracketBasis.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using mem_weight_filtration_of_le_2 ha (variable_image_mem_weight_filtration (p := p) (K := K) (m := m) ω (IntegralLieBracketBasis.a, i))
  · simpa using Submodule.sub_mem _ (mem_weight_filtration_of_le_2 hc (variable_image_mem_weight_filtration (p := p) (K := K) (m := m) ω (IntegralLieBracketBasis.c, i)))
      (mem_weight_filtration_of_le_2 ha (variable_image_mem_weight_filtration (p := p) (K := K) (m := m) ω (IntegralLieBracketBasis.a, i)))

theorem presentation_weight_bound (ω : IntegralLieBracketBasis r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    disjoint_average_norm_dist_bounds p (presentation_degree d r m) K (distinguished_coordinate_monomial K d r κ δ i) ∈ weight_filtration_1 p (presentation_degree d r m) K ω
      (δ * ω (IntegralLieBracketBasis.c, i) + (coordinate_offset d κ i : ℝ) * (ω (IntegralLieBracketBasis.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (IntegralLieBracketBasis.c, i'))) := by
  simp only [distinguished_coordinate_monomial, map_mul, map_pow, map_prod]
  have hP := prod_mem_weight_filtration_1 (p := p) (Finset.univ.erase i) (fun i' => disjoint_average_norm_dist_bounds p (presentation_degree d r m) K (X (IntegralLieBracketBasis.c, i')))
    (fun i' => ω (IntegralLieBracketBasis.c, i')) fun i' _ => variable_image_mem_weight_filtration (p := p) (K := K) (m := m) ω (IntegralLieBracketBasis.c, i')
  have := mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (variable_image_mem_weight_filtration (p := p) (K := K) (m := m) ω (IntegralLieBracketBasis.c, i)) δ)
    (pow_mem_weight_filtration_4 (variable_image_mem_weight_filtration (p := p) (K := K) (m := m) ω (IntegralLieBracketBasis.m, i)) (coordinate_offset d κ i))) (pow_mem_weight_filtration_4 hP (coordinate_offset d κ i))
  convert this using 2
  ring

theorem sum_fin_filter_lt_eq_sum_range {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_const_erase {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

theorem sum_const_partition_eq {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp

theorem weighted_polynomial_estimate (ω : IntegralLieBracketBasis r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (IntegralLieBracketBasis.a, i) ≤ M) (hc : ∀ i, ω (IntegralLieBracketBasis.c, i) ≤ M)
    (hE : ∀ i, ω (IntegralLieBracketBasis.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (IntegralLieBracketBasis.c, i') ≤ E) (j : ℕ) :
    disjoint_average_norm_dist_bounds p (presentation_degree d r m) K (auxiliary_coefficient_polynomial_1 K d r h κ δ j) ∈ weight_filtration_1 p (presentation_degree d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (coordinate_offset d κ i : ℝ)) := by
  rw [auxiliary_coefficient_polynomial_1, map_mul, map_prod, map_prod]
  have h1 := prod_mem_weight_filtration_1 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => disjoint_average_norm_dist_bounds p (presentation_degree d r m) K (enlarged_index_coordinate_polynomial K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => indexed_coordinate_mem_filtration ω h hh i (ha i) (hc i)
  have h2 := prod_mem_weight_filtration_1 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => disjoint_average_norm_dist_bounds p (presentation_degree d r m) K (distinguished_coordinate_monomial K d r κ δ i)) (fun i => (δ : ℝ) * M + (coordinate_offset d κ i : ℝ) * E)
    fun i _ => mem_weight_filtration_of_le_2 (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (presentation_weight_bound ω κ δ i)
  refine mem_weight_filtration_of_le_2 (le_of_eq ?_) (mul_mem_weight_filtration_add_2 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, sum_const_partition_eq, ← Finset.sum_mul]
  ring

end F

theorem polynomial_filtration_property : coefficient_mem_weight_filtration_condition := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 h_loc_2026
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (coordinate_offset d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (configuration_permutation_subgroup d κ (k + 1) : ℝ) :=
    sum_fin_filter_lt_eq_sum_range h_loc_2026 (fun k => (configuration_permutation_subgroup d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := weighted_polynomial_estimate (p := p) (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (r := r) (m := m) (1 : IntegralLieBracketBasis r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [sum_const_erase hd]; linarith) (j + 1)
    refine mem_weight_filtration_of_le_2 ?_ H
    rw [hsum]
    have h1 := configuration_permutation_subgroup_mono hd κ (j + 1)
    have h2 := configuration_subgroup_mono hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := configuration_subgroup_lower_bound hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * configuration_permutation_subgroup d κ (d + 1) ≤ pow_mul_unit_identity d r s l m κ := by
      have abv_100 : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1)) abv_100
      unfold pow_mul_unit_identity
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), configuration_permutation_subgroup d κ (k + 1) ≤ pow_mul_unit_identity d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), configuration_permutation_subgroup d κ (k + 1) : ℕ) : ℝ) ≤ (pow_mul_unit_identity d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ IntegralLieBracketBasis.a) (max (τ IntegralLieBracketBasis.b) (τ IntegralLieBracketBasis.c)) := (hτ _).trans (le_max_left _ _)
    have H := weighted_polynomial_estimate (p := p) (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ IntegralLieBracketBasis.a) (max (τ IntegralLieBracketBasis.b) (τ IntegralLieBracketBasis.c))) (E := ((d : ℝ) - 1) * τ IntegralLieBracketBasis.c + τ IntegralLieBracketBasis.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [sum_const_erase hd i]; linarith) (j + 1)
    refine mem_weight_filtration_of_le_2 ?_ H
    simp only [recursive_weight_bound]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ IntegralLieBracketBasis.a) (max (τ IntegralLieBracketBasis.b) (τ IntegralLieBracketBasis.c)) ≤ d * κ * max (τ IntegralLieBracketBasis.a) (max (τ IntegralLieBracketBasis.b) (τ IntegralLieBracketBasis.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith

end w_arith.A
