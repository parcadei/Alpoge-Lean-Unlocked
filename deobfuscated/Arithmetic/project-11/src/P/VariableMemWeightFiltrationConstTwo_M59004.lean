import P.MemWeightFiltrationOfLe_M38117
import P.CoordinatePowerWeightOne_M63321

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

variable {p : ℕ} [Fact p.Prime]
section prime_family_compatible_of_local
variable {K : Type} [Field K]

theorem coordinate_weight_eq_zero_of_absent {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : Mat_100 dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) : exists_ring_maps_with_nilpotent_images p a l = 0 := by
  rw [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v wed_100 => by rw [if_neg (h v wed_100), smul_zero]

theorem support_reindex_of_injective {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ} {a : Mat_100 fun _ : ι => n}
    (u e : ι) (y : Fin N → ι) (h_loc_5603 : u ≠ e) (hy : ∀ k, y k ≠ u ∧ y k ≠ e)
    (hinj : Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y)
    (h1 : exists_ring_maps_with_nilpotent_images p a u + exists_ring_maps_with_nilpotent_images p a e = p ^ j)
    (h2 : exists_ring_maps_with_nilpotent_images p a u + ∑ k, exists_ring_maps_with_nilpotent_images p a (y k) = p ^ j) (ω : ι → ℝ) (directional_polynomial_function_condition h_arg_6099 : ℝ) (h_arg_5041 : ∀ k, ω (y k) = h_arg_6099)
    (hu : ω u ≤ directional_polynomial_function_condition) (he : ω e + h_arg_6099 ≤ directional_polynomial_function_condition) : finrank_adjoin_le_card_of_galois_labels p ω a ≤ directional_polynomial_function_condition * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [adjoint_weight_one_eq_sum]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, exists_ring_maps_with_nilpotent_images p a l = 0 := fun l hl => coordinate_weight_eq_zero_of_absent fun v wed_100 h_ne_zero_17 => hl (by
    rcases hs v wed_100 with h | h | ⟨k, hk⟩
    · rw [← h_ne_zero_17, h]; exact Finset.mem_insert_self _ _
    · rw [← h_ne_zero_17, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← h_ne_zero_17, ← hk]; exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨h_loc_5603, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have lie_bracket_eq_zero_of_ne : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert lie_bracket_eq_zero_of_ne, Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [h_arg_5041]
  have hsum : (∑ k, (exists_ring_maps_with_nilpotent_images p a (y k) : ℝ)) = exists_ring_maps_with_nilpotent_images p a e := by
    have : ∑ k, exists_ring_maps_with_nilpotent_images p a (y k) = exists_ring_maps_with_nilpotent_images p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, h_arg_6099 * ((exists_ring_maps_with_nilpotent_images p a (y k) : ℝ) * p / (p : ℝ) ^ n) =
      h_arg_6099 * ((exists_ring_maps_with_nilpotent_images p a e : ℝ) * p / (p : ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (exists_ring_maps_with_nilpotent_images p a u : ℝ) + exists_ring_maps_with_nilpotent_images p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hlo_148 : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((exists_ring_maps_with_nilpotent_images p a u : ℝ) + exists_ring_maps_with_nilpotent_images p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [hlo_148]
  have hU : (0 : ℝ) ≤ exists_ring_maps_with_nilpotent_images p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ exists_ring_maps_with_nilpotent_images p a e := Nat.cast_nonneg _
  have shifted_commutator_sandwich_eq_zero := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have mul_106 := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((exists_ring_maps_with_nilpotent_images p a u : ℝ) * p / (p : ℝ) ^ n) =
      ω u * (exists_ring_maps_with_nilpotent_images p a u : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have e2 : ω e * ((exists_ring_maps_with_nilpotent_images p a e : ℝ) * p / (p : ℝ) ^ n) =
      ω e * (exists_ring_maps_with_nilpotent_images p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have spe_100 : h_arg_6099 * ((exists_ring_maps_with_nilpotent_images p a e : ℝ) * p / (p : ℝ) ^ n) =
      h_arg_6099 * (exists_ring_maps_with_nilpotent_images p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  rw [e1, e2, spe_100]
  nlinarith

theorem weight_of_vanishing_coordinate {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ}
    {a : Mat_100 fun _ : Fin (N + 1) => m + 1}
    (h0 : exists_ring_maps_with_nilpotent_images p a 0 = m * p ^ j) (hk : exists_ring_maps_with_nilpotent_images p a k.succ = p ^ j)
    (ho : ∀ k', k' ≠ k → exists_ring_maps_with_nilpotent_images p a k'.succ = 0) :
    finrank_adjoin_le_card_of_galois_labels p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [adjoint_weight_one_eq_sum, Fin.sum_univ_succ, Finset.sum_eq_single k (fun k' _ hk' => by rw [ho k' hk']; simp)
      (by simp),
    h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem singleton_weight_formula {n N : ℕ} (ω : Fin N → ℝ) (b : Mat_100 fun _ : Fin N => n) :
    finrank_adjoin_le_card_of_galois_labels p ω b = ∑ k, ω k * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {k}) b := by
  rw [adjoint_weight_one_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [adjoint_weight_one_eq_sum, Finset.sum_eq_single k (fun l _ hl => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hl]) (by simp)]
  simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]

theorem variable_mem_weight_filtration_const_two {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : RelationTerm dep) :
    (X v : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [X, mem_iff_support_weight_le]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, one_smul]

theorem variable_pow_mem_weight_filtration_2 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι => m + 1) : Pol_101 K fun _ : ι => m + 1) ^ k ∈
      weight_filtration_1 p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine mem_weight_filtration_of_le_7 (le_of_eq ?_) (pow_mem_weight_filtration_4 (variable_mem_weight_filtration_const_two ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound]
  field_simp
  ring

theorem variable_image_mem_weight_filtration_1 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) ∈ weight_filtration_1 p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, universal_witt_coeff_zero_1]
  refine mem_weight_filtration_of_le_7 (le_of_eq ?_) (variable_pow_mem_weight_filtration_2 m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
end prime_family_compatible_of_local

section absolute_value_extension_estimate
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem witt_weight_comparison (hL : polynomial_height_condition_59) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (ω : auxiliary_variable_index_1 N q d × Fin d → ℝ) (wei_121 : ℝ) (wn : Fin N → ℝ) (h0 : ω (auxiliary_variable_index_1.f670928 ρ, i) = wei_121)
    (hn : ∀ k b, ω (auxiliary_variable_index_1.n ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < packing_count N q t + 1, (augmented_witt_lift_1 p N q d t i ρ a l).coeff j ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) ω ((Fin.cases wei_121 wn : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (packing_count N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (auxiliary_variable_index_1.f670928 ρ, i)).coeff j =
        X ⟨((auxiliary_variable_index_1.f670928 ρ, i), j), hj⟩ := by
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos hj]
      try rfl
    simp only [augmented_witt_lift_1, Fin.cases_zero]
    rw [hc]
    refine mem_weight_filtration_of_le_7 (le_of_eq ?_) (variable_mem_weight_filtration_const_two ω _)
    simp only [exists_monic_division_degree_bound, h0]
  · simp only [augmented_witt_lift_1, Fin.cases_succ]
    refine mem_iff_support_weight_le.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (packing_count N q t + 1) (Fin (N - 1)) a
        (fun b => (auxiliary_variable_index_1.n ρ k b, i)) j hj a' ha'
    rw [constant_weight_scaling ω (wn k) a' (fun v
        wed_100 => by obtain ⟨b, hb⟩ := hs v wed_100; rw [← hb, hn]), hd]

theorem prime_field_multi_index_estimate (hL : polynomial_height_condition_59) (hR : multivariate_polynomial_relation_condition_1)
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (ω : auxiliary_variable_index_1 N q d × Fin d → ℝ) (directional_polynomial_function_condition h_arg_6099 : ℝ) (hy : ∀ b j, ω (auxiliary_variable_index_1.y b j, i) = h_arg_6099)
    (hu : ∀ k b, ω (auxiliary_variable_index_1.n ρ k b, i) ≤ directional_polynomial_function_condition) (he : ω (auxiliary_variable_index_1.f670928 ρ, i) + h_arg_6099 ≤ directional_polynomial_function_condition) :
    ∀ l : Fin (N + 1), ∀ j < packing_count N q t + 1, (witt_matrix_coordinate p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ a
        l).coeff j ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) ω ((Fin.cases 0 (fun _ => directional_polynomial_function_condition) : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (packing_count N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [witt_matrix_coordinate, witt_coordinate_lift_of_vector, WittCoordinateLift.map, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [witt_matrix_coordinate, WittCoordinateLift.map, Fin.cases_succ, WittVector.map_coeff]
  refine witt_coeff_mem_weight_filtration ω (fun _ => directional_polynomial_function_condition)
    {x | ∃ b, x = ((.inl (ρ, k, b) : polynomial_block_index_type N q d), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [witt_coordinate_specialization]
    refine mem_iff_support_weight_le.2 fun a' ha' => ?_
    have h_loc_5603 : ((auxiliary_variable_index_1.n ρ k b : auxiliary_variable_index_1 N q d), i) ≠ (auxiliary_variable_index_1.f670928 ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((auxiliary_variable_index_1.y b j : auxiliary_variable_index_1 N q d), i) ≠ (auxiliary_variable_index_1.n ρ k b, i) ∧
        ((auxiliary_variable_index_1.y b j : auxiliary_variable_index_1 N q d), i) ≠ (auxiliary_variable_index_1.f670928 ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((auxiliary_variable_index_1.y b j : auxiliary_variable_index_1 N q d), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (packing_count N q t + 1) N (fun j => σ i (B (h_loc_13883 ρ) k j))
      (auxiliary_variable_index_1.n ρ k b, i) (auxiliary_variable_index_1.f670928 ρ, i) (fun j => (auxiliary_variable_index_1.y b j, i)) h_loc_5603 hy' hinj j' hj' a' ha'
    exact support_reindex_of_injective _ _ _ h_loc_5603 hy' hinj hs h1 h2 ω directional_polynomial_function_condition h_arg_6099 (fun j => hy b j) (hu k b) he
  · refine mem_iff_support_weight_le.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (packing_count N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : polynomial_block_index_type N q d), i)) j hj a' ha'
    rw [constant_weight_scaling (fun _ => directional_polynomial_function_condition) directional_polynomial_function_condition a' (fun _ _ => rfl), hd]
  · intro a' ha' v wed_100
    obtain ⟨hs, _⟩ := hL p (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (packing_count N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : polynomial_block_index_type N q d), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v wed_100
    exact ⟨b, hb.symm⟩

theorem matrix_evaluation_of_weight_bound (hL : polynomial_height_condition_59) {m N : ℕ}
    (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P ∈ weighted_polynomial_subspace p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 D) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => m + 1) (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) m N ChainMatrixConditions) P ∈
      weighted_polynomial_subspace p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 D := by
  have h := weighted_subspace_eval (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) m N ChainMatrixConditions) (c := 1) (fun l j hj => mem_weighted_polynomial_subspace_iff.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (PrimeLocalAnalysis.padic_matrix_set_transform p) (Fin N) (m + 1) (Fin N) (fun j => ChainMatrixConditions l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem witt_successor_specialization (hS : polynomial_growth_condition_9) {m N : ℕ}
    {P' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P' ∈ weighted_polynomial_subspace p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 D) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => m + 1) (polynomial_atlas_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) m N) P' ∈
      weighted_polynomial_subspace p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((m + 1) * D) :=
  weighted_subspace_eval (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1)
      (polynomial_atlas_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) m N)
    (c := (m + 1 : ℝ)) (fun k j hj => mem_weighted_polynomial_subspace_iff.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (PrimeLocalAnalysis.padic_matrix_set_transform p) m N k j hj a ha
      rw [weight_of_vanishing_coordinate 1 k h0 hk ho]
      simp) hP

theorem eval_of_mem_shifted_filtration (hS : polynomial_growth_condition_9) {m N : ℕ} (ω' : Fin (N + 1) → ℝ)
    {P' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => m + 1} {constantZero_1 : ℝ}
    (hP : P' ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) constantZero_1) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => m + 1) (polynomial_atlas_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) m N) P' ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) ω' constantZero_1 :=
  weight_filtration_reindex ω' _ (polynomial_atlas_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) m N) (fun k j hj => mem_iff_support_weight_le.2 fun a ha => by
    obtain ⟨h0, hk, ho⟩ := hS p (PrimeLocalAnalysis.padic_matrix_set_transform p) m N k j hj a ha
    exact le_of_eq (weight_of_vanishing_coordinate ω' k h0 hk ho)) hP
end absolute_value_extension_estimate

section low
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem witt_matrix_coordinate_estimate (hL : polynomial_height_condition_59) (hR : multivariate_polynomial_relation_condition_1)
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1)
    (ω : auxiliary_variable_index_1 N q d × Fin d → ℝ) (wei_121 : ℝ) (wn : Fin N → ℝ) (directional_polynomial_function_condition h_arg_6099 h_arg_251 constantZero_1 : ℝ)
    (h0 : ω (auxiliary_variable_index_1.f670928 ρ, i) = wei_121) (hn : ∀ k b, ω (auxiliary_variable_index_1.n ρ k b, i) = wn k)
    (hy : ∀ b j, ω (auxiliary_variable_index_1.y b j, i) = h_arg_6099)
    (hu : ∀ k, wn k ≤ directional_polynomial_function_condition) (he : wei_121 + h_arg_6099 ≤ directional_polynomial_function_condition) (hWr : 0 ≤ directional_polynomial_function_condition)
    (stable_subspace_of_commuting_span : ∀ l, h_arg_251 ≤ (Fin.cases wei_121 wn : Fin (N + 1) → ℝ) l) (weight_difference_bound : h_arg_251 ≤ directional_polynomial_function_condition)
    (hQ : matrix_atlas_transform p N q d t σ B i (h_loc_13883 ρ) P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (Fin.cases wei_121 wn : Fin (N + 1) → ℝ) constantZero_1) :
    witt_matrix_coordinate_1 p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ a P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) ω
        (constantZero_1 + (directional_polynomial_function_condition - h_arg_251)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := weight_filtration_reindex ω _ (augmented_witt_lift_1 p N q d t i ρ a)
    (witt_weight_comparison N q d t hL i ρ a ω wei_121 wn h0 hn) (derivative_mem_weight_filtration_2 I hQ)
  have hm : (monomial I 1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin (N + 1) => packing_count N q t + 1) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (Fin.cases 0 (fun _ => directional_polynomial_function_condition) : Fin (N + 1) → ℝ)
        (finrank_adjoin_le_card_of_galois_labels p (Fin.cases 0 (fun _ => directional_polynomial_function_condition) : Fin (N + 1) → ℝ) I) :=
    mem_iff_support_weight_le.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := weight_filtration_reindex ω _ (witt_matrix_coordinate p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ a)
    (prime_field_multi_index_estimate N q d t hL hR σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ a ω directional_polynomial_function_condition h_arg_6099 hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine mem_weight_filtration_of_le_7 ?_ (mul_mem_weight_filtration_add_2 h1 h2)
  have hI0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
  have hlo : h_arg_251 * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ finrank_adjoin_le_card_of_galois_labels p (Fin.cases wei_121 wn : Fin (N + 1) → ℝ) I := by
    rw [← constant_weight_scaling (fun _ => h_arg_251) h_arg_251 I (fun _ _ => rfl)]
    exact adjoint_bound_mono stable_subspace_of_commuting_span I
  have hhi : finrank_adjoin_le_card_of_galois_labels p (Fin.cases 0 (fun _ => directional_polynomial_function_condition) : Fin (N + 1) → ℝ) I ≤ directional_polynomial_function_condition * finrank_adjoin_le_card_of_galois_labels p 1 I := by
    rw [← constant_weight_scaling (fun _ => directional_polynomial_function_condition) directional_polynomial_function_condition I (fun _ _ => rfl)]
    refine adjoint_bound_mono (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith
end low

section term
variable (N q d t u : ℕ) {R : Type} [CommRing R]

variable (p) in
def automorphy_coefficient_data (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1) :
    weight_filtration_index_type p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ cn ρ) *
    X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ₀, i)) ^ (p ^ packing_count N q t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W) *
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (auxiliary_variable_index_1.n' ρ₀, i)) ^ packing_degree_bound_1 N q d t *
    witt_matrix_coordinate_1 p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ a P

theorem normalized_weight_sub_eq {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem witt_matrix_weight_bound (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (i ρ₀ : Fin d)
    (cn : Fin d → ℕ) (W : ℕ) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1) (ω : auxiliary_variable_index_1 N q d × Fin d → ℝ)
    (wei_121 wn polar_bilinear_form : ℝ) (h0 : ∀ ρ, ω (auxiliary_variable_index_1.f670928 ρ, i) = wei_121) (hn : ω (auxiliary_variable_index_1.n' ρ₀, i) = wn)
    (hei_109 : witt_matrix_coordinate_1 p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ a P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) ω polar_bilinear_form)
    (hsum : ∑ ρ, cn ρ = lie_derivation_defects N q d t * packing_degree_bound_1 N q d t) :
    automorphy_coefficient_data p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ cn W a P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) ω
      (((lie_derivation_defects N q d t * packing_degree_bound_1 N q d t : ℕ) - cn ρ₀ : ℝ) * wei_121 +
        ((p ^ packing_count N q t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W : ℕ) :
            ℝ) * (wei_121 / (p : ℝ) ^ packing_count N q t) +
        packing_degree_bound_1 N q d t * wn + polar_bilinear_form) := by
  have h1 := prod_pow_mem_weight_filtration ω (Finset.univ.erase ρ₀)
    (fun ρ => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.f670928 ρ, i)))
    cn (fun ρ => ω (auxiliary_variable_index_1.f670928 ρ, i)) (fun ρ _ => variable_image_mem_weight_filtration_1 (packing_count N q t) ω _)
  have h2 := variable_pow_mem_weight_filtration_2 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t) ω
      (auxiliary_variable_index_1.f670928 ρ₀, i)
    (p ^ packing_count N q t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W)
  have h3 := pow_mem_weight_filtration_4 (variable_image_mem_weight_filtration_1 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d)
      (packing_count N q t) ω (auxiliary_variable_index_1.n' ρ₀, i)) (packing_degree_bound_1 N q d t)
  refine mem_weight_filtration_of_le_7 (le_of_eq ?_) (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 h1 h2) h3) hei_109)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
      ((lie_derivation_defects N q d t * packing_degree_bound_1 N q d t : ℕ) : ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
        ((lie_derivation_defects N q d t * packing_degree_bound_1 N q d t : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]
  try push_cast
  try ring
end term

section h_arg_2175
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem transform_variable_eq_prime_pow {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι =>
            m + 1) ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, universal_witt_coeff_zero_1, Nat.add_sub_cancel]
  try rfl

theorem witt_eval_coordinate (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) -
            (∑ ρ, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (X (auxiliary_variable_index_1.f670928 ρ, i))) ^
              lie_derivation_defects N q d t * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                  (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
        (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) := by
  have h := multivariate_degree_condition_holds N q d t u p R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (.inr (.inr (.inl 0))) i
      (one_le_pairing_bound N q d t u)
  simpa [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, map_sub, map_mul, map_pow, map_sum, rename_X, map_X] using h

theorem indexed_disjoint_average_bound (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.n' ρ, i)) -
            disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.f670928 ρ, i)) *
              disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
        (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) := by
  have h := multivariate_degree_condition_holds N q d t u p R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (.inr (.inl ρ)) i
      (one_le_pairing_bound N q d t u)
  simpa [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, map_sub, map_mul, rename_X, map_X] using h
end h_arg_2175

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
