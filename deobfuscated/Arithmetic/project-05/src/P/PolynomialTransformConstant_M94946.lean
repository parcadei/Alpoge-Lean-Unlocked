module
public import P.MemWeightFiltrationMono_M94974

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith PolynomialRelations_9

private theorem scaled_polynomial_degree_estimate {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * kappa_sum_fourth_power N q d t ≤ kappa22_1 N q d t u ∧
    d * (kappa12_1 N q d t + kappa_sum_fourth_power N q d t) ≤ kappa22_1 N q d t u ∧
    d * (kappa12_1 N q d t + kappa14_1 N q d t + kappa_sum_fourth_power N q d t) + d * parameter_size_bound N (kappa10_1 N q t) (kappa14_1 N q d t) +
      d * kappa16_1 N q d t ≤ half_kappa_bound N q d t u ∧
    d * ((N + 1) * kappa16_1 N q d t) + d * (kappa12_1 N q d t + kappa16_1 N q d t) ≤ half_kappa_bound N q d t u ∧
    kappa16_1 N q d t ≤ kappa22_1 N q d t u ∧ kappa5_1 N t ≤ kappa22_1 N q d t u ∧ 1 ≤ kappa22_1 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + kappa10_1 N q t + kappa5_1 N t + kappa11_1 N q d t + kappa12_1 N q d t + kappa13_1 N q d t + kappa15_1 N q t +
    kappa14_1 N q d t + kappa16_1 N q d t + kappa17_1 N q d t u + recursive_packing_bound N q d t u (d + 1) + kappa19_1 N q d t u (d + 1) +
    kappa21_1 N q d t + kappa20_1 N q t + 10 := ⟨_, rfl⟩
  have hk : kappa22_1 N q d t u = S ^ 8 := by rw [hS]; rfl
  have h_le_515 : half_kappa_bound N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h_le_5725 : 10 ≤ S := by omega
  have h_le_7064 : N ≤ S := by omega
  have h_mem_842 : d ≤ S := by omega
  have hTS : kappa12_1 N q d t ≤ S := by omega
  have h_mem_2232 : kappa14_1 N q d t ≤ S := by omega
  have h_loc_18710 : kappa16_1 N q d t ≤ S := by omega
  have h_loc_8925 : kappa10_1 N q t ≤ S := by omega
  have hrS : kappa5_1 N t ≤ S := by omega
  have hA1 : 1 ≤ kappa11_1 N q d t := by unfold kappa11_1; omega
  have nor_101 : kappa12_1 N q d t * (kappa13_1 N q d t + 1) ≤ kappa17_1 N q d t u := by
    unfold kappa17_1
    have h1 : kappa12_1 N q d t * (kappa13_1 N q d t + 1) ≤
        2 * kappa12_1 N q d t * (2 * kappa11_1 N q d t * kappa13_1 N q d t + 2 * kappa11_1 N q d t) + kappa12_1 N q d t +
          2 * kappa16_1 N q d t * N := by
      have h_le_8729 : kappa13_1 N q d t ≤ 2 * kappa11_1 N q d t * kappa13_1 N q d t + 2 * kappa11_1 N q d t := by
        have : kappa13_1 N q d t ≤ kappa11_1 N q d t * kappa13_1 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : kappa12_1 N q d t * (kappa13_1 N q d t + 1) ≤
          kappa12_1 N q d t * (2 * kappa11_1 N q d t * kappa13_1 N q d t + 2 * kappa11_1 N q d t) + kappa12_1 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h_le_8729) _
      have h_loc_23523 : kappa12_1 N q d t * (2 * kappa11_1 N q d t * kappa13_1 N q d t + 2 * kappa11_1 N q d t) ≤
          2 * kappa12_1 N q d t * (2 * kappa11_1 N q d t * kappa13_1 N q d t + 2 * kappa11_1 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : kappa12_1 N q d t * (kappa13_1 N q d t + 1) + kappa14_1 N q d t + kappa15_1 N q t + kappa20_1 N q t + 4 ≤ S := by omega
  have h_loc_11972 : kappa_sum_fourth_power N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have noe_100 : parameter_size_bound N (kappa10_1 N q t) (kappa14_1 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : kappa2_1 (kappa10_1 N q t) (kappa14_1 N q d t) = kappa16_1 N q d t := rfl
    unfold parameter_size_bound
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h_le_7064) (by omega)) (by omega)
  have h_le_6946 : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ h_le_5725
  have h_le_7459 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ h_le_5725
  have h_le_8720 : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ h_le_5725
  have h_le_1109 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left h_le_5725 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have valuation_extension_6 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * kappa_sum_fourth_power N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h_mem_842 h_loc_11972
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_le_6946, h_le_7459, h_le_8720, h_le_1109, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (kappa12_1 N q d t + kappa_sum_fourth_power N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h_mem_842 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_le_6946, h_le_7459, h_le_8720, h_le_1109, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_le_515, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (kappa12_1 N q d t + kappa14_1 N q d t + kappa_sum_fourth_power N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h_mem_842 (by omega)
    have h2 : d * parameter_size_bound N (kappa10_1 N q t) (kappa14_1 N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul h_mem_842 noe_100
    have h3 : d * kappa16_1 N q d t ≤ S * S := Nat.mul_le_mul h_mem_842 h_loc_18710
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_le_6946, h_le_7459, h_le_8720, h_le_1109, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_le_515, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * kappa16_1 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h_mem_842 (Nat.mul_le_mul (by omega) h_loc_18710)
    have h2 : d * (kappa12_1 N q d t + kappa16_1 N q d t) ≤ S * (S + S) := Nat.mul_le_mul h_mem_842 (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_le_6946, h_le_7459, h_le_8720, h_le_1109, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact h_loc_18710.trans valuation_extension_6
  · rw [hk]; exact hrS.trans valuation_extension_6
  · rw [hk]; exact (by omega : 1 ≤ S).trans valuation_extension_6

section h_arg_1520
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

private theorem polynomial_transform_constant {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : disjoint_average_norm_dist_bounds p dep K (C c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem eval_rename_indexed_coordinate {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : polynomial_index_family_1 N q d (kappa5_1 N t) => (l, i)) (indexed_coordinate_poly (N := N) (q := q) (d := d) (r₁ := kappa5_1 N t) R j)) =
      column_minor_polynomial K (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j := by
  rw [indexed_coordinate_poly, column_minor_polynomial, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one, AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

private theorem prime_matrix_packing_estimate (h_loc_19016 : witt_matrix_polynomial_atlas_condition) (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hk : 1 ≤ kappa22_1 N q d t u) :
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (C (M₀ : PrimeLocalAnalysis.padic_matrix_set_transform p) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁ -
            X (polynomial_index_family_1.g, i) * X (polynomial_index_family_1.a, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
              (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) ∧
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (C (M₀ : PrimeLocalAnalysis.padic_matrix_set_transform p) * (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂ +
            C (sec_103 : PrimeLocalAnalysis.padic_matrix_set_transform p) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) - X (polynomial_index_family_1.g, i) * X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
              (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) := by
  have key := fun x => h_loc_19016 N q d t u p R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, eval_rename_indexed_coordinate]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [matrix_entry_polynomial_1, matrix_constraint_polynomials, eval_rename_indexed_coordinate]

end h_arg_1520

section h_arg_4133
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

private theorem witt_coordinate_of_relation (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hr1 : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁ - X (polynomial_index_family_1.g, i) * X (polynomial_index_family_1.a, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)))
    (rea_104 : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂ + C (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) -
        X (polynomial_index_family_1.g, i) * X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)))
    (h : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ δ *
            aeval ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i))] (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) h) -
      C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] h) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) * weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, polynomial_transform_constant] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, polynomial_transform_constant, polynomial_transform_constant] at rea_104
  have antilinear_part_eq : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] h) =
      aeval ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] : Fin 2 → MvPolynomial _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) j)) =
        ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [aeval_binary_polynomial_component, antilinear_part_eq, ← aeval_scaled_algebra_map_of_homogeneous hh, ← aeval_scaled_algebra_map_of_homogeneous hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := fun l => lifted_variable_mem_weight_filtration_one (p := p) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (kappa10_1 N q t) l
  refine mem_mul_weight_filtration_mono_1 _ (weight_filtration_congr (b := 0) (c := (N : ℝ) + 1) _ _ _ (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_mul_weight_filtration_2 _ le_rfl ?_
      show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)) -
        C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) ∈ _
      have e : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)) -
          C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) =
          -(C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) - disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_mul_weight_filtration_2 _ le_rfl ?_
      show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) -
          algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) -
        C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂) ∈ _
      have e : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) -
          algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) -
          C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂) =
          -(C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂) + C (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁)) -
            disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i))) +
          (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) • (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) -
            disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem rea_104) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)) ∈ _
      exact meb_100 (mul_mem_weight_filtration_add_2 (hX1 _) (hX1 _)) (by linarith)
    · show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) -
          algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact meb_100 (mul_mem_weight_filtration_add_2 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) ∈ _
      exact meb_100 (mul_mem_weight_filtration_add_2 (constant_mem_unit_weight_filtration le_rfl _) (column_minor_mem_weight_filtration (kappa10_1 N q t) N _ j₁)) (by linarith)
    · show C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂) ∈ _
      exact meb_100 (mul_mem_weight_filtration_add_2 (constant_mem_unit_weight_filtration le_rfl _) (column_minor_mem_weight_filtration (kappa10_1 N q t) N _ j₂)) (by linarith)

end h_arg_4133

private theorem weighted_polynomial_submodule_antitone {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_submodule_1 p dep K ω x) (h : y ≤ x) : Q ∈ weighted_polynomial_submodule_1 p dep K ω y :=
  mem_filtration_iff_support.2 fun a ha => h.trans (mem_filtration_iff_support.1 hQ a ha)

private theorem weighted_atlas_mem_of_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : Pol_101 K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ weighted_atlas_submodule p K m N x) (h : y ≤ x) : Q ∈ weighted_atlas_submodule p K m N y := by
  rw [weighted_atlas_submodule, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem witt_det_constant_ne_zero {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (witt_matrix_image p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [witt_matrix_image, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem map_aeval_eq_aeval_map_1 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    disjoint_average_norm_dist_bounds p dep K (aeval f h) = aeval (fun j => disjoint_average_norm_dist_bounds p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem auxiliary_matrix_estimate {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (h_loc_22355 : witt_matrix_polynomial_atlas_condition)
    (val_151 : 1 ≤ kappa22_1 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ kappa16_1 N q d t) {δ₁ : ℝ}
    (hlo_102 : ∏ i, disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) ^ kappa12_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] (h i)) ∈
      (prime_polynomial_weight_condition p N q d (kappa5_1 N t) σ (kappa10_1 N q t + 1) (kappa22_1 N q d t u) (matrix_entry_polynomial_1 N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (polynomial_index_weight N q d t c h') (recursive_height_bound_1 N q d t u h') (recursive_kappa_bound N q d t u) 1 ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1))) * weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 δ₁) :
    polynomial_index_bounds p N q d t * polynomial_index_bounds_1 p N q d t (fun i => binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) ∈
      (prime_polynomial_weight_condition p N q d (kappa5_1 N t) σ (kappa10_1 N q t + 1) (kappa22_1 N q d t u) (matrix_entry_polynomial_1 N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (polynomial_index_weight N q d t c h') (recursive_height_bound_1 N q d t u h') (recursive_kappa_bound N q d t u) 1 ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1))) * weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        (max (δ₁ + d * kappa16_1 N q d t) (0 + d * ((N + 1) * kappa16_1 N q d t) + d * (kappa12_1 N q d t + kappa16_1 N q d t))) := by
  classical
  have h_loc_7251 := fun i => prime_matrix_packing_estimate h_loc_22355 σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i val_151
  have hX1 : ∀ l, disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := fun l => lifted_variable_mem_weight_filtration_one (p := p) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (kappa10_1 N q t) l
  have h_loc_8506 : (0 : ℝ) ≤ kappa16_1 N q d t := Nat.cast_nonneg _
  have adj_101 : (0 : ℝ) ≤ kappa12_1 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h_loc_10344 : ∀ i, (δ i : ℝ) ≤ kappa16_1 N q d t := fun i => by exact_mod_cast hle i
  have split_variable_equiv : polynomial_index_bounds p N q d t = ∏ i, disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) ^ kappa12_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ kappa16_1 N q d t := by
    simp only [polynomial_index_bounds, map_prod, map_mul, map_pow]
  have component_mul_projection_apply : polynomial_index_bounds_1 p N q d t (fun i => binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) =
      ∏ i, aeval (fun j => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((![X (polynomial_index_family_1.a, i), X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)] : Fin 2 → MvPolynomial _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) j))
        (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) := by
    simp only [polynomial_index_bounds_1, map_prod, map_aeval_eq_aeval_map_1]
  have eA : ∀ i, (fun j => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((![X (polynomial_index_family_1.a, i), X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)] : Fin 2 → MvPolynomial _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) j)) =
      ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at component_mul_projection_apply
  rw [split_variable_equiv, component_mul_projection_apply, ← Finset.prod_mul_distrib]
  have eT : ∀ i, disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) ^ kappa12_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ kappa16_1 N q d t *
      aeval ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i))] (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) =
      (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) ^ kappa12_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ (kappa16_1 N q d t - δ i)) *
      (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ δ i *
        aeval ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i))] (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i))) := by
    intro i
    have e : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ kappa16_1 N q d t =
        disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ (kappa16_1 N q d t - δ i) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1 := fun i => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ δ i *
    aeval ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i))] (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) with hα
  set β : Fin d → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1 := fun i => C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ i *
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] (h i)) with hβ
  set scaled_corrections_mem_valuation_subring : Fin d → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1 := fun i => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) ^ kappa12_1 N q d t *
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ (kappa16_1 N q d t - δ i) with hP1
  have h_loc_24502 : ∀ i, α i ∈ weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (((N : ℝ) + 1) * kappa16_1 N q d t) := by
    intro i
    have h1 := aeval_mem_weight_filtration_1 (p := p) (ω := 1) ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i))
      (binary_polynomial_component_is_homogeneous _ (hhom i)).totalDegree_le
    refine meb_100 (mul_mem_weight_filtration_add_2 (variable_pow_mem_filtration (kappa10_1 N q t) _ (δ i)) h1) ?_
    nlinarith [h_loc_10344 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h_loc_17078 : ∀ i, β i ∈ weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (((N : ℝ) + 1) * kappa16_1 N q d t) := by
    intro i
    have h1 := aeval_mem_weight_filtration_1 (p := p) (ω := 1) (fun j => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) ∈ _
          exact column_minor_mem_weight_filtration (p := p) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (kappa10_1 N q t) N _ j₁
        · show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂) ∈ _
          exact column_minor_mem_weight_filtration (p := p) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (kappa10_1 N q t) N _ j₂) (h i) (hhom i).totalDegree_le
    rw [← map_aeval_eq_aeval_map_1] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine meb_100 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (constant_mem_unit_weight_filtration le_rfl (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ kappa16_1 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (h_loc_10344 i) hN1 (Nat.cast_nonneg _) h_loc_8506
    nlinarith
  have hdiff := prod_mem_and_sub_prod_mem (associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u) (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1))) α β 0 (fun _ : Fin d => ((N : ℝ) + 1) * (kappa16_1 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h_loc_8506)
    (fun i _ => mem_mul_weight_filtration_mono_1 _ (witt_coordinate_of_relation hN σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i (h_loc_7251 i).1 (h_loc_7251 i).2 (h i) (hhom i))
      (by nlinarith [h_loc_10344 i]))
    (fun i _ => h_loc_24502 i) (fun i _ => h_loc_17078 i)
  have h_mem_694 : ∏ i, scaled_corrections_mem_valuation_subring i ∈ weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (∑ _i : Fin d, ((kappa12_1 N q d t : ℝ) + kappa16_1 N q d t)) :=
    fin_prod_mem_weight_filtration_mul _ _ _ fun i _ => meb_100 (mul_mem_weight_filtration_add_2 (variable_pow_mem_filtration (kappa10_1 N q t) _ _)
      (variable_pow_mem_filtration (kappa10_1 N q t) _ _)) (by
        have : ((kappa16_1 N q d t - δ i : ℕ) : ℝ) ≤ kappa16_1 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have logarithmic_error_bound_1 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [logarithmic_error_bound_1] at h_mem_694
  rw [logarithmic_error_bound_1] at hdiff
  have e2 : (∏ i, scaled_corrections_mem_valuation_subring i) * ∏ i, α i = (∏ i, scaled_corrections_mem_valuation_subring i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ i * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ (kappa16_1 N q d t - δ i))) *
        ∏ i, disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) ^ kappa12_1 N q d t *
          disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] (h i)) := by
    have : (∏ i, scaled_corrections_mem_valuation_subring i) * ∏ i, β i = (∏ i, (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ i * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ (kappa16_1 N q d t - δ i))) *
        ∏ i, disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) ^ kappa12_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mem_mul_of_le_of_le le_sup_right (mem_weight_filtration_mono_2 (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_weight_filtration_product _ h_mem_694 hdiff)
  · have hQ : ∏ i, (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ i * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) ^ (kappa16_1 N q d t - δ i)) ∈
        weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (∑ _i : Fin d, (kappa16_1 N q d t : ℝ)) :=
      fin_prod_mem_weight_filtration_mul _ _ _ fun i _ => meb_100 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (constant_mem_unit_weight_filtration le_rfl (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p))) (δ i))
        (variable_pow_mem_filtration (kappa10_1 N q t) _ _)) (by
          have : ((kappa16_1 N q d t - δ i : ℕ) : ℝ) ≤ kappa16_1 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [logarithmic_error_bound_1] at hQ
    exact mem_mul_weight_filtration_mono_1 _ (mul_mem_weight_filtration_product _ hQ hlo_102) (le_max_left _ _)

theorem polynomial_reduction_condition_17 : mv_polynomial_conclusion_of_atlas := by
  intro h_arg_8497 h_le_532 h_finite_24 h_arg_7891 h_loc_22355 h_loc_7044 hDiv
  intro N q d t u hN hd p _ hp R _ σ B h_loc_13883 M M₀ sec_103 j₁ j₂ h_loc_15441 hj hM h_loc_3537 dif_105 c h' hc hh'
  classical
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, h_le_6674, galois_valuation_estimate, h_arg_10087⟩ := scaled_polynomial_degree_estimate (N := N) (q := q) (d := d) (t := t) (u := u) hN hd
  have adj_101 : (0 : ℝ) ≤ kappa12_1 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ kappa10_1 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ kappa5_1 N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ kappa5_1 N t := Nat.one_le_iff_ne_zero.2 (by unfold kappa5_1 kappa4_1; positivity)
  have h_le_6568 : (4 * kappa10_1 N q t + 1) * (kappa10_1 N q t + 1) * (kappa5_1 N t + 1) ≤ kappa12_1 N q d t := by unfold kappa12_1; omega
  have hTm : ((4 * kappa10_1 N q t + 1) * (kappa10_1 N q t + 1) * (kappa5_1 N t + 1) : ℝ) ≤ kappa12_1 N q d t := by exact_mod_cast h_le_6568
  have integral_base_eq : (4 * kappa10_1 N q t + 1 : ℝ) ≤ kappa12_1 N q d t := by
    have h1 : 4 * kappa10_1 N q t + 1 ≤ (4 * kappa10_1 N q t + 1) * ((kappa10_1 N q t + 1) * (kappa5_1 N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans h_le_6568
  have h_le_4108 : (kappa10_1 N q t + 1) * (kappa10_1 N q t + 2) ≤ kappa12_1 N q d t := by
    have h1 : kappa10_1 N q t + 2 ≤ (4 * kappa10_1 N q t + 1) * (kappa5_1 N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (kappa10_1 N q t), Nat.zero_le (kappa10_1 N q t * kappa5_1 N t)]
    have h2 : (kappa10_1 N q t + 1) * (kappa10_1 N q t + 2) ≤ (4 * kappa10_1 N q t + 1) * (kappa10_1 N q t + 1) * (kappa5_1 N t + 1) :=
      calc _ ≤ (kappa10_1 N q t + 1) * ((4 * kappa10_1 N q t + 1) * (kappa5_1 N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans h_le_6568
  have hb : 8 * (q + 1) * N ≤ 2 ^ kappa6_1 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((kappa6_1 N q + 1) * N) ≤ 2 ^ kappa7_1 N q := by
    have e : 2 ^ kappa7_1 N q = 2 ^ kappa6_1 N q * 2 ^ N * 2 ^ ((kappa6_1 N q + 1) * N) := by
      rw [kappa7_1, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ h_loc_25138 h_arg_8292 h_arg_9040 h_arg_14399 h_arg_13948 using fun i : Fin d =>
    h_arg_8497 p (PrimeLocalAnalysis.padic_matrix_set_transform p) N q (kappa5_1 N t) (kappa6_1 N q) (kappa7_1 N q) (kappa9_1 N q t) (kappa10_1 N q t) (kappa12_1 N q d t)
      (witt_matrix_image p N q d σ B i) (by omega) (lt_of_le_of_lt galois_valuation_estimate hp) hb hc' rfl h_le_4108
  have hds : ∀ i, γ i ≤ kappa14_1 N q d t := by
    intro i
    have e : ((kappa14_1 N q d t : ℕ) : ℝ) = N * (kappa9_1 N q t + 3 + (kappa6_1 N q + 1 + 2 * kappa7_1 N q)) * kappa12_1 N q d t := by
      simp only [kappa14_1, kappa8_1]; push_cast; ring
    have := h_arg_9040 i
    rw [e]; linarith
  have h_le_8212 : ∀ I : Mat_100 fun _ : Fin N => kappa10_1 N q t + 1, 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I :=
    fun I => degree_nonneg_of_effective (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : Mat_100 fun _ : Fin N => kappa10_1 N q t + 1), finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 4 * (kappa10_1 N q t : ℝ) → ∀ j,
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => kappa10_1 N q t + 1) (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i f))
          (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (P0 i)) ∈ weighted_polynomial_submodule_1 p (fun _ : Fin N => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) (kappa9_1 N q t * kappa12_1 N q d t) := by
    intro i f I hI j
    exact weighted_polynomial_submodule_antitone (h_finite_24 p (PrimeLocalAnalysis.padic_matrix_set_transform p) N _ _ (P0 i) _ _ (witt_det_constant_ne_zero σ B i f (dif_105 i f)) (h_arg_14399 i f) I hI j) (by linarith)
  have h_loc_84 : ∀ i f (I : Mat_100 fun _ : Fin N => kappa10_1 N q t + 1), finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 4 * (kappa10_1 N q t : ℝ) →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5_1 N t) →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_monomial_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N e)
          (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i f)) (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (P0 i))) ∈
        weighted_atlas_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N ((kappa9_1 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8_1 N q) * kappa12_1 N q d t +
          (kappa10_1 N q t + 1) * (kappa5_1 N t + 1)) := by
    intro i f I hI e he hle
    have hI' : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((4 * kappa10_1 N q t : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := h_le_532 p (PrimeLocalAnalysis.padic_matrix_set_transform p) N (kappa5_1 N t) (kappa10_1 N q t) (4 * kappa10_1 N q t) (witt_matrix_image p N q d σ B i f) e (P0 i) _
      (witt_det_constant_ne_zero σ B i f (dif_105 i f)) hle (h_arg_13948 i f e he hle) I hI'
    refine weighted_atlas_mem_of_le h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have h_le_7763 : (kappa8_1 N q : ℝ) = kappa6_1 N q + 2 * kappa7_1 N q + 4 := by simp [kappa8_1]
    rw [show ((4 * kappa10_1 N q t : ℕ) : ℝ) = 4 * (kappa10_1 N q t : ℝ) by push_cast; ring, h_le_7763]
    nlinarith [mul_le_mul_of_nonneg_right hE adj_101, hTm]
  have h_mem_832 : ∀ i (I : Mat_100 fun _ : Fin N => kappa10_1 N q t + 1) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 4 * (kappa10_1 N q t : ℝ) →
      (∃ R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1, R' ∈ weight_filtration_1 p _ _ 1 (kappa_sum_fourth_power N q d t) ∧
        R' ∈ weight_filtration_1 p _ _ (fun x => polynomial_index_weight N q d t c h' x.1) (recursive_height_bound_1 N q d t u h' 0 / d) ∧
        padic_polynomial_family p N q d t (kappa10_1 N q t + 1) i a (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (P0 i)) - R' ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) * weight_filtration_1 p _ _ 1 (kappa_sum_fourth_power N q d t)) ∧
      padic_polynomial_family p N q d t (kappa10_1 N q t + 1) i a (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (P0 i)) ∈
        (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_scaled_comparison_maps, i)) ^ kappa12_1 N q d t} ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1))) * weight_filtration_1 p _ _ 1 (kappa_sum_fourth_power N q d t) ∧
      padic_polynomial_family p N q d t (kappa10_1 N q t + 1) i a (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (P0 i)) ∈
        weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (kappa12_1 N q d t + (kappa14_1 N q d t : ℝ)) := by
    intro i I a hI
    have h_loc_5482 := derivative_mem_weighted_subspace I (h_arg_8292 i)
    have hγ' : γ i - finrank_adjoin_le_card_of_galois_labels p 1 I ≤ kappa14_1 N q d t := by linarith [hds i, h_le_8212 I]
    exact ⟨h_loc_7044 N q d t u hN hd p hp R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ dif_105 c h' hc hh' i a _ _ h_loc_5482 hγ'
        (fun f j => hframe i f I hI j),
      hDiv h_le_532 N q d t u hN hd p hp R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ hM dif_105 i a _ _ h_loc_5482 hγ'
        (fun f e he hle => h_loc_84 i f I hI e he hle),
      meb_100 (coordinate_transform_mem_weighted_subspace i a h_loc_5482) (by linarith [h_le_8212 I])⟩
  choose R' hR1 h_le_389 h_loc_21996 using fun i I a hI => (h_mem_832 i I a hI).1
  have h_loc_5511 : (d : ℝ) * kappa_sum_fourth_power N q d t ≤ kappa22_1 N q d t u := by exact_mod_cast n1
  have h_loc_10060 : (d : ℝ) * (kappa12_1 N q d t + kappa_sum_fourth_power N q d t) ≤ kappa22_1 N q d t u := by exact_mod_cast power_growth_estimate_of_le_pow
  have exists_square_parameter_configuration : ∀ ch : Fin d → (Mat_100 (fun _ : Fin N => kappa10_1 N q t + 1) × (Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
      (∀ i, finrank_adjoin_le_card_of_galois_labels p 1 (ch i).1 ≤ 4 * (kappa10_1 N q t : ℝ)) →
      ∏ i, padic_polynomial_family p N q d t (kappa10_1 N q t + 1) i (ch i).2 (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) (ch i).1 (P0 i)) ∈
        (prime_polynomial_weight_condition p N q d (kappa5_1 N t) σ (kappa10_1 N q t + 1) (kappa22_1 N q d t u) (matrix_entry_polynomial_1 N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (polynomial_index_weight N q d t c h') (recursive_height_bound_1 N q d t u h') (recursive_kappa_bound N q d t u) 1 ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1))) * weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (d * (kappa12_1 N q d t + (kappa14_1 N q d t : ℝ) + kappa_sum_fourth_power N q d t)) := by
    intro ch hch
    exact weighted_matrix_height_estimate hd σ B h_loc_13883 M M₀ sec_103 j₁ j₂ c h' (Nat.cast_nonneg _) h_loc_5511 h_loc_10060 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => h_le_389 _ _ _ _)
      (fun i => h_loc_21996 _ _ _ _) (fun i => (h_mem_832 i _ _ (hch i)).2.1) (fun i => (h_mem_832 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((polynomial_index_family_1.y x.1 x.2 : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [polynomial_index_family_1.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hlo_102⟩ := binary_form_submodule_condition (p := p) (dep := (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (prime_polynomial_weight_condition p N q d (kappa5_1 N t) σ (kappa10_1 N q t + 1) (kappa22_1 N q d t u) (matrix_entry_polynomial_1 N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (polynomial_index_weight N q d t c h') (recursive_height_bound_1 N q d t u h') (recursive_kappa_bound N q d t u) 1 ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)))
    (fun ch : Mat_100 (fun _ : Fin N => kappa10_1 N q t + 1) × (Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) =>
      finrank_adjoin_le_card_of_galois_labels p 1 ch.1 ≤ 4 * (kappa10_1 N q t : ℝ))
    (fun i => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.exists_bounded_degree_map, i)) ^ kappa12_1 N q d t)
    (fun i ch => ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => kappa10_1 N q t + 1) (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i ch.2)
      (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ kappa16_1 N q d t})
    (fun i h => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] h))
    (δ₀ := d * (kappa12_1 N q d t + (kappa14_1 N q d t : ℝ) + kappa_sum_fourth_power N q d t)) (b := parameter_size_bound N (kappa10_1 N q t) (kappa14_1 N q d t))
    (fun ch hch => exists_square_parameter_configuration ch hch) ⟨(0, 0), by simp [finrank_adjoin_le_card_of_galois_labels]⟩
    (fun i coordinate_linear_map_2 hNN => by
      obtain ⟨hb, h_arg_5566, hne_101, h_loc_13085, h_loc_11299, dedekind_bound_of_eliminant⟩ := h_arg_7891 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d) N (kappa10_1 N q t)
        (kappa14_1 N q d t) (fun b j => ((polynomial_index_family_1.y b j : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) hN (hinj i)
        (lt_of_le_of_lt h_le_6674 hp) (P0 i) (γ i) (h_loc_25138 i) (h_arg_8292 i) (hds i) coordinate_linear_map_2
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨hne_101, h_arg_5566, h_loc_13085, h_loc_11299⟩, dedekind_bound_of_eliminant⟩)
  choose δ h_le_7123 h_le_5794 using fun i => (hG i).2
  refine ⟨fun i => binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i), δ,
    fun i => ⟨binary_component_ne_zero _ (hG i).1, binary_polynomial_component_is_homogeneous _ (h_le_7123 i), h_le_5794 i⟩, ?_⟩
  have key := auxiliary_matrix_estimate hN σ B h_loc_13883 M M₀ sec_103 j₁ j₂ c h' h_loc_22355 h_arg_10087 h δ h_le_7123 h_le_5794 hlo_102
  refine mem_mul_weight_filtration_mono_1 _ key ?_
  have hn3 : ((d * (kappa12_1 N q d t + kappa14_1 N q d t + kappa_sum_fourth_power N q d t) + d * parameter_size_bound N (kappa10_1 N q t) (kappa14_1 N q d t) +
      d * kappa16_1 N q d t : ℕ) : ℝ) ≤ half_kappa_bound N q d t u := by exact_mod_cast polynomial_bound_by_sixth_power
  have h_le_4618 : ((d * ((N + 1) * kappa16_1 N q d t) + d * (kappa12_1 N q d t + kappa16_1 N q d t) : ℕ) : ℝ) ≤ half_kappa_bound N q d t u := by
    exact_mod_cast eight_mul_sq_le_add_three_cube
  push_cast at hn3 h_le_4618
  exact max_le (by linarith) (by linarith)

end w_arith.Roth_1.Subspace_1
