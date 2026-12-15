import P.MemWeightFiltrationMono_M91191
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith PolynomialRelations_9

theorem scaled_polynomial_degree_estimate {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * kappa_sum_fourth_power N q d t ≤ kappa22_1 N q d t u ∧
    d * (kappa12_1 N q d t + kappa_sum_fourth_power N q d t) ≤ kappa22_1 N q d t u ∧
    d * (kappa12_1 N q d t + kappa14_1 N q d t + kappa_sum_fourth_power N q d t) + d * decomposition_bound N (kappa10_1 N q t) (kappa14_1 N q d
        t) +
      d * kappa16_1 N q d t ≤ half_kappa_bound N q d t u ∧
    d * ((N + 1) * kappa16_1 N q d t) + d * (kappa12_1 N q d t + kappa16_1 N q d t) ≤ half_kappa_bound N q d t u ∧
    kappa16_1 N q d t ≤ kappa22_1 N q d t u ∧ kappa5_1 N t ≤ kappa22_1 N q d t u ∧ 1 ≤ kappa22_1 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + kappa10_1 N q t + kappa5_1 N t + kappa11_1 N q d t + kappa12_1 N q d t +
      kappa13_1 N q d t + kappa15_1 N q t +
    kappa14_1 N q d t + kappa16_1 N q d t + kappa17_1 N q d t u + recursive_packing_bound N q d t u (d + 1) + kappa19_1 N q d t u (d +
        1) +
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
  have hbase : kappa12_1 N q d t * (kappa13_1 N q d t + 1) + kappa14_1 N q d t + kappa15_1 N q t + kappa20_1 N q t + 4 ≤ S
      := by omega
  have h_loc_11972 : kappa_sum_fourth_power N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have noe_100 : decomposition_bound N (kappa10_1 N q t) (kappa14_1 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : polynomial_dimension_bound_2 (kappa10_1 N q t) (kappa14_1 N q d t) = kappa16_1 N q d t := rfl
    unfold decomposition_bound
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
    have h2 : d * decomposition_bound N (kappa10_1 N q t) (kappa14_1 N q d t) ≤ S * (4 * S * (S + 1) * (S + S +
        1)) :=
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

omit [Fact p.Prime] in
private theorem polynomial_transform_constant {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : disjoint_average_norm_dist_bounds p dep K (C
    c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem eval_rename_indexed_coordinate {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : polynomial_index_family_1 N q d (kappa5_1 N t) => (l, i)) (indexed_coordinate_poly (N := N) (q := q) (d := d) (r₁
        := kappa5_1 N t) R j)) =
      column_minor_polynomial K (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j := by
  rw [indexed_coordinate_poly, column_minor_polynomial, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem prime_matrix_packing_estimate (h_loc_19016 : witt_matrix_polynomial_atlas_condition) (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hk : 1 ≤ kappa22_1 N q d t u) :
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (C (M₀ :
            PrimeLocalAnalysis.padic_matrix_set_transform p) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N
                t)), i)) j₁ -
            X (polynomial_index_family_1.g, i) * X (polynomial_index_family_1.a, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
              (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) ∧
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (C (M₀ :
            PrimeLocalAnalysis.padic_matrix_set_transform p) * (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N
                t)), i)) j₂ +
            C (sec_103 : PrimeLocalAnalysis.padic_matrix_set_transform p) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d
                (kappa5_1 N t)), i)) j₁) - X (polynomial_index_family_1.g, i) * X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1
                    N q t + 1) (kappa22_1 N q d t u)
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

theorem witt_coordinate_of_relation (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hr1 : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (C (M₀
        : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N
            t)), i)) j₁ - X (polynomial_index_family_1.g, i) * X (polynomial_index_family_1.a, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t +
                1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)))
    (rea_104 : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (C (M₀
        : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1
            N t)), i)) j₂ + C (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y
                b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) -
        X (polynomial_index_family_1.g, i) * X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)))
    (h : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g,
            i)) ^ δ *
            aeval ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
                (polynomial_index_family_1.a, i)), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
                    1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i))] (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) h) -
      C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
          1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q
              d (kappa5_1 N t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d
                  (kappa5_1 N t)), i)) j₂] h) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1) (kappa22_1 N q d t u)
          (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1)) * weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d
              (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, polynomial_transform_constant] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, polynomial_transform_constant, polynomial_transform_constant] at rea_104
  have antilinear_part_eq : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval
      ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁, column_minor_polynomial
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₂] h) =
      aeval ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)),
              i)) j₁), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
                  1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q
                      d (kappa5_1 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
        (PrimeLocalAnalysis.padic_matrix_set_transform p) ((![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N
            t)), i)) j₁, column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)),
                i)) j₂] : Fin 2 → MvPolynomial _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) j)) =
        ![disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial
            (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)),
                i)) j₁), disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
                    1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N
                        q d (kappa5_1 N t)), i)) j₂)] := by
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
  have hX1 : ∀ l, disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform
      p) (X l) ∈ weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform
          p) 1 1 :=
              fun l => PolynomialRelations_9.lifted_variable_mem_weight_filtration_one (p := p) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (kappa10_1 N q t) l
  refine mem_mul_weight_filtration_mono_1 _ (weight_filtration_congr (b := 0) (c := (N : ℝ) + 1) _ _ _ (by
      positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_mul_weight_filtration_2 _ le_rfl ?_
      show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
          (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
              1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)) -
        C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
            1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d
                (kappa5_1 N t)), i)) j₁) ∈ _
      have e : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
          (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
              1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)) -
          C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
              1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d
                  (kappa5_1 N t)), i)) j₁) =
          -(C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t
              + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d
                  (kappa5_1 N t)), i)) j₁) - disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t
                      + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t)
                          × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_mul_weight_filtration_2 _ le_rfl ?_
      show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
          (polynomial_index_family_1.g, i)) * (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
              (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) -
          algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1
              N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) -
        C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
            1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d
                (kappa5_1 N t)), i)) j₂) ∈ _
      have e : disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
          (polynomial_index_family_1.g, i)) * (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
              (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) -
          algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1
              N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) -
          C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
              1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d
                  (kappa5_1 N t)), i)) j₂) =
          -(C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t
              + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d
                  (kappa5_1 N t)), i)) j₂) + C (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d
                      (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                          (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁)) -
            disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
                    (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
                        1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i))) +
          (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) • (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N
                   t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' =>
                       ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N t)), i)) j₁) -
            disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
                    (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
                        1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem rea_104) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
        (polynomial_index_family_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
            1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i)) ∈ _
      exact meb_100 (mul_mem_weight_filtration_add_2 (hX1 _) (hX1 _)) (by linarith)
    · show disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X
        (polynomial_index_family_1.g, i)) * (disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
            (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.block_mem_lie_algebra_iff, i)) -
          algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1
              N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (polynomial_index_family_1.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact meb_100 (mul_mem_weight_filtration_add_2 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by
          linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
        1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N
            t)), i)) j₁) ∈ _
      exact meb_100 (mul_mem_weight_filtration_add_2 (constant_mem_unit_weight_filtration le_rfl _) (column_minor_mem_weight_filtration (kappa10_1 N q t) N _ j₁)) (by
          linarith)
    · show C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
        1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((polynomial_index_family_1.y b j' : polynomial_index_family_1 N q d (kappa5_1 N
            t)), i)) j₂) ∈ _
      exact meb_100 (mul_mem_weight_filtration_add_2 (constant_mem_unit_weight_filtration le_rfl _) (column_minor_mem_weight_filtration (kappa10_1 N q t) N _ j₂)) (by
          linarith)

end h_arg_4133

end ExplicitBounds_1.EffectiveSubspace_1
