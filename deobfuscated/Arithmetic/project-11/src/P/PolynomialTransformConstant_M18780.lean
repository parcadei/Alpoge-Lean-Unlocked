import P.MemWeightFiltrationMono_M22292

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith PolynomialRelations_9

theorem scaled_polynomial_degree_estimate {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * witt_degree_bound N q d t ≤ self_pairing_eq_one_of_not_isomorphic N q d t u ∧
    d * (packing_degree_bound_1 N q d t + witt_degree_bound N q d t) ≤ self_pairing_eq_one_of_not_isomorphic N q d t u ∧
    d * (packing_degree_bound_1 N q d t + polynomial_family_index_bound N q d t + witt_degree_bound N q d t) + d * decomposition_bound N (packing_count N q t) (polynomial_family_index_bound N q d t) +
      d * packing_polynomial_dimension_bound N q d t ≤ half_auxiliary_pairing_bound N q d t u ∧
    d * ((N + 1) * packing_polynomial_dimension_bound N q d t) + d * (packing_degree_bound_1 N q d t + packing_polynomial_dimension_bound N q d t) ≤ half_auxiliary_pairing_bound N q d t u ∧
    packing_polynomial_dimension_bound N q d t ≤ self_pairing_eq_one_of_not_isomorphic N q d t u ∧ lie_representation_prod N q t ≤ self_pairing_eq_one_of_not_isomorphic N q d t u ∧ 1 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + packing_count N q t + lie_representation_prod N q t + kappa11_1 N q d t + packing_degree_bound_1 N q d t + lie_derivation_defects
      N q d t + pairing_count N q t +
    polynomial_family_index_bound N q d t + packing_polynomial_dimension_bound N q d t + model_complexity_bound N q d t u + recursive_packing_growth_bound N q d t u (d + 1) + pairing_polynomial_bound N q d t u (d + 1) +
    initial_kappa_bound N q d t + packing_scale N q t + 10 := ⟨_, rfl⟩
  have hk : self_pairing_eq_one_of_not_isomorphic N q d t u = S ^ 8 := by rw [hS]; rfl
  have h_le_515 : half_auxiliary_pairing_bound N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h_le_5725 : 10 ≤ S := by omega
  have h_le_7064 : N ≤ S := by omega
  have h_mem_842 : d ≤ S := by omega
  have hTS : packing_degree_bound_1 N q d t ≤ S := by omega
  have h_mem_2232 : polynomial_family_index_bound N q d t ≤ S := by omega
  have h_loc_18710 : packing_polynomial_dimension_bound N q d t ≤ S := by omega
  have h_loc_8925 : packing_count N q t ≤ S := by omega
  have hrS : lie_representation_prod N q t ≤ S := by omega
  have hA1 : 1 ≤ kappa11_1 N q d t := by unfold kappa11_1; omega
  have nor_101 : packing_degree_bound_1 N q d t * (lie_derivation_defects N q d t + 1) ≤ model_complexity_bound N q d t u := by
    unfold model_complexity_bound
    have h1 : packing_degree_bound_1 N q d t * (lie_derivation_defects N q d t + 1) ≤
        2 * packing_degree_bound_1 N q d t * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t) + packing_degree_bound_1 N q d t +
          2 * packing_polynomial_dimension_bound N q d t * N := by
      have h_le_8729 : lie_derivation_defects N q d t ≤ 2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t := by
        have : lie_derivation_defects N q d t ≤ kappa11_1 N q d t * lie_derivation_defects N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : packing_degree_bound_1 N q d t * (lie_derivation_defects N q d t + 1) ≤
          packing_degree_bound_1 N q d t * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t) + packing_degree_bound_1 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h_le_8729) _
      have h_loc_23523 : packing_degree_bound_1 N q d t * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t) ≤
          2 * packing_degree_bound_1 N q d t * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : packing_degree_bound_1 N q d t * (lie_derivation_defects N q d t + 1) + polynomial_family_index_bound N q d t + pairing_count N q t + packing_scale N q t + 4 ≤
      S := by omega
  have h_loc_11972 : witt_degree_bound N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have noe_100 : decomposition_bound N (packing_count N q t) (polynomial_family_index_bound N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : polynomial_dimension_bound_2 (packing_count N q t) (polynomial_family_index_bound N q d t) = packing_polynomial_dimension_bound N q d t := rfl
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
    calc d * witt_degree_bound N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h_mem_842 h_loc_11972
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_le_6946, h_le_7459, h_le_8720, h_le_1109, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (packing_degree_bound_1 N q d t + witt_degree_bound N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h_mem_842 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_le_6946, h_le_7459, h_le_8720, h_le_1109, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_le_515, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (packing_degree_bound_1 N q d t + polynomial_family_index_bound N q d t + witt_degree_bound N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h_mem_842 (by omega)
    have h2 : d * decomposition_bound N (packing_count N q t) (polynomial_family_index_bound N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul h_mem_842 noe_100
    have h3 : d * packing_polynomial_dimension_bound N q d t ≤ S * S := Nat.mul_le_mul h_mem_842 h_loc_18710
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_le_6946, h_le_7459, h_le_8720, h_le_1109, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h_le_515, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * packing_polynomial_dimension_bound N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h_mem_842 (Nat.mul_le_mul (by omega) h_loc_18710)
    have h2 : d * (packing_degree_bound_1 N q d t + packing_polynomial_dimension_bound N q d t) ≤ S * (S + S) := Nat.mul_le_mul h_mem_842 (by omega)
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

theorem polynomial_transform_constant {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : disjoint_average_norm_dist_bounds p dep K (C c) =
    C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

theorem map_renamed_auxiliary_coordinate {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : auxiliary_variable_index_1 N q d => (l, i)) (signed_maximal_minor_polynomial (N := N) (q := q) (d := d) R j)) =
      column_minor_polynomial K (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j := by
  rw [signed_maximal_minor_polynomial, column_minor_polynomial, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem prime_matrix_packing_estimate (h_loc_19016 : witt_shifted_entry_membership_condition) (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hk : 1 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u) :
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (C (M₀ : PrimeLocalAnalysis.padic_matrix_set_transform p) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁ -
            X (auxiliary_variable_index_1.g, i) * X (auxiliary_variable_index_1.a, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
              (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) ∧
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (C (M₀ : PrimeLocalAnalysis.padic_matrix_set_transform p) * (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂ +
            C (sec_103 : PrimeLocalAnalysis.padic_matrix_set_transform p) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁) - X (auxiliary_variable_index_1.g, i) * X
                    (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
              (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) := by
  have key := fun x => h_loc_19016 N q d t u p R σ B h_loc_13883 M M₀ sec_103 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, map_renamed_auxiliary_coordinate]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, map_renamed_auxiliary_coordinate]

end h_arg_1520

section h_arg_4133
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem witt_coordinate_of_relation (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hr1 : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁ - X (auxiliary_variable_index_1.g, i) * X (auxiliary_variable_index_1.a, i)) ∈ associated_submodule_2 p
                (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)))
    (rea_104 : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂ + C (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * column_minor_polynomial
                (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁) -
        X (auxiliary_variable_index_1.g, i) * X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i)) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)))
    (h : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.g, i)) ^ δ *
            aeval ![disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i)),
                disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i))]
                        (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) h) -
      C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁,
                  column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂] h) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) * weight_filtration_1 p
          (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, polynomial_transform_constant] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, polynomial_transform_constant, polynomial_transform_constant] at rea_104
  have antilinear_part_eq : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁,
          column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂] h) =
      aeval ![disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁),
              disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                      (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        ((![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁,
            column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂] : Fin 2 →
                    MvPolynomial _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) j)) =
        ![disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁),
                disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                        (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂)] := by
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
  have hX1 : ∀ l, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p
      (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 :=
          fun l => lifted_variable_mem_weight_filtration_one (p := p) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (packing_count N q t) l
  refine mem_mul_weight_filtration_mono_1 _ (weight_filtration_congr (b := 0) (c := (N : ℝ) + 1) _ _ _
      (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_mul_weight_filtration_2 _ le_rfl ?_
      show disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.g, i)) * disjoint_average_norm_dist_bounds p
          (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i)) -
        C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
            (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁) ∈ _
      have e : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (X (auxiliary_variable_index_1.a, i)) -
          C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
              (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                  (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁) =
          -(C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
              (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                  (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁) - disjoint_average_norm_dist_bounds p
                  (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                      (X (auxiliary_variable_index_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                          (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_mul_weight_filtration_2 _ le_rfl ?_
      show disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.g, i)) * (disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i)) -
          algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p
              (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i))) -
        C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
            (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂) ∈ _
      have e : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.g, i)) * (disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i)) -
          algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p
              (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i))) -
          C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
              (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                  (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂) =
          -(C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * (disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
              (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                  (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂) + C
                  (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                           (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                               (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁)) -
            disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                    (X (auxiliary_variable_index_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                        (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i))) +
          (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) • (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p
                   (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                       (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁) -
            disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                    (X (auxiliary_variable_index_1.g, i)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                        (X (auxiliary_variable_index_1.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem rea_104) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.g, i)) * disjoint_average_norm_dist_bounds p
          (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i)) ∈ _
      exact meb_100 (mul_mem_weight_filtration_add_2 (hX1 _) (hX1 _)) (by linarith)
    · show disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.g, i)) * (disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i)) -
          algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p
              (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact meb_100 (mul_mem_weight_filtration_add_2 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _))))
          (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁) ∈ _
      exact meb_100 (mul_mem_weight_filtration_add_2 (constant_mem_unit_weight_filtration le_rfl _) (column_minor_mem_weight_filtration (packing_count N q t) N _ j₁))
          (by linarith)
    · show C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂) ∈ _
      exact meb_100 (mul_mem_weight_filtration_add_2 (constant_mem_unit_weight_filtration le_rfl _) (column_minor_mem_weight_filtration (packing_count N q t) N _ j₂))
          (by linarith)

end h_arg_4133

theorem weighted_polynomial_submodule_antitone {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {ω : ι → ℝ}
    {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_submodule_1 p dep K ω x) (h : y ≤ x) : Q ∈ weighted_polynomial_submodule_1 p dep K ω y :=
  mem_filtration_iff_support.2 fun a ha => h.trans (mem_filtration_iff_support.1 hQ a ha)

theorem determinant_coeff_nonzero {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (map_matrix_witt p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [map_matrix_witt, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

theorem map_aeval_eq_aeval_map_1 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    disjoint_average_norm_dist_bounds p dep K (aeval f h) = aeval (fun j => disjoint_average_norm_dist_bounds p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem auxiliary_matrix_estimate {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
    (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (h_loc_22355 : witt_shifted_entry_membership_condition)
    (val_151 : 1 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u) (h : Fin d → MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ packing_polynomial_dimension_bound N q d t) {δ₁ : ℝ}
    (hlo_102 : ∏ i, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
            (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁,
                    column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂] (h i)) ∈
      (auxiliary_polynomial_weight p N q d σ (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u) (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (auxiliary_variable_weight_2 N q d t c h') (recursive_packing_degree_estimate N q d t u h') (iterated_packing_bound N q d t u) 1 ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) * weight_filtration_1 p
          (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 δ₁) :
    shifted_entry_eq_diagonal_entry p N q d t * auxiliary_variable_degree_profile p N q d t (fun i => binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) ∈
      (auxiliary_polynomial_weight p N q d σ (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u) (auxiliary_matrix_entry_polynomial N q d t R B h_loc_13883 M M₀ sec_103 j₁ j₂)
          (auxiliary_variable_weight_2 N q d t c h') (recursive_packing_degree_estimate N q d t u h') (iterated_packing_bound N q d t u) 1 ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) * weight_filtration_1 p
          (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        (max (δ₁ + d * packing_polynomial_dimension_bound N q d t) (0 + d * ((N + 1) * packing_polynomial_dimension_bound N q d t) +
            d * (packing_degree_bound_1 N q d t + packing_polynomial_dimension_bound N q d t))) := by
  classical
  have h_loc_7251 := fun i => prime_matrix_packing_estimate h_loc_22355 σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i val_151
  have hX1 : ∀ l, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p
      (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 :=
          fun l => lifted_variable_mem_weight_filtration_one (p := p) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (packing_count N q t) l
  have h_loc_8506 : (0 : ℝ) ≤ packing_polynomial_dimension_bound N q d t := Nat.cast_nonneg _
  have adj_101 : (0 : ℝ) ≤ packing_degree_bound_1 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h_loc_10344 : ∀ i, (δ i : ℝ) ≤ packing_polynomial_dimension_bound N q d t := fun i => by exact_mod_cast hle i
  have split_variable_equiv : shifted_entry_eq_diagonal_entry p N q d t = ∏ i, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.g, i)) ^ packing_polynomial_dimension_bound N q d t := by
    simp only [shifted_entry_eq_diagonal_entry, map_prod, map_mul, map_pow]
  have component_mul_projection_apply : auxiliary_variable_degree_profile p N q d t (fun i => binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) =
      ∏ i, aeval (fun j => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          ((![X (auxiliary_variable_index_1.a, i), X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i)] : Fin 2 → MvPolynomial _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) j))
        (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) := by
    simp only [auxiliary_variable_degree_profile, map_prod, map_aeval_eq_aeval_map_1]
  have eA : ∀ i, (fun j => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      ((![X (auxiliary_variable_index_1.a, i), X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i)] : Fin 2 → MvPolynomial _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) j)) =
      ![disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i)),
          disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at component_mul_projection_apply
  rw [split_variable_equiv, component_mul_projection_apply, ← Finset.prod_mul_distrib]
  have eT : ∀ i, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.g, i)) ^ packing_polynomial_dimension_bound N q d t *
      aeval ![disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i)),
          disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i))]
                  (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) =
      (disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
              (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.g, i)) ^ (packing_polynomial_dimension_bound N q d t - δ i)) *
      (disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.g, i)) ^ δ i *
        aeval ![disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i)),
            disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i))]
                    (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i))) := by
    intro i
    have e : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.g, i)) ^ packing_polynomial_dimension_bound N q d t =
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (X (auxiliary_variable_index_1.g, i)) ^ (packing_polynomial_dimension_bound N q d t - δ i) * disjoint_average_norm_dist_bounds p
                (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1 :=
      fun i => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.g, i)) ^ δ i *
    aeval ![disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i)),
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i))]
                (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i)) with hα
  set β : Fin d → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1 :=
      fun i => C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ i *
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁,
                column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂] (h i)) with hβ
  set scaled_corrections_mem_valuation_subring : Fin d → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1 :=
      fun i => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t *
    disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (auxiliary_variable_index_1.g, i)) ^ (packing_polynomial_dimension_bound N q d t - δ i) with hP1
  have h_loc_24502 : ∀ i, α i ∈ weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
      (((N : ℝ) + 1) * packing_polynomial_dimension_bound N q d t) := by
    intro i
    have h1 := aeval_mem_weight_filtration_1 (p := p) (ω := 1)
        ![disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.a, i)),
            disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.block_mem_lie_algebra_iff, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
          (binary_polynomial_component (sec_103 : (PrimeLocalAnalysis.padic_matrix_set_transform p)) (h i))
      (binary_polynomial_component_is_homogeneous _ (hhom i)).totalDegree_le
    refine meb_100 (mul_mem_weight_filtration_add_2 (variable_pow_mem_filtration (packing_count N q t) _ (δ i)) h1) ?_
    nlinarith [h_loc_10344 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h_loc_17078 : ∀ i, β i ∈ weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
      (((N : ℝ) + 1) * packing_polynomial_dimension_bound N q d t) := by
    intro i
    have h1 := aeval_mem_weight_filtration_1 (p := p) (ω := 1)
        (fun j => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            ((![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁,
                column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂] :
      Fin 2 → MvPolynomial _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁) ∈ _
          exact column_minor_mem_weight_filtration (p := p) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (packing_count N q t) N _ j₁
        · show disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂) ∈ _
          exact column_minor_mem_weight_filtration (p := p) (K := (PrimeLocalAnalysis.padic_matrix_set_transform p)) (packing_count N q t) N _ j₂) (h i)
              (hhom i).totalDegree_le
    rw [← map_aeval_eq_aeval_map_1] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine meb_100 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (constant_mem_unit_weight_filtration le_rfl (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ packing_polynomial_dimension_bound N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (h_loc_10344 i) hN1 (Nat.cast_nonneg _) h_loc_8506
    nlinarith
  have hdiff := prod_mem_and_sub_prod_mem (associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
      (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))) α β 0
      (fun _ : Fin d => ((N : ℝ) + 1) * (packing_polynomial_dimension_bound N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h_loc_8506)
    (fun i _ => mem_mul_weight_filtration_mono_1 _ (witt_coordinate_of_relation hN σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i (h_loc_7251 i).1 (h_loc_7251 i).2
        (h i) (hhom i))
      (by nlinarith [h_loc_10344 i]))
    (fun i _ => h_loc_24502 i) (fun i _ => h_loc_17078 i)
  have h_mem_694 : ∏ i, scaled_corrections_mem_valuation_subring i ∈ weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
      (∑ _i : Fin d, ((packing_degree_bound_1 N q d t : ℝ) + packing_polynomial_dimension_bound N q d t)) :=
    fin_prod_mem_weight_filtration_mul _ _ _ fun i _ => meb_100 (mul_mem_weight_filtration_add_2 (variable_pow_mem_filtration (packing_count N q t) _ _)
      (variable_pow_mem_filtration (packing_count N q t) _ _)) (by
        have : ((packing_polynomial_dimension_bound N q d t - δ i : ℕ) : ℝ) ≤ packing_polynomial_dimension_bound N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have logarithmic_error_bound_1 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [logarithmic_error_bound_1] at h_mem_694
  rw [logarithmic_error_bound_1] at hdiff
  have e2 : (∏ i, scaled_corrections_mem_valuation_subring i) * ∏ i, α i = (∏ i, scaled_corrections_mem_valuation_subring i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ i * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.g, i)) ^ (packing_polynomial_dimension_bound N q d t - δ i))) *
        ∏ i, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t *
          disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                  (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁,
                      column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂] (h i)) := by
    have : (∏ i, scaled_corrections_mem_valuation_subring i) * ∏ i, β i = (∏ i, (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ i * disjoint_average_norm_dist_bounds p
        (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (auxiliary_variable_index_1.g, i)) ^ (packing_polynomial_dimension_bound N q d t - δ i))) *
        ∏ i, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p)
                    (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₁,
                        column_minor_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun b j' => ((auxiliary_variable_index_1.y b j' : auxiliary_variable_index_1 N q d), i)) j₂]
                                (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mem_mul_of_le_of_le le_sup_right (mem_weight_filtration_mono_2 (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_weight_filtration_product _ h_mem_694 hdiff)
  · have hQ : ∏ i, (C (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ δ i * disjoint_average_norm_dist_bounds p
        (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (auxiliary_variable_index_1.g, i)) ^ (packing_polynomial_dimension_bound N q d t - δ i)) ∈
        weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
                (∑ _i : Fin d, (packing_polynomial_dimension_bound N q d t : ℝ)) :=
      fin_prod_mem_weight_filtration_mul _ _ _ fun i _ => meb_100
          (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (constant_mem_unit_weight_filtration le_rfl (M₀ : (PrimeLocalAnalysis.padic_matrix_set_transform p))) (δ i))
        (variable_pow_mem_filtration (packing_count N q t) _ _)) (by
          have : ((packing_polynomial_dimension_bound N q d t - δ i : ℕ) : ℝ) ≤ packing_polynomial_dimension_bound N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [logarithmic_error_bound_1] at hQ
    exact mem_mul_weight_filtration_mono_1 _ (mul_mem_weight_filtration_product _ hQ hlo_102) (le_max_left _ _)

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
