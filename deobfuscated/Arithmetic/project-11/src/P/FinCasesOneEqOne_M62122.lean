import P.VariableMemWeightFiltrationConstTwo_M59004
import P.WittCoeffWeightedFiltration_M44980
import P.WittMapCompatibility_M05810

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

variable {p : ℕ} [Fact p.Prime]
section h_arg_2622
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem witt_coordinate_eval (hL : polynomial_height_condition_59) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1} {γ : ℝ}
    (hP : P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P ∈
      weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := by
  have h := witt_substitution_weight_bound (fun _ : Fin N => packing_count N q t + 1)
      (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
    (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) zero_le_one (fun l j hj => mem_iff_support_weight_le.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (packing_count N q t + 1) (Fin (N - 1)) a
          (fun b => (auxiliary_variable_index_1.y b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem fin_cases_one_eq_one {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem indexed_witt_transform_bound (hL : polynomial_height_condition_59) (hS : polynomial_growth_condition_9) (hF : multivariate_polynomial_family_condition)
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q)
    (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1) (γ : ℝ)
    (dif_105 : (σ i (B (h_loc_13883 ρ₀)).det).coeff 0 ≠ 0) (h_loc_2914 : P ∈ weighted_polynomial_subspace p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ)
    (h_ne_zero_669 : 0 ≤ γ)
    (hγ : γ ≤ polynomial_family_index_bound N q d t) (h_loc_15943 : (W : ℝ) = γ * (p : ℝ) ^ packing_count N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (z : WittCoordinateLift p (Fin N) S) (x : S),
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) z P)
    (uniform_point_valuation_bound : (packing_count N q t + 1) * polynomial_family_index_bound N q d t + packing_degree_bound_1 N q d t ≤ cn ρ₀)
    (hsum : ∑ ρ, cn ρ = lie_derivation_defects N q d t * packing_degree_bound_1 N q d t) :
    (∏ ρ, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ cn ρ) *
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)) ^ packing_degree_bound_1 N q d t *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P -
      automorphy_coefficient_data p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ cn W a P ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) *
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (witt_degree_bound N q d t) := by
  classical
  have hme_102 : packing_degree_bound_1 N q d t ≤ cn ρ₀ := by omega
  have h_le_5096 : (packing_count N q t + 1) * W ≤ p ^ packing_count N q t * (cn ρ₀ - packing_degree_bound_1 N q d t) := by
    have h1 : (W : ℝ) ≤ polynomial_family_index_bound N q d t * (p : ℝ) ^ packing_count N q t := by
      rw [h_loc_15943]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have h_loc_21736 : W ≤ polynomial_family_index_bound N q d t * p ^ packing_count N q t := by exact_mod_cast h1
    have h2 : (packing_count N q t + 1) * polynomial_family_index_bound N q d t ≤ cn ρ₀ - packing_degree_bound_1 N q d t := by omega
    calc (packing_count N q t + 1) * W ≤ (packing_count N q t + 1) * (polynomial_family_index_bound N q d t * p ^ packing_count N q t) :=
          Nat.mul_le_mul_left _ h_loc_21736
      _ = p ^ packing_count N q t * ((packing_count N q t + 1) * polynomial_family_index_bound N q d t) := by ring
      _ ≤ p ^ packing_count N q t * (cn ρ₀ - packing_degree_bound_1 N q d t) := Nat.mul_le_mul_left _ h2
  have h_le_6741 : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.f670928 ρ₀, i)) =
      X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ₀, i)) ^ p ^ packing_count N q t := transform_variable_eq_prime_pow _ _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : p ^ packing_count N q t * cn ρ₀ = (p ^ packing_count N q t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W) +
      (packing_count N q t + 1) * W + p ^ packing_count N q t * packing_degree_bound_1 N q d t := by
    rw [Nat.sub_add_cancel h_le_5096, ← Nat.mul_add, Nat.sub_add_cancel hme_102]
  have hsplit : (∏ ρ, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ cn ρ) *
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)) ^ packing_degree_bound_1 N q d t *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ cn ρ) *
        X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ₀, i)) ^ (p ^ packing_count N q
            t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W)) *
      ((disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.f670928 ρ₀, i)) *
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i))) ^ packing_degree_bound_1 N q d t *
      (X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ₀, i)) ^ ((packing_count N q t + 1) * W) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
            (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, h_le_6741, ← pow_mul,
        ← pow_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad,
      pow_add, pow_add]
    ring
  have hchain := specialized_polynomial_bound N q d t hF σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ dif_105 a P W hWs
  have h_loc_23490 := witt_successor_specialization hS (matrix_evaluation_of_weight_bound hL (map_matrix_witt p N q d σ B i (h_loc_13883 ρ₀)) h_loc_2914)
  have h_loc_9386 : ((packing_count N q t : ℝ) + 1) * γ ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
    have h1 : (((packing_count N q t + 1) * polynomial_family_index_bound N q d t : ℕ) : ℝ) ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
      exact_mod_cast polynomial_index_le_pairing N q d t u
    push_cast at h1
    nlinarith
  have h_loc_24386 : ∀ j, ∀ l < packing_count N q t + 1, (augmented_witt_lift_1 p N q d t i ρ₀ a j).coeff l ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (packing_count N q t + 1))) := by
    intro j l hl
    have h := witt_weight_comparison N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [fin_cases_one_eq_one] at h
  have hE : ∀ j, ∀ l < packing_count N q t + 1, (witt_coordinate_lift_of_vector p N q d t i ρ₀ a j).coeff l ∈
      weighted_polynomial_subspace p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (packing_count N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [witt_coordinate_lift_of_vector, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [witt_coordinate_lift_of_vector, Fin.cases_succ]
      exact mem_weighted_polynomial_subspace_iff.2 fun a' ha' =>
        (hL p (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (packing_count N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : polynomial_block_index_type N q d), i)) l hl a' ha').2
  have h_loc_8952 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => packing_count N q t + 1)
      (augmented_witt_lift_1 p N q d t i ρ₀ a + witt_matrix_coordinate p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ a)
        (matrix_atlas_transform p N q d t σ B i (h_loc_13883 ρ₀) P) - witt_matrix_coordinate_1 p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ a P ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) *
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (1 * (((packing_count N q t : ℝ) + 1) * γ)) :=
    witt_coordinate_lift_evaluation (matrix_atlas_transform p N q d t σ B i (h_loc_13883 ρ₀) P) h_loc_23490 h_loc_9386 zero_le_one
      (augmented_witt_lift_1 p N q d t i ρ₀ a) (witt_matrix_coordinate p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ a)
      (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) (witt_coordinate_lift_of_vector p N q d t i ρ₀ a) h_loc_24386 hE
          (fun _ => rfl)
  have local_valuation_transfer_of_variable_family : (∏ ρ, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ cn ρ) *
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)) ^ packing_degree_bound_1 N q d t *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P -
      automorphy_coefficient_data p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ cn ρ) *
        X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ₀, i)) ^ (p ^ packing_count N q
            t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W)) *
      ((((disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.f670928 ρ₀, i)) *
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i))) ^ packing_degree_bound_1 N q d t -
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.n' ρ₀, i)) ^
          packing_degree_bound_1 N q d t)) *
      (X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ₀, i)) ^ ((packing_count N q t + 1) * W) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
            (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ cn ρ) *
        X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ₀, i)) ^ (p ^ packing_count N q
            t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W)) *
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.n' ρ₀, i)) ^
          packing_degree_bound_1 N q d t) *
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => packing_count N q t + 1)
        (augmented_witt_lift_1 p N q d t i ρ₀ a + witt_matrix_coordinate p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ a)
          (matrix_atlas_transform p N q d t σ B i (h_loc_13883 ρ₀) P) - witt_matrix_coordinate_1 p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀ a
              P) := by
    rw [hsplit, automorphy_coefficient_data, ← hchain]
    ring
  rw [local_valuation_transfer_of_variable_family]
  have val_151 := normalized_weight_sub_eq h_loc_15943 hme_102 h_le_5096
  have polynomial_product_bound_holds : (∏ ρ ∈ Finset.univ.erase ρ₀, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ cn ρ) *
      X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ₀, i)) ^ (p ^ packing_count N q t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W) ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (((lie_derivation_defects N q d t * packing_degree_bound_1 N q d t : ℕ) : ℝ) - packing_degree_bound_1 N q d
              t - ((packing_count N q t : ℝ) + 1) * γ) := by
    have h1 := prod_pow_mem_weight_filtration (K := PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X (auxiliary_variable_index_1.f670928 ρ, i)))
      cn (fun _ => 1) (fun ρ _ => variable_image_mem_weight_filtration_1 (packing_count N q t) 1 _)
    have h2 := variable_pow_mem_weight_filtration_2 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d)
        (packing_count N q t) 1 (auxiliary_variable_index_1.f670928 ρ₀, i)
      (p ^ packing_count N q t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W)
    refine mem_weight_filtration_of_le_7 (le_of_eq ?_) (mul_mem_weight_filtration_add_2 h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
        ((lie_derivation_defects N q d t * packing_degree_bound_1 N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
          ((lie_derivation_defects N q d t * packing_degree_bound_1 N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ packing_count N q t * (cn ρ₀ - packing_degree_bound_1 N q d t) - (packing_count N q t + 1) * W : ℕ) : ℝ) *
        ((1 : auxiliary_variable_index_1 N q d × Fin d → ℝ) (auxiliary_variable_index_1.f670928 ρ₀, i) / (p : ℝ) ^ packing_count N q t) =
        (cn ρ₀ : ℝ) - packing_degree_bound_1 N q d t - ((packing_count N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, val_151]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have h_loc_11972 := witt_degree_lower_bound N q d t
  have h_loc_21649 : (packing_degree_bound_1 N q d t : ℝ) * (lie_derivation_defects N q d t + 1) + polynomial_family_index_bound N q d t + 1 ≤ witt_degree_bound N q d t := by
    exact_mod_cast h_loc_11972
  have pol_110 : (1 : ℝ) ≤ packing_degree_bound_1 N q d t := by
    have := packing_degree_lower_bound N q d t
    have h4 : 1 ≤ packing_degree_bound_1 N q d t := by omega
    exact_mod_cast h4
  have h_le_4120 : ((lie_derivation_defects N q d t * packing_degree_bound_1 N q d t : ℕ) : ℝ) = (lie_derivation_defects N q d t : ℝ) * packing_degree_bound_1 N q d t := by
    push_cast; ring
  refine add_mem ?_ ?_
  · have hx : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.f670928 ρ₀, i)) *
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)) ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 2 := by
      have h := mul_mem_weight_filtration_add_2 (variable_image_mem_weight_filtration_1 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p)
          (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t) 1 (auxiliary_variable_index_1.f670928 ρ₀, i))
        (variable_image_mem_weight_filtration_1 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t) 1
            (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i))
      refine mem_weight_filtration_of_le_7 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.n' ρ₀, i)) ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 2 :=
      mem_weight_filtration_of_le_7 (by simp only [Pi.one_apply]; norm_num)
          (variable_image_mem_weight_filtration_1 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d)
              (packing_count N q t) 1 _)
    have hle_121 : X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ₀, i)) ^ ((packing_count N q t + 1) * W) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (((packing_count N q t : ℝ) + 1) * γ + γ) := by
      refine mem_weight_filtration_of_le_7 (le_of_eq ?_) (mul_mem_weight_filtration_add_2
          (variable_pow_mem_weight_filtration_2 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t) 1
        (auxiliary_variable_index_1.f670928 ρ₀, i) ((packing_count N q t + 1) * W)) (witt_coordinate_eval N q d t hL i a
            (mem_weight_filtration_of_le_3 h_loc_2914)))
      have hp : (p : ℝ) ^ packing_count N q t ≠ 0 := pow_ne_zero _
          (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, h_loc_15943]
      push_cast
      field_simp
    have hrel : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.f670928 ρ₀, i)) *
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)) -
        disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.n' ρ₀, i)) ∈
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1) (self_pairing_eq_one_of_not_isomorphic N q d t u)
          (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (indexed_disjoint_average_bound N q d t u σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ₀)
    have h := mul_mem_filtered_module (pow_sub_pow_mul_mem (by norm_num) hx hy hle_121 hrel
        (packing_degree_bound_1 N q d t)) polynomial_product_bound_holds
    refine mem_mul_weight_filtration_mono ?_ h
    nlinarith [h_le_4120, h_loc_21649, hγ, pol_110]
  · have h_loc_23879 := pow_mem_weight_filtration_4 (variable_image_mem_weight_filtration_1 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p)
        (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t) 1 (auxiliary_variable_index_1.n' ρ₀, i)) (packing_degree_bound_1 N q d t)
    have h := mul_mem_filtered_module h_loc_8952 (mul_mem_weight_filtration_add_2 polynomial_product_bound_holds h_loc_23879)
    refine mem_mul_weight_filtration_mono ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [h_le_4120, h_loc_21649, hγ, pol_110]
end h_arg_2622

section main

theorem padic_transform_estimate {m N : ℕ} {P' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ weighted_polynomial_subspace p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 D)
    (hfr : ∀ k, P' ∈ weighted_polynomial_submodule_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {k}) L) (hD : D ≤ N * L + S0)
    (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  have hd : ∀ k, L ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {k}) b := fun k => mem_filtration_iff_support.1 (hfr k) b hb
  have h_loc_14278 : ∑ k, finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {k}) b = D := by
    rw [← mem_weighted_polynomial_subspace_iff.1 hP' b hb, singleton_weight_formula 1 b]
    simp
  rw [singleton_weight_formula]
  have hk : ∀ k, (w + c k) * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {k}) b ≤
      w * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {k}) b + (c k * L + (finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_loc_14278, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib,
    h_loc_14278, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem prime_matrix_of_field_bounds (hL : polynomial_height_condition_59) (hS : polynomial_growth_condition_9) (hR : multivariate_polynomial_relation_condition_1)
    (hT : elimination_principle)
    (hF : multivariate_polynomial_family_condition) : polynomial_system_condition_32 := by
  intro N q d t u hN hd p _ hpk R _ σ B h_loc_13883 M M₀ sec_103 j₁ j₂ dif_105 c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, witt_polynomial_substitution, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, h_loc_15943, hWs⟩ := hT p (PrimeLocalAnalysis.padic_matrix_set_transform p) N (packing_count N q t) P γ hP
  have h_loc_15943 := h_loc_15943 hP0
  have h_ne_zero_669 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← mem_weighted_polynomial_subspace_iff.1 hP b hb]
    exact degree_nonneg_of_effective (fun _ => zero_le_one) b
  have h_loc_20465 : ∀ f : Fin (lie_derivation_defects N q d t * packing_degree_bound_1 N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = lie_derivation_defects N q d t * packing_degree_bound_1 N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have h_loc_11830 : ∀ f : Fin (lie_derivation_defects N q d t * packing_degree_bound_1 N q d t) → Fin d, ∃ ρ,
      (packing_count N q t + 1) * polynomial_family_index_bound N q d t + packing_degree_bound_1 N q d t ≤ (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ h_arg_9018 : Fin d, ((packing_count N q t + 1) * polynomial_family_index_bound N q d t + packing_degree_bound_1 N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [h_loc_20465 f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, derivation_defects_mul_packing_degree] at h1
    exact lt_irrefl _ h1
  choose ρ₀ h_le_1312 using h_loc_11830
  have he1 := one_le_derivation_defects N q t hd
  have heR : (0 : ℝ) < lie_derivation_defects N q d t := by exact_mod_cast he1
  have integral_base_eq : (4 : ℝ) + 4 * d * N ≤ packing_degree_bound_1 N q d t := by exact_mod_cast packing_degree_lower_bound N q d t
  have h_loc_11972 := witt_degree_lower_bound N q d t
  have h_loc_21649 : (packing_degree_bound_1 N q d t : ℝ) * (lie_derivation_defects N q d t + 1) + polynomial_family_index_bound N q d t + 1 ≤ witt_degree_bound N q d t := by
    exact_mod_cast h_loc_11972
  have h_loc_19848 : γ ≤ polynomial_family_index_bound N q d t := hγ
  have h_loc_18717 : (polynomial_family_index_bound N q d t : ℝ) = N * (kappa9_1 N q t + kappa8_1 N q) * packing_degree_bound_1 N q d t := by
    unfold polynomial_family_index_bound; push_cast; ring
  refine ⟨∑ f, automorphy_coefficient_data p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have hei_109 := witt_matrix_coordinate_estimate N q d t hL hR σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((packing_count N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num)
          (by norm_num)
      (by norm_num) (fun l => by rw [fin_cases_one_eq_one]; simp) (by norm_num)
      (by rw [fin_cases_one_eq_one]; exact mem_weight_filtration_of_le_3
            (witt_successor_specialization hS (matrix_evaluation_of_weight_bound hL _ hP)))
    have h := witt_matrix_weight_bound N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _
        (fun _ => rfl) rfl hei_109 (h_loc_20465 f)
    refine mem_weight_filtration_of_le_7 ?_ h
    have hme_102 : packing_degree_bound_1 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := h_le_1312 f; omega
    have h_le_5096 : (packing_count N q t + 1) * W ≤ p ^ packing_count N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - packing_degree_bound_1 N q d t) := by
      have h1 : (W : ℝ) ≤ polynomial_family_index_bound N q d t * (p : ℝ) ^ packing_count N q t := by
        rw [h_loc_15943]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h_loc_21736 : W ≤ polynomial_family_index_bound N q d t * p ^ packing_count N q t := by exact_mod_cast h1
      have h2 : (packing_count N q t + 1) * polynomial_family_index_bound N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - packing_degree_bound_1 N q d t := by
        have := h_le_1312 f; omega
      calc (packing_count N q t + 1) * W ≤ (packing_count N q t + 1) * (polynomial_family_index_bound N q d t * p ^ packing_count N q t) :=
            Nat.mul_le_mul_left _ h_loc_21736
        _ = p ^ packing_count N q t * ((packing_count N q t + 1) * polynomial_family_index_bound N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have val_151 := normalized_weight_sub_eq h_loc_15943 hme_102 h_le_5096
    have e1 : ((p ^ packing_count N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - packing_degree_bound_1 N q d t) - (packing_count N
        q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ packing_count N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - packing_degree_bound_1
            N q d t -
          ((packing_count N q t : ℝ) + 1) * γ := by rw [mul_one_div, val_151]
    rw [e1]
    push_cast
    nlinarith [h_loc_21649, h_loc_19848, h_ne_zero_669]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((kappa11_1 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (lie_derivation_defects N q d t : ℝ)) with exc_101
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ kappa11_1 N q d t := by unfold kappa11_1; omega
      rw [hA]; exact_mod_cast h
    have h_loc_5073 : t0 * lie_derivation_defects N q d t = 1 / 2 := by rw [exc_101]; field_simp
    have h_lt_725 : 0 < t0 := by rw [exc_101]; positivity
    set h_loc_16592 : ℝ := ((packing_count N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((kappa9_1 N q t : ℝ) * packing_degree_bound_1 N q d t * ∑ k, c (ρ₀ f) k + N * kappa8_1 N q * packing_degree_bound_1 N q d t) with h_loc_22689
    have hP' := matrix_evaluation_of_weight_bound hL (map_matrix_witt p N q d σ B i (h_loc_13883 (ρ₀ f))) hP
    have h_mem_1677 : matrix_atlas_transform p N q d t σ B i (h_loc_13883 (ρ₀ f)) P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) h_loc_16592 := by
      refine eval_of_mem_shifted_filtration hS _ ?_
      have hw : (fun k : Fin N => (packing_count N q t :
          ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
              Fin (N + 1) → ℝ) k.succ) =
          fun k => ((packing_count N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := padic_transform_estimate (w := ((packing_count N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (kappa9_1 N q t : ℝ) * packing_degree_bound_1 N q d t) (S0 := N * kappa8_1 N q * packing_degree_bound_1 N q d t)
        (fun k => by have := hfr (h_loc_13883 (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [h_loc_18717] at h_loc_19848; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine mem_weight_filtration_of_le_7 (le_of_eq ?_) h
      rw [h_loc_22689]
      try ring
    have hei_109 := witt_matrix_coordinate_estimate N q d t hL hR σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i (ρ₀ f) a P
      (fun x => auxiliary_variable_weight_2 N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0)
          (2 * A + t0 + 2) 2
      (2 * A + t0 - 2 * d * N) h_loc_16592 rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith
              [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) h_mem_1677
    have h := witt_matrix_weight_bound N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i (ρ₀ f) _ W a P
        (fun x => auxiliary_variable_weight_2 N q d t c h' x.1)
      (2 * A + t0) (3 * A - ((kappa9_1 N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * kappa8_1 N q) + t0) _
          (fun _ => rfl) rfl hei_109 (h_loc_20465 f)
    refine mem_weight_filtration_of_le_7 ?_ h
    rw [packing_degree_estimate_1 N q t u hd h']
    have hme_102 : packing_degree_bound_1 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := h_le_1312 f; omega
    have h_le_5096 : (packing_count N q t + 1) * W ≤ p ^ packing_count N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - packing_degree_bound_1 N q d t) := by
      have h1 : (W : ℝ) ≤ polynomial_family_index_bound N q d t * (p : ℝ) ^ packing_count N q t := by
        rw [h_loc_15943]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h_loc_21736 : W ≤ polynomial_family_index_bound N q d t * p ^ packing_count N q t := by exact_mod_cast h1
      have h2 : (packing_count N q t + 1) * polynomial_family_index_bound N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - packing_degree_bound_1 N q d t := by
        have := h_le_1312 f; omega
      calc (packing_count N q t + 1) * W ≤ (packing_count N q t + 1) * (polynomial_family_index_bound N q d t * p ^ packing_count N q t) :=
            Nat.mul_le_mul_left _ h_loc_21736
        _ = p ^ packing_count N q t * ((packing_count N q t + 1) * polynomial_family_index_bound N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have val_151 := normalized_weight_sub_eq h_loc_15943 hme_102 h_le_5096
    have e1 : ((p ^ packing_count N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - packing_degree_bound_1 N q d t) - (packing_count N
        q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ packing_count N q t) =
            (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - packing_degree_bound_1 N q d t -
          ((packing_count N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← val_151]; ring
    rw [e1, h_loc_22689, ← hA]
    push_cast
    have h_le_4120 : (lie_derivation_defects N q d t : ℝ) * packing_degree_bound_1 N q d t * t0 = packing_degree_bound_1 N q d t / 2 := by
      rw [mul_comm (lie_derivation_defects N q d t : ℝ), mul_assoc, mul_comm (lie_derivation_defects N q d t : ℝ) t0, h_loc_5073]; ring
    linarith [h_le_4120, integral_base_eq]
  · have int_109 : (∑ ρ, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.f670928 ρ, i))) ^ (lie_derivation_defects N q d t * packing_degree_bound_1 N q d t) =
        ∑ f : Fin (lie_derivation_defects N q d t * packing_degree_bound_1 N q d t) → Fin d, ∏ ρ,
            disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have local_valuation_transfer_of_variable_family : witt_polynomial_substitution p N q d t (packing_count N q t + 1) i a P - ∑ f,
        automorphy_coefficient_data p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ^ packing_degree_bound_1 N q d t -
          ((∑ ρ, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (X (auxiliary_variable_index_1.f670928 ρ, i))) ^
            lie_derivation_defects N q d t * disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i))) ^ packing_degree_bound_1 N q d t) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
              (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P +
        ∑ f : Fin (lie_derivation_defects N q d t * packing_degree_bound_1 N q d t) → Fin d,
          ((∏ ρ, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (auxiliary_variable_index_1.f670928 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)) ^
              packing_degree_bound_1 N q d t *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
                (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P -
          automorphy_coefficient_data p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i (ρ₀ f)
              (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← int_109, witt_polynomial_substitution, mul_pow, ← pow_mul]
      ring
    rw [local_valuation_transfer_of_variable_family]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ =>
        indexed_witt_transform_bound N q d t u hL hS hF σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i
      (ρ₀ f) _ W a P γ (dif_105 i (h_loc_13883 (ρ₀ f))) hP h_ne_zero_669 hγ h_loc_15943 hWs (h_le_1312 f) (h_loc_20465 f))
    have hx : disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_bounded_degree_map, i)) ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((lie_derivation_defects N q d t : ℝ) + 1) :=
      mem_weight_filtration_of_le_7 (by simp only [Pi.one_apply]; linarith)
          (variable_image_mem_weight_filtration_1 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d)
              (packing_count N q t) 1 _)
    have hs : ∑ ρ, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.f670928 ρ, i)) ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      mem_weight_filtration_of_le_7 (by simp only [Pi.one_apply]; rfl)
          (variable_image_mem_weight_filtration_1 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d)
              (packing_count N q t) 1 _)
    have hy : (∑ ρ, disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (auxiliary_variable_index_1.f670928 ρ, i))) ^ lie_derivation_defects N q d t *
          disjoint_average_norm_dist_bounds p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)) ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((lie_derivation_defects N q d t : ℝ) + 1) :=
      mem_weight_filtration_of_le_7 (by simp only [Pi.one_apply, mul_one]; rfl)
        (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hs (lie_derivation_defects N q d t)) (variable_image_mem_weight_filtration_1 (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p)
            (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t) 1 (auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing, i)))
    have h := pow_sub_pow_mul_mem (by positivity) hx hy
        (witt_coordinate_eval N q d t hL i a (mem_weight_filtration_of_le_3 hP))
      (witt_eval_coordinate N q d t u σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i) (packing_degree_bound_1 N q d t)
    refine mem_mul_weight_filtration_mono ?_ h
    nlinarith [h_loc_21649, h_loc_19848, h_ne_zero_669]
end main

theorem prime_matrix_rank_estimate : polynomial_system_condition_32 :=
  prime_matrix_of_field_bounds prime_finite_index_property prime_field_polynomial_property_1 prime_field_extension_property prime_field_reduction
      prime_matrix_reduction_2


end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
