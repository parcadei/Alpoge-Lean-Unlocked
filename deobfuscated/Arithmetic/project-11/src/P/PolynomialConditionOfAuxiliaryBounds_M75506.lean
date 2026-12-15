import P.DegreeGrowthBound_M10391
import P.DimensionBound_M74725

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

abbrev constant_pair (n : ℕ) : Fin 2 → ℕ := fun _ => n

def witt_pair_lift (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) :=
  WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))) α * exists_universal_support_polynomial p (constant_pair n)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 0 +
    WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))) β * exists_universal_support_polynomial p (constant_pair n)
        (PrimeLocalAnalysis.padic_matrix_set_transform p) 1

def eval_bivariate_int_polynomial_witt (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p
    (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) :=
  aeval (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) F

def witt_coordinate_ideal {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (Pol_101 K dep)) (t : ℝ) : Ideal (Pol_101 K dep) :=
  Ideal.span
      ((weighted_polynomial_submodule_1 p (fun _ : Unit => n) K 1 t).map
      (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (Pol_101 K dep))

def binary_to_ternary_substitution (p : ℕ) [Fact p.Prime] (n : ℕ) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (constant_pair n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : RelationTerm (fun _ : Fin 3 => n))

def witt_lift_of_bivariate_polynomial (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittCoordinateLift p Unit (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n) :=
  fun j => aeval (exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (lift_binary_equation F j)

def polynomial_degree_principle : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → ridout_form_condition d F → exists_partial_specialization_lift F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ w_arith.derivation_finset_prod D ≤ (2 * d) ^ 3 * (1 + Real.log (CompatibleTorsionAction F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬
        (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ exists_partial_specialization_lift F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) F)

def tower_polynomial_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ exists_partial_specialization_lift F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) F) →
    ∃ α β : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
        (∀ j < n, (eval_bivariate_int_polynomial_witt p n F).coeff j = (∏ i, witt_pair_lift p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j →
          (α i * β j - α j * β i).coeff 0 ≠ 0

def exists_weighted_polynomial_in_witt_ideals (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n), Q ≠ 0 ∧ Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 e ∧
      ∀ i, Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n (α i) (β i)) ν

def polynomial_tail_condition : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * ridout_bound n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
        exists_weighted_polynomial_in_witt_ideals n d e ν

def polynomial_atlas_condition_16 : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) →
        exists_weighted_polynomial_in_witt_ideals n d e ν

def mul_mem_product_filtration_of_mem_factors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
        (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E →
    (∀ i, Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n (α i) (β i)) t) →
    disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (∏ i, witt_pair_lift p n (α i) (β i)) t

def deriv_mem_filtration_sub_weight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))
    (ν c : ℝ) (I : Mat_100 (constant_pair n)), Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) ν →
        finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c →
    D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) (ν - c)

def exists_homogeneous_threshold_ideal_witness : Prop :=
  ∀ (n N₁ : ℕ) (p : ℕ) [Fact p.Prime], 1 ≤ n → size_bound_3 (2 * (n - 1)) N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] (Q : Pol_101 K (constant_pair n)) (γ : ℝ), Q ≠ 0 →
        Q ∈ weighted_polynomial_subspace p (constant_pair n) K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ size_bound_3 (2 * (n - 1)) N₁ ∧ disjoint_average_norm_dist_bounds p (constant_pair n) K h ∈ polynomial_threshold_ideal p (4 * n - 1) Q

def binary_homogeneous_bezout_bounds : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def homogeneous_witt_approximation_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ)
      (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ weighted_polynomial_subspace p (constant_pair n)
        (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E →
    E ≤ k → A ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (eval_bivariate_int_polynomial_witt p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤
        (d * (1 + s) - κ) * lam →
    ∃ P ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ⊓
        weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      binary_to_ternary_substitution p n A - P ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) * weight_filtration_1 p
          (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E

def witt_graph_eval_ne_zero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬
      (p : ℤ) ∣ x * y →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 3 => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (graph_coordinates F x y))
      (disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def polynomial_atlas_condition_4 : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → ridout_bound n (c * s) ≤ c
      * ridout_bound n s

def parameter_bound_condition (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    size_bound_3 (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def polynomial_decay_condition : Prop :=
  polynomial_atlas_condition_4 → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ridout_condition n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, degree_growth_condition_2 n d (dimension_bound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        parameter_bound_condition n d (dimension_bound n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * ridout_bound n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def polynomial_minor_condition_2 : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, degree_growth_condition_with_real_parameter n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), degree_growth_condition_2 n d (dimension_bound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      parameter_bound_condition n d (dimension_bound n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def auxiliary_exponent_of_polynomial_bounds : Prop :=
  polynomial_degree_principle → tower_polynomial_condition → mul_mem_product_filtration_of_mem_factors → deriv_mem_filtration_sub_weight →
      exists_homogeneous_threshold_ideal_witness → binary_homogeneous_bezout_bounds → homogeneous_witt_approximation_condition → witt_graph_eval_ne_zero →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → parameter_bound_condition n d k K h e t₀ ν →
        exists_weighted_polynomial_in_witt_ideals n d e ν →
      auxiliary_exponent_condition n d k K h e t₀ κ

theorem combine_polynomial_hypotheses (hC : polynomial_atlas_condition_4) (hP : polynomial_decay_condition) (h5 :
    polynomial_tail_condition)
    (hA : auxiliary_exponent_of_polynomial_bounds) (h1 : polynomial_degree_principle)
    (h2 : tower_polynomial_condition) (h4 : mul_mem_product_filtration_of_mem_factors) (abv_100 : deriv_mem_filtration_sub_weight)
        (h7 : exists_homogeneous_threshold_ideal_witness) (h_loc_9582 : binary_homogeneous_bezout_bounds) (h_loc_102 : homogeneous_witt_approximation_condition)
    (hlo_156 : witt_graph_eval_ne_zero) : admissible_growth_condition dimension_bound ridout_condition := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem polynomial_condition_of_auxiliary_bounds (hP : polynomial_minor_condition_2) (h5 :
    polynomial_atlas_condition_16)
    (hA : auxiliary_exponent_of_polynomial_bounds) (h1 : polynomial_degree_principle) (h2 : tower_polynomial_condition)
    (h4 : mul_mem_product_filtration_of_mem_factors) (abv_100 : deriv_mem_filtration_sub_weight) (h7 : exists_homogeneous_threshold_ideal_witness)
        (h_loc_9582 : binary_homogeneous_bezout_bounds) (h_loc_102 : homogeneous_witt_approximation_condition) (hlo_156 : witt_graph_eval_ne_zero) :
    admissible_growth_condition dimension_bound degree_growth_condition_with_real_parameter := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end ExplicitBounds_1.PolynomialGrowthBounds
