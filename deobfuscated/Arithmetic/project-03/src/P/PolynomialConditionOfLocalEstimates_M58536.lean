module
public import P.DegreeGrowthBound_M10391

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

abbrev constant_pair (n : ℕ) : Fin 2 → ℕ := fun _ => n

def witt_pair_lift (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) :=
  WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))) α * exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 0 +
    WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))) β * exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1

def eval_bivariate_int_polynomial_witt (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) :=
  aeval (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) F

def witt_coordinate_ideal {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (Pol_101 K dep)) (t : ℝ) : Ideal (Pol_101 K dep) :=
  Ideal.span ((weighted_polynomial_submodule_1 p (fun _ : Unit => n) K 1 t).map (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (Pol_101 K dep))

def padic_pair_to_triple (p : ℕ) [Fact p.Prime] (n : ℕ) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : RelationTerm (fun _ : Fin 3 => n))

def padic_transform_box (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittCoordinateLift p Unit (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n) :=
  fun j => aeval (exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (lift_binary_equation F j)

def polynomial_degree_reduction : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → ridout_form_condition d F → exists_partial_specialization_lift F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ derivation_finset_prod D ≤ (2 * d) ^ 3 * (1 + Real.log (CompatibleTorsionAction F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ exists_partial_specialization_lift F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) F)

def witt_pair_factorization_spec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ exists_partial_specialization_lift F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) F) →
    ∃ α β : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), (∀ j < n, (eval_bivariate_int_polynomial_witt p n F).coeff j = (∏ i, witt_pair_lift p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0

def uniform_degree_bound_1 (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n), Q ≠ 0 ∧ Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 e ∧
      ∀ i, Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n (α i) (β i)) ν

def uniform_degree_bound_of_ridout_inequality : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * ridout_bound n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 → uniform_degree_bound_1 n d e ν

def uniform_degree_bound_of_lambda_inequality : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) → uniform_degree_bound_1 n d e ν

def polynomial_degree_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) → (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E →
    (∀ i, Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n (α i) (β i)) t) →
    disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (∏ i, witt_pair_lift p n (α i) (β i)) t

def polynomial_size_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))
    (ν c : ℝ) (I : Mat_100 (constant_pair n)), Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) ν → finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c →
    D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) (ν - c)

def polynomial_degree_conclusion : Prop :=
  ∀ (S N₁ : ℕ) (p : ℕ) [Fact p.Prime], polynomial_rank_bound S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : Pol_101 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weighted_polynomial_subspace p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ polynomial_rank_bound S N₁ ∧
        disjoint_average_norm_dist_bounds p dep K h ∈ polynomial_threshold_ideal p (2 * S) Q

def polynomial_support_property : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def form_coefficient_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E →
    E ≤ k → A ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (eval_bivariate_int_polynomial_witt p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    ∃ P ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ⊓
        weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      padic_pair_to_triple p n A - P ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (padic_transform_box p n F) * weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E

def witt_graph_evaluation_ne_zero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 3 => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (graph_coordinates F x y))
      (disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def binomial_majority_tail_scaling : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → ridout_bound n (c * s) ≤ c * ridout_bound n s

def auxiliary_index_condition (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * (n - 1) ≤ ν ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧ polynomial_rank_bound (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def polynomial_specialization_condition_64 : Prop :=
  binomial_majority_tail_scaling → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ridout_condition n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, degree_growth_condition_2 n d (polynomial_elimination_degree_bound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧ auxiliary_index_condition n d (polynomial_elimination_degree_bound n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * ridout_bound n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def multivariate_relation_condition_8 : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, degree_growth_condition_with_real_parameter n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), degree_growth_condition_2 n d (polynomial_elimination_degree_bound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      auxiliary_index_condition n d (polynomial_elimination_degree_bound n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def form_specialization_condition : Prop :=
  polynomial_degree_reduction → witt_pair_factorization_spec → polynomial_degree_property → polynomial_size_property → polynomial_degree_conclusion → polynomial_support_property → form_coefficient_condition → witt_graph_evaluation_ne_zero →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → auxiliary_index_condition n d k K h e t₀ ν → uniform_degree_bound_1 n d e ν →
      auxiliary_exponent_condition n d k K h e t₀ κ

theorem polynomial_condition_of_local_estimates (hC : binomial_majority_tail_scaling) (hP : polynomial_specialization_condition_64) (h5 : uniform_degree_bound_of_ridout_inequality) (hA : form_specialization_condition) (h1 : polynomial_degree_reduction)
    (h2 : witt_pair_factorization_spec) (h4 : polynomial_degree_property) (abv_100 : polynomial_size_property) (h7 : polynomial_degree_conclusion) (h_loc_9582 : polynomial_support_property) (h_loc_102 : form_coefficient_condition)
    (hlo_156 : witt_graph_evaluation_ne_zero) : polynomial_identity_condition_4 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem polynomial_implication_of_local_estimates (hP : multivariate_relation_condition_8) (h5 : uniform_degree_bound_of_lambda_inequality) (hA : form_specialization_condition) (h1 : polynomial_degree_reduction) (h2 : witt_pair_factorization_spec)
    (h4 : polynomial_degree_property) (abv_100 : polynomial_size_property) (h7 : polynomial_degree_conclusion) (h_loc_9582 : polynomial_support_property) (h_loc_102 : form_coefficient_condition) (hlo_156 : witt_graph_evaluation_ne_zero) :
    admissible_polynomial_family degree_growth_condition_with_real_parameter := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end w_arith.Roth_1
