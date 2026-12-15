import P.PolynomialConditionOfAuxiliaryBounds_M75506
import P.MemIffSupportWeightLe_M28137
import P.DisjointAverageNormDistBounds_M58801
import P.WeightSingle_M81211

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem witt_coordinate_ideal_congr_1 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (Pol_101 K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    witt_coordinate_ideal p K dep n f t = witt_coordinate_ideal p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [witt_coordinate_ideal, witt_coordinate_ideal, he]

private theorem mem_binary_padic_weight_filtration_of_le {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep}
        (hQ : Q ∈ weight_filtration_1 p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem associated_submodule_mono_of_le {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (h : k ≤ k') : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => mem_binary_padic_weight_filtration_of_le hk hx)

private theorem mul_mono_1 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (Pol_101 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem binary_to_ternary_norm_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    binary_to_ternary_substitution p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K) =
      disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K := by
  have hu : binary_to_ternary_substitution p n ((exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1).coeff 0) =
      (exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (MultivariatePolynomials_1.map_rename_universal_witt (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (h_loc_2562 := constant_pair n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow, hu]

theorem padic_atlas_estimate (hS : homogeneous_witt_approximation_condition) (abv_100 : mul_mem_product_filtration_of_mem_factors)
    (h5 : deriv_mem_filtration_sub_weight) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (h_finite_128 : ∀ j < n, (eval_bivariate_int_polynomial_witt p n F).coeff j = (∏ i, witt_pair_lift p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 e)
    (h_loc_3257 : ∀ i, Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (homogeneous_pred : 0 ≤ lam)
        (hs : 0 ≤ s)
    (h_le_4907 : 0 ≤ τ 0) (h_le_4732 : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (h_le_6275 : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (h_arg_5603 : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : Mat_100 (constant_pair n)) (hI : (t₀ : ℝ) + finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ν) :
    ∃ P ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) τ
        (initial_tail_weight (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
            (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (initial_or_shifted_pair j f)) ^ initial_degree_pair K
            g j f) 1,
      binary_to_ternary_substitution p n
          (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) - P ∈
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (K + e) (witt_lift_of_bivariate_polynomial p n F) * weight_filtration_1 p (fun _ : Fin 3 => n)
            (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ constant_pair n l := fun _ => hn
  have h_loc_21260 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_loc_19869 : ∀ i, D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q ∈
      witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (h_loc_3257 i) (by linarith)
    rwa [sub_sub_cancel] at this
  have h_loc_18705 : D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((e : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 I) :=
    derivative_mem_weighted_subspace I hQ
  have hA : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q ∈
      witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (eval_bivariate_int_polynomial_witt p n F) (t₀ : ℝ) := by
    rw [witt_coordinate_ideal_congr_1 h_finite_128]
    have h_ne_zero_575 := abv_100 p n d t₀ α β (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q)
        ((e : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 I) hn hd hprim hind h_loc_18705 h_loc_19869
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h_ne_zero_575
  have hlo_123 : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
      (K : ℝ) := by
    rw [← map_pow]
    exact homogeneous_transform_mem h0 (isHomogeneous_X_pow _ _)
  have h_loc_4851 := mul_mem_filtration_add hlo_123 h_loc_18705
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF h_loc_4851
      (by push_cast; linarith) hA hκ homogeneous_pred hs
    h_le_4907 h_le_4732 hτ1 h_le_6275 hτ2 h_arg_5603
  rw [Nat.cast_add] at hP
  have h_le_4664 : (K : ℝ) + ((e : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, mul_mono_1 le_rfl (fun x hx => mem_binary_padic_weight_filtration_of_le h_le_4664 hx) hR⟩
  have h_loc_6280 : P ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k : ℝ) :=
    mem_binary_padic_weight_filtration_of_le hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_loc_6642 : P ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    mem_binary_padic_weight_filtration_of_le (mul_le_mul_of_nonneg_left (by linarith) homogeneous_pred) (Submodule.mem_inf.1 hP).2
  have matrix_geometry_eq : binary_to_ternary_substitution p n (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) ∈ weight_filtration_1 p (fun _ : Fin 3 => n)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k : ℝ) :=
    MultivariatePolynomials_1.rename_mem_weight_filtration (φ := Fin.castSucc) (fun _ => rfl)
      (mem_binary_padic_weight_filtration_of_le (by linarith) (mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h_loc_18705 a ha).le))
  have hcases : ∀ (M : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n))
      (u : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n),
      (u = disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {u} ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
          (witt_lift_of_bivariate_polynomial p n F) ⊔ M) *
        weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : binary_to_ternary_substitution p n
        (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) ∈
          (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K} ⊔
            associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) ⊔ M) * weight_filtration_1 p (fun _ : Fin 3 => n)
                (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k : ℝ) := by
        rw [map_mul, binary_to_ternary_norm_pow]
        exact mul_mono_1 (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) matrix_geometry_eq)
      have h2 : binary_to_ternary_substitution p n
          (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) - P ∈
          (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K} ⊔
            associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) ⊔ M) * weight_filtration_1 p (fun _ : Fin 3 => n)
                (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k : ℝ) :=
        mul_mono_1
            ((associated_submodule_mono_of_le (witt_lift_of_bivariate_polynomial p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => mem_binary_padic_weight_filtration_of_le (h_le_4664.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 3 => n)) h_loc_6280
      rw [one_mul] at this
      exact mul_mono_1 (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_loc_6280, h_loc_6642⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [initial_or_shifted_pair, initial_degree_pair]

end ExplicitBounds_1.PolynomialGrowthBounds
