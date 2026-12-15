module
public import P.PolynomialEstimateOfPrimeIdeal_M04309
public import P.MulMemMulWeightFiltration_M39652
import P.BoxParametrizationBot_M08473

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem mul_mono_1 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (Pol_101 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem polynomial_map_power_identity {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (B : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) :
    padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * B) =
      disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (level_polynomial_data R) ℤ)) ^ K *
        padic_polynomial_substitution_1 p n R B := by
  have form_nonneg_of_mem : 0 < n := hn
  have hu : padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1)) =
      disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 1)) := by
    rw [disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (dep := constant_pair n) ⟨((1 : Fin 2), 0), form_nonneg_of_mem⟩,
      MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (dep := fun _ : level_polynomial_data R => n) ⟨((Sum.inl 1 : level_polynomial_data R), 0), form_nonneg_of_mem⟩]
    simp only [map_pow, padic_polynomial_substitution_1]
    exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
  rw [map_mul, map_pow, hu, map_X]

theorem witt_vector_polynomial_lift (hS : witt_substitution_filtered_reduction) (hY : witt_power_mul_filtered_membership) (hE : witt_level_weight_filtered_membership) (abv_100 : polynomial_degree_property) (h5 : polynomial_size_property)
    {p : ℕ} [Fact p.Prime] {n d k R K g e t₀ ν : ℕ} {lam s M γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)} {τ : level_polynomial_data R → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (h_finite_128 : ∀ j < n, (eval_bivariate_int_polynomial_witt p n F).coeff j = (∏ i, witt_pair_lift p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 e)
    (h_loc_3257 : ∀ i, Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (h_loc_23653 : R * (K + e) ≤ k) (ht₀ : 3 ≤ t₀) (homogeneous_pred : 0 ≤ lam) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (h_loc_14898 : M ≤ d * (1 + s)) (hτ : ∀ l, 0 ≤ τ l) (h_le_4907 : τ (Sum.inl 0) ≤ (1 + s) * lam)
    (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) (hτ2 : τ (Sum.inl 2) ≤ M * lam)
    (I : Mat_100 (constant_pair n)) (hI : (t₀ : ℝ) + finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ν) :
    ∃ P ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) τ
        (initial_tail_weight (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) γ₁)
        (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R j f)) ^
          initial_weight_vector R (n - 1) K g t₀ j f) 1,
      padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) - P ∈
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (K + e) (bivariate_witt_lift p n R F) *
          weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (K + e) := by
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
    rw [witt_coordinate_ideal_congr h_finite_128]
    have h_ne_zero_575 := abv_100 p n d t₀ α β (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) ((e : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 I) hn hd hprim hind h_loc_18705 h_loc_19869
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h_ne_zero_575
  have hlo_123 : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact homogeneous_transform_mem h0 (isHomogeneous_X_pow _ _)
  have h_loc_4851 := mul_mem_filtration_add hlo_123 h_loc_18705
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ R F _ _ lam s M τ hn hd hF h_loc_4851 (by push_cast; linarith) hA homogeneous_pred hs hM
    h_loc_14898 hτ h_le_4907 hτ1 hτ2
  rw [Nat.cast_add] at hP hR
  obtain ⟨hP', h_loc_542⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, h_arg_8748⟩ := Submodule.mem_inf.1 hP'
  refine ⟨P, ?_, hR⟩
  have h_loc_6280 : P ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k : ℝ) :=
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hP1 a ha).trans hk'
  have h_le_4664 : (K : ℝ) + ((e : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 I) ≤ (K : ℝ) + e := by linarith
  have h_loc_6642 : P ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) :=
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h_arg_8748 a ha).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left h_le_4664 (by linarith)) _) homogeneous_pred)
  have h_le_6141 : padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) - P ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) * weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k :=
    mul_mono_1 (witt_associated_submodule_mono _ hk) (fun x hx => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hx a ha).trans hk') hR
  have hB : padic_polynomial_substitution_1 p n R (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) ∈
      weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((k - K : ℕ) : ℝ) := by
    have hle : (e : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((k - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    exact MultivariatePolynomials_1.rename_mem_weight_filtration (φ := binary_variable_index R) (fun _ => rfl)
      (mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h_loc_18705 a ha).le.trans hle)
  have h_mem_1062 : P ∈ (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
      {disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (level_polynomial_data R) ℤ)) ^ K} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F)) * weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
    have h1 := hY p n k R K F _ hn (by omega) hB
    rw [← polynomial_map_power_identity hn] at h1
    have h2 := sub_mem h1 (mul_mono_1 le_sup_right le_rfl h_le_6141)
    rwa [sub_sub_cancel] at h2
  have hg : ((t₀ - 2 : ℕ) : ℝ) + 1 = (t₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h_le_6047 : P ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((K : ℝ) + e) ⊓
      weighted_polynomial_submodule_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (level_height R) (((t₀ - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, h_loc_542⟩
  have h_loc_8860 : ∀ e' : Fin R, ((e' : ℕ) + 1 : ℝ) * ((K : ℝ) + e) ≤ k := fun e' => by
    have h1 : ((e' : ℕ) + 1) * (K + e) ≤ k := (Nat.mul_le_mul_right _ e'.isLt).trans h_loc_23653
    exact_mod_cast h1
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_loc_6280, h_loc_6642⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)⟩)
  · exact mul_mono_1 le_sup_left le_rfl h_mem_1062
  · have hU : disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R 0 (Sum.inl 1))) ^
          initial_weight_vector R (n - 1) K g t₀ 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n)) h_loc_6280
    rw [one_mul] at h1
    simp only [hU]
    exact mul_mono_1 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact mul_mono_1 le_sup_left le_rfl (hE p n k R F (t₀ - 2) e' _ P hn (h_loc_8860 e') h_le_6047)

end w_arith.Roth_1
