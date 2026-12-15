module
public import P.PolynomialEstimateOfPrimeIdeal_M04309
public import P.MulMemMulWeightFiltration_M39652
public import P.DisjointAverageNormDistBounds_M58801
import P.BoxParametrizationBot_M08473

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem mul_mono_1 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (Pol_101 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem level_polynomial_estimate (hB : polynomial_support_property) {p : ℕ} [Fact p.Prime] {n k R K e H δ t₀ : ℕ}
    {c lam s γ₀ : ℝ} {F : MvPolynomial (Fin 2) ℤ} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)}
    {f : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)} {τ : level_polynomial_data R → ℝ} (hn : 1 ≤ n) (eq_zero_of_rat_mul_integral : f ≠ 0)
    (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H) (hk : 5 * H + e ≤ k) (hQ : Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 e)
    (h_loc_11879 : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) f ∈ polynomial_threshold_ideal p c Q)
    (h0 : ∀ I : Mat_100 (constant_pair n), finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c →
      ∃ P ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) τ (initial_tail_weight γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R j f)) ^
            initial_weight_vector R (n - 1) K (3 * H) t₀ j f) 1,
        padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) - P ∈
          associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (K + e) (bivariate_witt_lift p n R F) *
            weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (K + e))
    (h_le_4907 : τ (Sum.inl 0) ≤ (1 + s) * lam) (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) :
    disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) τ (initial_tail_weight γ₀ (lam * (4 * H * (1 + s))))
        (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R j f)) ^
          initial_weight_vector R (n - 1) K (3 * H) t₀ j f) 2 := by
  have h_loc_23798 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have form_nonneg_of_mem : 0 < n := hn
  have h_loc_10894 : ∀ l : level_polynomial_data R, disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) =
      X (⟨(l, 0), form_nonneg_of_mem⟩ : RelationTerm fun _ : level_polynomial_data R => n) ^ p ^ (n - 1) := fun l => by
    rw [disjoint_average_norm_dist_bounds, aeval_X, MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (dep := fun _ : level_polynomial_data R => n) ⟨(l, 0), form_nonneg_of_mem⟩]
    rfl
  have h_loc_5482 : ∀ ω : level_polynomial_data R → ℝ,
      disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        weighted_polynomial_subspace p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (((2 * H : ℕ) : ℝ) * (ω (Sum.inl 0) + ω (Sum.inl 1))) :=
    fun ω => by
      rw [map_mul]
      exact pow_mem_weighted_polynomial_subspace (mul_mem_filtration_add (variable_image_mem_weighted_subspace ω (l := Sum.inl 0) hn) (variable_image_mem_weighted_subspace ω (l := Sum.inl 1) hn)) _
  have h_loc_6245 : ∀ g : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p), padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) g) =
      disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename (binary_variable_index R) g) := fun g => by
    have h : (padic_polynomial_substitution_1 p n R).comp (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) =
        (disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)).comp (rename (binary_variable_index R)) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, h_loc_10894,
        disjoint_average_norm_dist_bounds, aeval_X, MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (dep := constant_pair n) ⟨(i, 0), form_nonneg_of_mem⟩, map_pow, padic_polynomial_substitution_1]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    exact DFunLike.congr_fun h g
  have h_loc_13644 : ∀ {γ : ℝ} {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)}, P ∈ weight_filtration_1 p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ →
      padic_polynomial_substitution_1 p n R P ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := fun hP =>
    MultivariatePolynomials_1.rename_mem_weight_filtration (φ := binary_variable_index R) (fun _ => rfl) hP
  have hmono : ∀ {γ γ' : ℝ} {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n}, γ ≤ γ' →
      P ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ →
      P ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ' := fun h hP =>
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hP a ha).trans h
  have core : ∀ a : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p), a.totalDegree ≤ 4 * H →
      padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (a * (X 1 ^ (H - δ) * f))) ∈
        (associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) ⊔
          null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) τ (initial_tail_weight γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R j f)) ^
              initial_weight_vector R (n - 1) K (3 * H) t₀ j f) 1) *
          weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
    intro a ha
    have hfe : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) f ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 δ :=
      homogeneous_transform_mem (fun _ => hn) hf
    have hlo_136 := exists_filtered_derivative_representation hQ hfe h_loc_11879
    set c₀ := disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (a * (X 1 ^ (H - δ) * f)) =
        c₀ * disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) f = B at hlo_136 ⊢
    induction hlo_136 using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add c₀, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1 ^ (H - δ - K) * a) * A) with hC
      have ten_101 : (X 1 : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ (H - δ) = X 1 ^ K * X 1 ^ (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : padic_polynomial_substitution_1 p n R (c₀ * (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q * A)) =
          padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) * C := by
        rw [hC, ← map_mul (padic_polynomial_substitution_1 p n R), hc₀, ten_101]
        congr 1
        simp only [map_mul, map_pow]
        ring
      have h_mem_1820 : C ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine h_loc_13644 (mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 (mul_mem_weight_filtration_add_2 (mem_weight_filtration_of_degree_le (fun _ => hn)
          (m := H - δ - K + 4 * H) ?_) hA) b hb).trans ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel (padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K *
        D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q)) P, add_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mul_mem_mul_weight_filtration hR h_mem_1820
        have h2 : associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (K + e) (bivariate_witt_lift p n R F) *
            weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) *
              weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k :=
          mul_mono_1 (witt_associated_submodule_mono _ (by omega)) fun x hx => hmono (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this) hx
        exact mul_mono_1 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (hmono ?_ h_mem_1820)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (PrimeLocalAnalysis.padic_matrix_set_transform p) f δ H eq_zero_of_rat_mul_integral hf (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
            {disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (binary_variable_index R w)) ^ (3 * H)} ⊔
          associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) ⊔
          null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) τ (initial_tail_weight γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R j f)) ^
              initial_weight_vector R (n - 1) K (3 * H) t₀ j f) 1) *
          weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
    intro w a b ha hb hw
    have hE : disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
        padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (a * (X 1 ^ (H - δ) * f))) +
          disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (binary_variable_index R w)) ^ (3 * H) *
            padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) b) := by
      have e1 : disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
          padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [h_loc_6245]
        simp only [map_pow, map_mul, rename_X]
        rfl
      have e2 : padic_polynomial_substitution_1 p n R (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X w ^ (3 * H))) =
          disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (binary_variable_index R w)) ^ (3 * H) := by
        rw [h_loc_6245]
        simp only [map_pow, rename_X]
      rw [e1, hw, map_add, map_add, map_mul (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) b, map_mul (padic_polynomial_substitution_1 p n R), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _ (mul_mono_1 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (hmono ?_ (h_loc_13644 (mem_weight_filtration_of_degree_le (fun _ => hn) hb)))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  have h_loc_3096 : disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k :=
    mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 (h_loc_5482 1) a ha).le.trans (by
      simp only [Pi.one_apply]
      push_cast
      nlinarith)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_loc_3096, ?_⟩, ?_⟩)
  · refine mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 (h_loc_5482 τ) a ha).le.trans ?_
    show ((2 * H : ℕ) : ℝ) * (τ (Sum.inl 0) + τ (Sum.inl 1)) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_le_4907 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R 1 (Sum.inl 0))) ^
            initial_weight_vector R (n - 1) K (3 * H) t₀ 1 (Sum.inl 0) =
          disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (binary_variable_index R 0)) ^ (3 * H) := by
        show disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 0))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R 1 (Sum.inl 1))) ^
            initial_weight_vector R (n - 1) K (3 * H) t₀ 1 (Sum.inl 1) =
          disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (binary_variable_index R 1)) ^ (3 * H) := by
        show disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have hU : disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R 1 (Sum.inr e'))) ^
            initial_weight_vector R (n - 1) K (3 * H) t₀ 1 (Sum.inr e') = 1 := pow_zero _
      have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
        (1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n)) h_loc_3096
      rw [one_mul] at h1
      simp only [hU]
      exact mul_mono_1 (le_sup_left.trans le_sup_left) le_rfl h1

end w_arith.Roth_1
