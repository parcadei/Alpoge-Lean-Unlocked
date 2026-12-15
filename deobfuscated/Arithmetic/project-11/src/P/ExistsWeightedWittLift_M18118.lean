import P.MemBinaryPadicWeightFiltrationOfLe_M09481

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section lift
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}

theorem exists_weighted_witt_lift (hW : weighted_homogeneous_witt_coeff_bound) {A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)} {t : ℝ}
    (hA : A ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (eval_bivariate_int_polynomial_witt p n F) t) :
    ∃ E₀ ∈ weighted_polynomial_submodule_1 p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extend_triple (real_pair_to_triple 0 1) 1) t,
        ternary_atlas_map p n F E₀ = binary_to_ternary_substitution p n A := by
  have exi_115 : (ternary_atlas_map p n F).comp (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) fun _ => optional_atlas_condition p n) =
      (binary_to_ternary_substitution p n).comp
          (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) fun _ => eval_bivariate_int_polynomial_witt p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact (ternary_atlas_map_coeff p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ : ∀ u : RelationTerm fun _ : Unit => n, (optional_atlas_condition p n).coeff u.1.2 ∈
      weighted_polynomial_subspace p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extend_triple (real_pair_to_triple 0 1) 1)
              ((1 : Unit → ℝ) u.1.1 * exists_monic_division_degree_bound p u) := by
    intro u
    have h := witt_coeff_mem_weighted_subspace (p := p) (n := n) hW 1 (w := extend_triple (real_pair_to_triple 0 1) 1)
        (by simp [extend_triple, real_pair_to_triple])
      (by simp [extend_triple]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ weighted_polynomial_subspace _ _ _ _ (1 * ((p : ℝ) ^ (u.1.2 + 1) / (p : ℝ) ^ n))
    rw [one_mul]
    exact h
  have hA' : A ∈ Submodule.span (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))
      ((weighted_polynomial_submodule_1 p (fun _ : Unit => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 t).map
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) fun _ => eval_bivariate_int_polynomial_witt p n F).toLinearMap : Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => optional_atlas_condition p n) q,
      aeval_mem_weighted_submodule_1 (fun u => (optional_atlas_condition p n).coeff u.1.2) 1 hφ hq, AlgHom.congr_fun exi_115 q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀ : optional_coordinate_polynomial_1 p n a ∈ weighted_polynomial_submodule_1 p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extend_triple
        (real_pair_to_triple 0 1) 1) 0 :=
      mem_filtration_iff_support.2 fun b _ => degree_nonneg_of_effective (extend_triple_nonneg (real_pair_to_triple_nonneg le_rfl zero_le_one)
          zero_le_one) b
    have h₂ := mul_mem_weighted_submodule h₀ h₁
    rw [zero_add] at h₂
    exact ⟨optional_coordinate_polynomial_1 p n a * E₁, h₂, by rw [map_mul, e₁, ternary_atlas_map_binary_lift,
        smul_eq_mul, map_mul]⟩

theorem mem_witt_coordinate_ideal (hW : weighted_homogeneous_witt_coeff_bound) {d : ℕ} (hF : F.IsHomogeneous d)
    {A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)} {E t : ℝ} (h_loc_3018 : A ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E)
    (hA : A ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (eval_bivariate_int_polynomial_witt p n F) t) :
    ∃ E₁, E₁ ∈ weighted_polynomial_subspace p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extend_triple (real_pair_to_triple 1 d) d) E ∧
      E₁ ∈ weighted_polynomial_submodule_1 p (optional_coordinate_exponent n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extend_triple (real_pair_to_triple 0 1) 1) t ∧
          ternary_atlas_map p n F E₁ = binary_to_ternary_substitution p n A := by
  classical
  obtain ⟨E₀, h_loc_16118, hψ⟩ := exists_weighted_witt_lift hW hA
  have h_loc_8305 : ∀ v, padic_polynomial_atlas_2 p n F v ∈ weighted_polynomial_subspace p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (real_pair_to_triple
      1 d)
      (extend_triple (real_pair_to_triple 1 d) d v.1.1 * exists_monic_division_degree_bound p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [lift_coordinate_eq_witt_coeff]
      have h := padic_weighted_degree_bound (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [optional_coordinate_some]
      have h := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := real_pair_to_triple 1 d)
        (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have h_loc_5629 : ∀ (a : Mat_100 (optional_coordinate_exponent n)) (x : PrimeLocalAnalysis.padic_matrix_set_transform p), ternary_atlas_map p n F (monomial a x) ∈
      weighted_polynomial_subspace p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (real_pair_to_triple 1 d)
              (finrank_adjoin_le_card_of_galois_labels p (extend_triple (real_pair_to_triple 1 d) d) a) :=
    fun a x => relation_mem_weighted_subspace _ _ h_loc_8305 a x
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => finrank_adjoin_le_card_of_galois_labels p (extend_triple (real_pair_to_triple 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ finrank_adjoin_le_card_of_galois_labels p (extend_triple (real_pair_to_triple 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum : ternary_atlas_map p n F S₁ + ternary_atlas_map p n F S₂ = binary_to_ternary_substitution p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1 : ternary_atlas_map p n F S₁ ∈ weighted_polynomial_subspace p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (real_pair_to_triple 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : finrank_adjoin_le_card_of_galois_labels p (extend_triple (real_pair_to_triple 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact h_loc_5629 a _
  have h2 : ∀ b ∈ (ternary_atlas_map p n F S₂).support, finrank_adjoin_le_card_of_galois_labels p (real_pair_to_triple 1 d) b ≠ E := by
    have hmem : ternary_atlas_map p n F S₂ ∈ restrictSupport
        (PrimeLocalAnalysis.padic_matrix_set_transform p) {b | finrank_adjoin_le_card_of_galois_labels p (real_pair_to_triple 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd : ¬ finrank_adjoin_le_card_of_galois_labels p (extend_triple (real_pair_to_triple 1 d) d) a = E := (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show finrank_adjoin_le_card_of_galois_labels p (real_pair_to_triple 1 d) b ≠ E
      rw [mem_weighted_polynomial_subspace_iff.1 (h_loc_5629 a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have h_loc_6245 : binary_to_ternary_substitution p n A ∈ weighted_polynomial_subspace p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (real_pair_to_triple 1 d) E :=
    rename_mem_weighted_subspace (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Fin 3 => n) (h_arg_4499 := constant_pair n)
      (φ := Fin.castSucc) (ω := real_pair_to_triple 1 d) (c := 1) (fun _ => rfl)
      (fun k => by fin_cases k <;> simp [real_pair_to_triple, Fin.ext_iff]) h_loc_3018
  have h3 : ternary_atlas_map p n F S₂ = binary_to_ternary_substitution p n A - ternary_atlas_map p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4 : ternary_atlas_map p n F S₂ = 0 :=
    weighted_polynomial_eq_zero_of_support (h3 ▸ Submodule.sub_mem _ h_loc_6245 h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : finrank_adjoin_le_card_of_galois_labels p (extend_triple (real_pair_to_triple 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact monomial_mem_weighted_subspace_1 _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      mem_weighted_of_le (monomial_mem_weighted_subspace_1 _ a _) (mem_filtration_iff_support.1 h_loc_16118 a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]

theorem ternary_monomial_mem_associated_submodule {k : ℕ} {E : ℝ} (a : Mat_100 (optional_coordinate_exponent n)) (x : PrimeLocalAnalysis.padic_matrix_set_transform p)
    (h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p (extend_triple 0 1) a) (hk : finrank_adjoin_le_card_of_galois_labels p (extend_triple 0 1) a ≤ k) (hE : finrank_adjoin_le_card_of_galois_labels p
        (extend_triple 1 0) a ≤ E) :
    ternary_atlas_map p n F (monomial a x) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) * weight_filtration_1 p (fun _ : Fin 3 => n)
          (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E := by
  have hrel : padic_polynomial_atlas_2 p n F =
      fun v => ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (witt_lift_of_bivariate_polynomial p n F) (relation_term_polynomial p n v)
          * reindex_relation_term p n v := rfl
  rw [ternary_atlas_map, hrel, aeval_mul_monomial]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg : aeval
      (fun v => ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (witt_lift_of_bivariate_polynomial p n F) (relation_term_polynomial p n v))
        (monomial a (1 : PrimeLocalAnalysis.padic_matrix_set_transform p)) =
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (witt_lift_of_bivariate_polynomial p n F)
              (aeval (relation_term_polynomial p n) (monomial a (1 : PrimeLocalAnalysis.padic_matrix_set_transform p))) :=
      by simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ : ∀ v, relation_term_polynomial p n v ∈ weighted_polynomial_subspace p (fun _ : Unit => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        (extend_triple 0 1 v.1.1 * exists_monic_division_degree_bound p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Unit => n)
          (ω := (1 : Unit → ℝ))
          ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1 : Pol_101 _ _) ∈ weighted_polynomial_subspace _ _ _ _ (0 * exists_monic_division_degree_bound p _)
        rw [zero_mul, ← C_1]
        exact const_mem_weight_zero _ 1
    have hq := relation_mem_weighted_subspace (relation_term_polynomial p n) (extend_triple 0 1) hφ a (1 : PrimeLocalAnalysis.padic_matrix_set_transform p)
    have hmem : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (witt_lift_of_bivariate_polynomial p n F)
        (aeval (relation_term_polynomial p n) (monomial a (1 : PrimeLocalAnalysis.padic_matrix_set_transform p))) ∈
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) :=
      Submodule.mem_map_of_mem
          (f := (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (witt_lift_of_bivariate_polynomial p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨mem_weighted_of_le hq h1, mem_weight_filtration_of_le_3 hq hk⟩)
    convert hmem using 1
  · have hx : ∀ v, reindex_relation_term p n v ∈ weighted_polynomial_subspace p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
      (extend_triple 1 0 v.1.1 * exists_monic_division_degree_bound p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1 : Pol_101 _ _) ∈ weighted_polynomial_subspace _ _ _ _ (0 * exists_monic_division_degree_bound p _)
        rw [zero_mul, ← C_1]
        exact const_mem_weight_zero _ 1
      · have h := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Fin 3 => n)
          (ω := (1 : Fin 3 → ℝ))
          ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact mem_weight_filtration_of_le_3 (relation_mem_weighted_subspace _ _ hx a x) hE

end lift

theorem witt_substitution_of_weight_condition (hW : weighted_homogeneous_witt_coeff_bound) : homogeneous_witt_approximation_condition := by
  intro p _ n d k t F A E κ lam s τ hn hF hA h_loc_8860 h_loc_14065 hκ homogeneous_pred hs h0 h_loc_23187 h1 h_loc_21736 h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h_le_598 : κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ homogeneous_pred]
    refine ⟨binary_to_ternary_substitution p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    · exact mem_weight_filtration_of_le_3
        (rename_mem_weighted_subspace (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Fin 3 => n)
        (h_arg_4499 := constant_pair n) (φ := Fin.castSucc) (ω := 1) (c := 1) (fun _ => rfl) (fun _ => rfl) hA) h_loc_8860
    · have h_loc_16258 : ∀ l : Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1 : Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using h_loc_23187
        · simpa using h_loc_21736
      have hτ : A ∈ weight_filtration_1 p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => τ (Fin.castSucc l))
          ((1 + s) * lam * E) :=
        mem_iff_support_weight_le.2 fun b hb => (adjoint_bound_mono h_loc_16258 b).trans_eq
            (by rw [monomial_weight_smul, mem_weighted_polynomial_subspace_iff.1 hA b hb])
      have hr := MultivariatePolynomials_1.rename_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Fin 3 => n)
        (h_loc_2562 := constant_pair n) (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine mem_binary_padic_weight_filtration_of_le hr (le_of_eq ?_)
      have e : lam * ((1 + s) * E - κ * ((t : ℝ) - 1)) = (1 + s) * lam * E - κ * lam *
          ((t : ℝ) - 1) := by ring
      rw [e, h_le_598]
      ring
  · have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h_le_598 : 0 ≤ κ * lam := mul_nonneg hκ homogeneous_pred
    obtain ⟨E₁, h_loc_9427, h_arg_5461, hψ⟩ := mem_witt_coordinate_ideal hW hF hA h_loc_14065
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => finrank_adjoin_le_card_of_galois_labels p (extend_triple 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ finrank_adjoin_le_card_of_galois_labels p (extend_triple 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit : E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT : ∀ a ∈ E₁.support, adjoint_component_weight p n a (some 0) + adjoint_component_weight p n a (some
        1) + d * adjoint_component_weight p n a (some 2) +
        d * adjoint_component_weight p n a none = E ∧ (t : ℝ) ≤ adjoint_component_weight p n a (some 2) + adjoint_component_weight p n a none := by
      intro a ha
      have e1 := adjoint_weight_expansion (p := p) (n := n) (real_pair_to_triple 1 d) d a
      have e2 := adjoint_weight_expansion (p := p) (n := n) (real_pair_to_triple 0 1) 1 a
      rw [real_pair_to_triple_zero, real_pair_to_triple_one, real_pair_to_triple_last, mem_weighted_polynomial_subspace_iff.1 h_loc_9427 a ha] at e1
      rw [real_pair_to_triple_zero, real_pair_to_triple_one, real_pair_to_triple_last] at e2
      have ht := mem_filtration_iff_support.1 h_arg_5461 a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg : ∀ a, finrank_adjoin_le_card_of_galois_labels p (extend_triple 0
        1) a = adjoint_component_weight p n a none := fun a => by rw [adjoint_weight_expansion]; simp
    have hxyz : ∀ a, finrank_adjoin_le_card_of_galois_labels p (extend_triple 1 0) a = adjoint_component_weight p n a (some 0) + adjoint_component_weight p n a (some
        1) + adjoint_component_weight p n a
        (some 2) :=
      fun a => by rw [adjoint_weight_expansion]; simp
    have bounded_field_representation_one : ∀ a, finrank_adjoin_le_card_of_galois_labels p (extend_triple 1 d) a =
        adjoint_component_weight p n a (some 0) + adjoint_component_weight p n a (some 1) + adjoint_component_weight p n a (some
            2) + d * adjoint_component_weight p n a none :=
      fun a => by rw [adjoint_weight_expansion]; simp
    have h_le_6466 : ∀ v, padic_polynomial_atlas_2 p n F v ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        (extend_triple 1 d v.1.1 * exists_monic_division_degree_bound p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [lift_coordinate_eq_witt_coeff]
        have h := padic_weighted_degree_bound (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine weight_filtration_antitone (fun l => ?_) (mem_weight_filtration_of_le_3 h le_rfl)
        unfold real_pair_to_triple
        split_ifs
        · simpa using exists_normalized_moment_derivative
        · simp
      · rw [optional_coordinate_some]
        have h := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := (1 : Fin 3 → ℝ))
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact mem_weight_filtration_of_le_3 h le_rfl
    have h_mem_575 : ∀ v, padic_polynomial_atlas_2 p n F v ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ
        (extend_triple τ (d * (1 + s) * lam) v.1.1 * exists_monic_division_degree_bound p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [lift_coordinate_eq_witt_coeff]
        have h := padic_weighted_degree_bound (p := p) hW hF hj
        have hs' : (witt_lift_of_bivariate_polynomial p n F ()).coeff j ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (fun l => (1 + s) * lam * real_pair_to_triple 1 d l)
                ((1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
          mem_iff_support_weight_le.2 fun b hb => by rw [monomial_weight_smul, mem_weighted_polynomial_subspace_iff.1 h b hb]
        have h_loc_8940 : ∀ l, τ l ≤ (1 + s) * lam * real_pair_to_triple 1 d l := by
          intro l
          unfold real_pair_to_triple
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using h_loc_23187
            · simpa using h_loc_21736
            · exact absurd rfl hl
        refine mem_binary_padic_weight_filtration_of_le (weight_filtration_antitone h_loc_8940 hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        ring
      · rw [optional_coordinate_some]
        have h := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := τ)
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact mem_weight_filtration_of_le_3 h le_rfl
    refine ⟨ternary_atlas_map p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hle_121 := (hT a (Finset.mem_filter.1 ha).1).1
      refine mem_binary_padic_weight_filtration_of_le (aeval_monomial_mem_weight_filtration _ _ h_le_6466 a _) ?_
      rw [bounded_field_representation_one]
      nlinarith [adjoint_component_weight_nonneg p n a (some 0), adjoint_component_weight_nonneg p n a (some 1), adjoint_component_weight_nonneg p
          n a (some 2),
        adjoint_component_weight_nonneg p n a none, mul_nonneg (sub_nonneg.2 exists_normalized_moment_derivative) (adjoint_component_weight_nonneg p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := Finset.mem_filter.1 ha
      obtain ⟨hle_121, ht'⟩ := hT a harnack_imaginary_part
      have combined_bound_eq : adjoint_component_weight p n a none < 1 := by rw [← hg]; exact polynomial_differentiation
      have adj_101 := adjoint_component_weight_nonneg p n a (some 0)
      have pol_110 := adjoint_component_weight_nonneg p n a (some 1)
      have polynomial_relation_iff := adjoint_component_weight_nonneg p n a (some 2)
      have h_loc_15197 := adjoint_component_weight_nonneg p n a none
      refine mem_binary_padic_weight_filtration_of_le (aeval_monomial_mem_weight_filtration _ _ h_mem_575 a _) ?_
      rw [adjoint_weight_expansion, ← hle_121]
      nlinarith [mul_le_mul_of_nonneg_right h_loc_23187 adj_101, mul_le_mul_of_nonneg_right h_loc_21736 pol_110,
        mul_le_mul_of_nonneg_right h2' polynomial_relation_iff,
        mul_le_mul_of_nonneg_left (show (t : ℝ) - 1 ≤ adjoint_component_weight p n a (some 2) by linarith) h_le_598]
    · have e : binary_to_ternary_substitution p n A - ternary_atlas_map p n F L = ternary_atlas_map p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := Finset.mem_filter.1 ha
      obtain ⟨hle_121, _⟩ := hT a harnack_imaginary_part
      have combined_bound_eq : 1 ≤ adjoint_component_weight p n a none := by rw [← hg]; exact not_lt.1 polynomial_differentiation
      have adj_101 := adjoint_component_weight_nonneg p n a (some 0)
      have pol_110 := adjoint_component_weight_nonneg p n a (some 1)
      have polynomial_relation_iff := adjoint_component_weight_nonneg p n a (some 2)
      have h_le_7781 : 0 ≤ (d : ℝ) * adjoint_component_weight p n a (some 2) := mul_nonneg (by positivity) polynomial_relation_iff
      have h_le_1669 : adjoint_component_weight p n a none ≤ d * adjoint_component_weight p n a none := le_mul_of_one_le_left (by
          linarith) exists_normalized_moment_derivative
      have h_le_202 : adjoint_component_weight p n a (some 2) ≤ d * adjoint_component_weight p n a (some
          2) := le_mul_of_one_le_left polynomial_relation_iff exists_normalized_moment_derivative
      exact ternary_monomial_mem_associated_submodule a _ (by rw [hg]; exact combined_bound_eq) (by rw [hg]; linarith)
        (by rw [hxyz]; linarith)


end ExplicitBounds_1.PolynomialGrowthBounds
