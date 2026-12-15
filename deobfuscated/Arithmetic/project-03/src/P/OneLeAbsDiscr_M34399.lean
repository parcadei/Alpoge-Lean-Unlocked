module
public import P.ExistsSeparatingVectorOverBase_M79348
public import P.Kappa32_M78252

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Matrix integral_local_model_condition

namespace integral_local_model_condition

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem weighted_coordinate_le_theta_height (A : DerivationEmbeddingInvariance K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ weighted_theta_height A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) (Finite.bddAbove_range _) i)

theorem weighted_theta_height_nonneg (A : DerivationEmbeddingInvariance K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ weighted_theta_height A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)

theorem adelic_minima_mono {A : DerivationEmbeddingInvariance K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : adelic_basis_condition A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ exists_unimodular_of_eval_independent x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl

theorem adelic_basis_permutation_bound (A : DerivationEmbeddingInvariance K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hx : adelic_basis_condition A a b x lam) (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, permuted_matrix_condition (infinite_place_theta_matrix A b w) (fun l => infinite_place_vector_1 w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K, ∀ l, g l ∈ exists_kernel_vector_or_bounded_multiplier A a ∧ g l - x l ∈ matrix_vector_set x l.val ∧
      ∀ w i, ‖(infinite_place_theta_matrix A b w *ᵥ infinite_place_vector_1 w (g l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have h_le_6593 : ∀ l, 0 ≤ lam l := fun l => by rw [(hx.2 l).2.1]; exact weighted_theta_height_nonneg A b _
  have height_bihomogeneous_le : ∀ w r l, ‖(infinite_place_theta_matrix A b w *ᵥ infinite_place_vector_1 w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [norm_scaled_theta_mul_vec, (hx.2 l).2.1]; exact weighted_coordinate_le_theta_height A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ exists_kernel_vector_or_bounded_multiplier A a ∧ G l - x l ∈ matrix_vector_set x l.val ∧
      ∀ w i, ‖(infinite_place_theta_matrix A b w *ᵥ infinite_place_vector_1 w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have hme_100 : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (infinite_place_theta_matrix A b w *ᵥ
            (infinite_place_vector_1 w (x J) + ∑ l, τ l • infinite_place_vector_1 w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(infinite_place_theta_matrix A b w *ᵥ (infinite_place_vector_1 w (x J) + ∑ l, τ l • infinite_place_vector_1 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, hei_109, noe_100⟩ := exists_separating_vector_over_base (infinite_theta_matrix_is_unit A b w (hA w))
          (linear_independent_infinite_vectors hx.1 w) (hπ w) J (h_le_6593 J) (fun r => height_bihomogeneous_le w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then infinite_place_vector_1 w (G l) else infinite_place_vector_1 w (x l) := ⟨_, fun _ => rfl⟩
        have h_loc_16003 : ∀ l : Fin n,
            Y l - infinite_place_vector_1 w (x l) ∈ matrix_column_subspace (fun l => infinite_place_vector_1 w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l, if_pos hl]
            obtain ⟨t, -, exc_101, ht⟩ := (hG l hl).2.1
            rw [← infinite_vector_sub, ht, infinite_place_vector_sum_smul]
            exact sum_smul_mem_column_subspace _ _ fun i hi => by rw [exc_101 i hi, map_zero]
          · rw [hY l, if_neg hl, sub_self]; exact Submodule.zero_mem _
        obtain ⟨τ, h_le_4907, hτ⟩ :=
          exists_column_expansion (column_subspace_le_of_triangular _ Y h_loc_16003 j hu)
        have h_le_990 : ∑ l, τ l • Y l = ∑ l, τ l • infinite_place_vector_1 w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l, if_pos hl]
            · rw [h_le_4907 l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, h_le_4907, ?_, ?_⟩
        · rw [← h_le_990, ← hτ]; exact hei_109
        · rw [← h_le_990, ← hτ]; exact noe_100
      choose τ h_le_4907 h_arg_13556 h_arg_5903 using hme_100
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have h_loc_990 : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ, if_pos hw, Complex.ofReal_im]
      choose s hsint h_arg_10187 using fun l => hcov (ξ l) (h_loc_990 l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have h_loc_17599 : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have h_ne_zero_1008 : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l, if_neg (not_lt.mpr hl)]
      have h_loc_8553 : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l, if_pos hl, norm_sub_rev]; exact h_arg_10187 l w
        · have h_ne_zero_246 : ξ l w = 0 := by
            rw [hξ, h_le_4907 w l (not_lt.mp hl)]; simp
          rw [h_ne_zero_1008 l (not_lt.mp hl), h_ne_zero_246, map_zero, sub_zero, norm_zero]; exact hE
      have h_le_4151 : ∀ l : Fin n, l.val < j → G l ∈ matrix_vector_set x j := fun l hl => by
        have h1 := matrix_vector_set_mono (show l.val + 1 ≤ j by omega) (vector_mem_successor_span x l)
        have h2 := matrix_vector_set_mono (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using add_mem_matrix_vector_set h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have h_mem_1876 : g ∈ exists_kernel_vector_or_bounded_multiplier A a := by
        refine add_mem_adelic_lattice (hx.2 J).1 (sum_mem_adelic_lattice _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact independent_image_criterion (h_loc_17599 l) (hG l hl).1
        · rw [h_ne_zero_1008 l (not_lt.mp hl), zero_smul]; exact zero_mem_adelic_lattice A a
      have h_mem_2006 : g - x J ∈ matrix_vector_set x j := by
        rw [hg, add_sub_cancel_left]
        refine sum_mem_matrix_vector_set _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact integral_smul_mem_matrix_vector_set (h_loc_17599 l) (h_le_4151 l hl)
        · rw [h_ne_zero_1008 l (not_lt.mp hl), zero_smul]; exact zero_mem_matrix_vector_set x j
      have h_le_8060 : ∀ w i, ‖(infinite_place_theta_matrix A b w *ᵥ infinite_place_vector_1 w g) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := infinite_place_theta_matrix A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (h_le_6593 i) (h_le_6593 J)
        obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [h_arg_4920]; positivity
        have hy : ‖(M *ᵥ (infinite_place_vector_1 w (x J) + ∑ l, ξ l w • infinite_place_vector_1 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle : ‖(M *ᵥ (infinite_place_vector_1 w (x J) + ∑ l, ξ l w • infinite_place_vector_1 w (G l))) (π w i)‖ ≤
              ‖(M *ᵥ (infinite_place_vector_1 w (x J) + ∑ l, τ w l • infinite_place_vector_1 w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, if_pos hw]
              have twisted_real_part_cosine_bound := real_part_matrix_combination (M := M) (Y := infinite_place_vector_1 w (x J))
                (V := fun l => infinite_place_vector_1 w (G l)) (τ w) (theta_entry_im_eq_zero A b hw)
                (fun k => embedding_im_eq_zero_of_real_1 hw _) (fun l k => embedding_im_eq_zero_of_real_1 hw _) (π w i)
              beta_reduce at twisted_real_part_cosine_bound
              rw [twisted_real_part_cosine_bound, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, if_neg hw, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [h_arg_13556 w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              adelic_minima_mono hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact h_arg_5903 w i
        have hsplit : infinite_place_vector_1 w g = (infinite_place_vector_1 w (x J) + ∑ l, ξ l w • infinite_place_vector_1 w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • infinite_place_vector_1 w (G l) := by
          rw [hg, infinite_vector_add, infinite_place_vector_sum_smul]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have hlo_101 : ∀ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ infinite_place_vector_1 w (G l)) (π w i)‖ ≤
            E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (h_loc_8553 l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← h_arg_4920]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (adelic_minima_mono hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [h_ne_zero_1008 l (not_lt.mp hl), map_zero, zero_sub, hξ, h_le_4907 w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (infinite_place_vector_1 w (x J) + ∑ l, ξ l w • infinite_place_vector_1 w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ infinite_place_vector_1 w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            add_le_add hy (Finset.sum_le_sum fun l _ => hlo_101 l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [h_arg_4920]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ tangent_size_one_of_height_axioms)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [h_arg_4920, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases h_le_2706 : l = J
      · subst h_le_2706
        rw [Function.update_self]
        exact ⟨h_mem_1876, h_mem_2006, h_le_8060⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => h_le_2706 (Fin.ext h)
          omega
        rw [Function.update_of_ne h_le_2706]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (h_le_6593 i) (h_le_6593 l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ tangent_size_one_of_height_axioms (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩

end integral_local_model_condition

namespace integral_local_model_condition

theorem one_le_abs_discr_1 (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

theorem discriminant_power_le_exp (C : ℕ → ℕ) (n R d : ℕ) (K : Type) [Field K] [NumberField K]
    (h₁ : ℝ) (hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (kappa33_1 C n R d * number_field_height_bound_2 K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (one_le_abs_discr_1 K)
  have hs1 : 1 ≤ number_field_height_bound_2 K h₁ := by unfold number_field_height_bound_2; linarith
  have det_eq_weight_two_minor : 1 + Real.log |(discr K : ℝ)| ≤ number_field_height_bound_2 K h₁ := by unfold number_field_height_bound_2; linarith
  obtain ⟨D, h_arg_1973⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← h_arg_1973] at hD det_eq_weight_two_minor ⊢
  obtain ⟨E, h_loc_18443⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← h_loc_18443]
  have number_field_polynomial_4 : 1 ≤ E := by rw [h_loc_18443]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← h_loc_18443]
    have hn : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
    calc (n * E + 1 : ℝ) ≤ (n + 1) * E := by nlinarith
      _ ≤ Real.exp n * E := mul_le_mul_of_nonneg_right hn (by linarith)
  have h3 : (n * E + 1 : ℝ) ^ n ≤ Real.exp (n * (n + C d * (1 + D))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 n
  calc _ ≤ Real.exp (2 ^ n * n) * Real.exp (n * (n + C d * (1 + D))) :=
        mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 ^ n * n + n * (n + C d * (1 + D))) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [kappa33_1]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * number_field_height_bound_2 K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * number_field_height_bound_2 K h₁ :=
        mul_le_mul_of_nonneg_left det_eq_weight_two_minor (by positivity)
      nlinarith [a1, a2]

end integral_local_model_condition

theorem lattice_bound_of_integral_estimate {C : ℕ → ℕ} (hP : number_field_absolute_value_criterion_5) (hC : uniform_degree_bound_9 C) :
    ternary_uniform_bound_condition (kappa33_1 C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T h_loc_6440 arithmetic_parameter_bound_3 hF a b x lam hx
  have hA : ∀ w, IsUnit ((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (infinite_place_theta_matrix (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) b w) (fun l => infinite_place_vector_1 w (x l))
  obtain ⟨g, hg⟩ := adelic_basis_permutation_bound (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam hx π hπ hA _
    (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, exc_101, h_loc_3433⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => exc_101 i (Fin.le_def.mp hi), by rw [← h_loc_3433]; abel⟩
  · rw [← norm_scaled_theta_mul_vec]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact discriminant_power_le_exp C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact weighted_theta_height_nonneg _ _ _
    · rw [(hx.2 j).2.1]; exact weighted_theta_height_nonneg _ _ _

end w_arith.Roth_1.Subspace_1
