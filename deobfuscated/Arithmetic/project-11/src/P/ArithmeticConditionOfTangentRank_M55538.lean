import P.ResidueCongrMul_M06377
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V MvPolynomial NumberField _root_.AbcStatement_1 w_arith.V.EffectiveForm_1
  NumberFieldPolynomials_7.DifferentialMatrixModel NumberFieldPolynomials_7.DifferentialMatrixModel.ArithmeticPolynomials_7
open Fintype (card)

theorem arithmetic_condition_of_tangent_rank (tangent_finrank_eq_trdeg_of_adjoin_eq_top : DifferentialMatrixModel.exists_algebraically_independent_lift) (relation : DifferentialMatrixModel.arithmetic_polynomial_family_condition_1)
    (model : DifferentialMatrixModel.growth_of_integral_polynomial_bound) :
    arithmetic_polynomial_of_siegel_step := by
  intro hlift hme_109 hcover a G G' exists_square_parameter_configuration hquot h_loc_11860 hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι h_arg_10512 hρ
    het hx0 hnd
  obtain ⟨h_le_3110, h_loc_102⟩ := exists_square_parameter_configuration
  obtain ⟨K, _, _, x', z, hloc, hF, hx, h_loc_21322, hind⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top hlift F γ ι s c e ρ x het
  have h_loc_18839 := DifferentialMatrixModel.ArithmeticPolynomials_7.coordinate_condition_subst_1 _ c ρ x' h_loc_21322
  obtain ⟨γ', _, c', j, θ, W, B, A, h_loc_1323, hθ, hW, hB, hA, h_monic_17, h_mem_588⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ h_loc_18839 hind
  dsimp only at h_mem_588
  obtain ⟨h_ne_zero_73, stable_subspace_of_commuting_span, h_arg_3744, hBA⟩ := h_mem_588
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h_loc_22699 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, eval_sum_vars (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (eval_sum_vars (algebraMap F K ∘ c) x' P) = eval_sum_vars c x P := by
    intro P
    have h := DifferentialMatrixModel.ArithmeticPolynomials_7.eval_nested_map_specialize z hF c x' hxA P
    rwa [hvx] at h
  have h_loc_25116 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      eval_sum_vars (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          eval_sum_vars (algebraMap F K ∘ c) x' P := by
    intro P
    rw [DifferentialMatrixModel.ArithmeticPolynomials_7.eval_nested_rename_left, Function.comp_assoc, h_loc_1323.1]
  have eva_108 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, eval_sum_vars c x P ≠ 0 →
      eval_sum_vars (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h_loc_25116] at h0
    apply hP
    rw [← (hspec P).2, h0, DifferentialMatrixModel.ArithmeticPolynomials_7.place_val_zero]
  have h_le_2045 : ∀ l, x' l ≠ 0 :=
      fun l h0 => hx0 l (by rw [← (hx l).2, h0, DifferentialMatrixModel.ArithmeticPolynomials_7.place_val_zero])
  set g₁ := G g + a + g with hg₁
  have h_le_422 := DifferentialMatrixModel.ArithmeticPolynomials_7.lem_100 h_le_3110 g
  have h_le_5052 : g₁ ≤ G^[2] g := by
    have h := DifferentialMatrixModel.ArithmeticPolynomials_7.cube_le_majorant h_le_3110 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := h_loc_1323.2.1
    omega
  obtain ⟨Φ, _, 𝓜, eq_of_power_products_eq, co, sym, h_arg_12357, -, exists_ad_nilpotent_eigenvector_of_row_pairings, h_arg_7323, huniv⟩ :=
      model hme_109 hcover a G h_le_3110 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
        (by omega) hθ) (DifferentialMatrixModel.ArithmeticPolynomials_7.height_polynomial_bound_mono (by omega) hW)
            (DifferentialMatrixModel.ArithmeticPolynomials_7.height_polynomial_bound_mono (by omega) hB)
    (fun l => DifferentialMatrixModel.ArithmeticPolynomials_7.height_polynomial_bound_mono (by omega) (hA l)) h_monic_17 hind h_le_2045
    (fun f => ⟨MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le (hnd f).1 _),
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
          (by omega) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le (hnd f).2.1 _),
              eva_108 _ (hnd f).2.2.1,
          eva_108 _ (hnd f).2.2.2⟩)
    h_ne_zero_73 stable_subspace_of_commuting_span h_arg_3744 hBA
  set N := G^[4] g₁ with hN
  have h_le_5182 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact DifferentialMatrixModel.ArithmeticPolynomials_7.maj_100 h_le_3110 le_rfl h_le_5052
  have exists_strip_exp_power : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (DifferentialMatrixModel.ArithmeticPolynomials_7.maj_100 h_le_3110 hi le_rfl).trans (h_loc_102 g)
  have h_le_4422 : G g ≤ N := by
    have h := DifferentialMatrixModel.ArithmeticPolynomials_7.maj_100 h_le_3110 (i := 1) (j := 4)
        (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have polynomial_matrix_identity_2 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact exists_strip_exp_power 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg
      fun k _ => DifferentialMatrixModel.ArithmeticPolynomials_7.ht_nonneg_5 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => h_loc_1323.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_1323.2.1) (by positivity)
  by_cases h_loc_19869 : eval_sum_vars c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : MultivariateArithmetic.exponential_integrability_inequality.subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply exists_ad_nilpotent_eigenvector_of_row_pairings.1.ne_zero
      rw [← DifferentialMatrixModel.ArithmeticPolynomials_7.aeval_substitution, h0, map_zero]
    have h_mem_816 : aeval (x ∘ e) (MultivariateArithmetic.exponential_integrability_inequality.subst c' 𝓜.dl) = 0 := by
      rw [DifferentialMatrixModel.ArithmeticPolynomials_7.eval_subst_eq_eval_sum_vars]
      exact h_loc_19869
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) h_arg_12357.2.2.2.1 hsub h_mem_816
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (DifferentialMatrixModel.ArithmeticPolynomials_7.quadratic_product_le_majorant h_le_3110 (by omega) (h_le_4422.trans h_le_5182)).trans polynomial_matrix_identity_2
    refine DifferentialMatrixModel.ArithmeticPolynomials_7.arithmetic_tuple_bound_mono hrel (h_le_5182.trans (exists_strip_exp_power 6 (by omega))) ?_
    have := DifferentialMatrixModel.ArithmeticPolynomials_7.mul_add_bound_of_quadratic (Y := 0) hS le_rfl hC hM
    simpa using this
  have h_le_1518 : G g ≤ G' g := by
    have h := exists_strip_exp_power 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h_arg_1714 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 g h ∧ eval_sum_vars c x h = 0 ∧
      eval_sum_vars (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, log_height_linear_family, hh'⟩ := h_arg_1714
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, h_loc_15554⟩ := h_loc_11860 g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh h_loc_18839
    rw [DifferentialMatrixModel.ArithmeticPolynomials_7.aeval_substitution c x' h] at h_loc_15554
    have hrel := DifferentialMatrixModel.ArithmeticPolynomials_7.bounded_field_coordinates_of_specialization relation z hF e c P hP hP0 x' x hx
        (hspec h).1 hh'
      (by rw [(hspec h).2, log_height_linear_family]) h_loc_15554
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := DifferentialMatrixModel.ArithmeticPolynomials_7.lem_100 h_le_3110 (G g); omega)
      (exists_strip_exp_power 2 (by omega))
    refine DifferentialMatrixModel.ArithmeticPolynomials_7.arithmetic_tuple_bound_mono hrel h_le_1518 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at h_arg_1714
    obtain ⟨h_mem_2477, h_loc_18413⟩ := DifferentialMatrixModel.ArithmeticPolynomials_7.eval_nested_map_specialize z hF c' (x' ∘ e)
        (fun i => hxA _) 𝓜.dl
    rw [h_loc_22699] at h_loc_18413
    obtain ⟨h_loc_6425, h_arg_2762⟩ := DifferentialMatrixModel.ArithmeticPolynomials_7.eval_nested_map_specialize z hF c' x' hxA θ
    rw [hvx] at h_arg_2762
    have h_loc_4404 : ∀ f, eq_of_power_products_eq f ∈ z.A ∧
        eval_sum_vars c' (x ∘ e) 𝓜.dl * z.val (eq_of_power_products_eq f) = eval_parameter_polynomial c' (x ∘ e)
            (eval_sum_vars c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h_mem_1426, h_loc_15349⟩ := DifferentialMatrixModel.ArithmeticPolynomials_7.nested_eval_mem_and_residue z hF c' (x' ∘ e)
          (fun i => hxA _) h_loc_6425 (𝓜.el f)
      rw [h_loc_22699, h_arg_2762] at h_loc_15349
      have hinv : (eval_sum_vars (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ h_mem_2477 (by rw [h_loc_18413]; exact h_loc_19869)
      have hmem : eq_of_power_products_eq f ∈ z.A := by
        have h := exists_ad_nilpotent_eigenvector_of_row_pairings.2.2 f
        have hq : eq_of_power_products_eq f = (eval_sum_vars (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            eval_parameter_polynomial (algebraMap F K ∘ c') (x' ∘ e) (eval_sum_vars (algebraMap F K ∘ c')
                x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ exists_ad_nilpotent_eigenvector_of_row_pairings.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h_mem_1426
      refine ⟨hmem, ?_⟩
      rw [← h_loc_18413, ← DifferentialMatrixModel.ArithmeticPolynomials_7.residue_congr_mul z h_mem_2477 hmem, exists_ad_nilpotent_eigenvector_of_row_pairings.2.2 f, h_loc_15349]
    have hWx : eval_parameter_polynomial c' (x ∘ e) (eval_sum_vars c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h_loc_13454⟩ := DifferentialMatrixModel.ArithmeticPolynomials_7.nested_eval_mem_and_residue z hF c' (x' ∘ e)
          (fun i => hxA _) h_loc_6425 𝓜.W
      rw [h_loc_22699, h_arg_2762, exists_ad_nilpotent_eigenvector_of_row_pairings.2.1, DifferentialMatrixModel.ArithmeticPolynomials_7.place_val_zero] at h_loc_13454
      exact h_loc_13454.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, eval_sum_vars c' x θ,
        fun f => z.val (eq_of_power_products_eq f),
      co, sym, ⟨h_loc_1323.1, h_loc_1323.2.1.trans h_le_1518, fun k => (h_loc_1323.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_1518) (by positivity))⟩,
      DifferentialMatrixModel.ArithmeticPolynomials_7.normalized_gap_basis_mono (h_le_5182.trans (exists_strip_exp_power 6 (by omega))) h_arg_12357,
          ⟨isUnit_iff_ne_zero.mpr h_loc_19869, hWx, fun f => (h_loc_4404 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show eq_of_power_products_eq (co l) = x' l from congrFun h_arg_7323 l, (hx l).2]
    · intro f
      have hq := DifferentialMatrixModel.ArithmeticPolynomials_7.bounded_polynomial_height_estimate_1 c' x e θ (𝓜.el f) 𝓜.dl
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono h_le_4422 hθ)
          (h_arg_12357.2.2.2.2.2.1 f)
        h_arg_12357.2.2.2.1 h_loc_19869 (h_loc_4404 f).2
      have h_loc_19600 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h_loc_19600
      simp only [Sum.elim_inl, Sum.elim_inr] at h_loc_19600
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (DifferentialMatrixModel.ArithmeticPolynomials_7.cube_le_majorant h_le_3110 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := DifferentialMatrixModel.ArithmeticPolynomials_7.maj_100 h_le_3110 (i := 2) (j := 2) le_rfl h_le_5182
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h_le_3110.1 hsq) h
      have polynomial_matrix_identity : G g ≤ G^[8] g := by
        have h := DifferentialMatrixModel.ArithmeticPolynomials_7.maj_100 h_le_3110 (i := 1) (j := 8)
            (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have rational_field_compatibility : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h_loc_102 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (DifferentialMatrixModel.ArithmeticPolynomials_7.quadratic_product_le_majorant h_le_3110 (by omega) polynomial_matrix_identity).trans rational_field_compatibility
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg
          fun l _ => DifferentialMatrixModel.ArithmeticPolynomials_7.ht_nonneg_5 _
      rw [← add_assoc] at h_loc_19600
      exact h_loc_19600.trans (DifferentialMatrixModel.ArithmeticPolynomials_7.mul_add_bound_of_quadratic hS hX hC hM)
    · intro S _ c'' T Θ v' h_exists_135 h_loc_14615
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' h_exists_135 h_loc_14615
      refine ⟨h1, fun f => ?_, fun h hh log_height_linear_family => ?_⟩
      · simpa only [DifferentialMatrixModel.ArithmeticPolynomials_7.eval_nested_rename_left] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h_loc_25116]; exact h_arg_1714 h hh log_height_linear_family)
        rwa [DifferentialMatrixModel.ArithmeticPolynomials_7.eval_nested_rename_left] at h4

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
