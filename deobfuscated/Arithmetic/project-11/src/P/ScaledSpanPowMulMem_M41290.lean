import P.EvalWeightedHomogeneousScale_M68921
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel.valuation_extension_bound
open w_arith NumberFieldPolynomials_7.FiltrationBreakpoints

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem pow_le_monotone_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold power_growth_bound
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem lem_100 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (pow_le_monotone_majorant hG b)

theorem scaled_span_pow_mul_mem {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (pow_le_monotone_majorant hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_mono_of_prime_power_window {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (lem_100 hG _))

theorem le_majorant_of_le_pow_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold power_growth_bound
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem mul_one_add_le_scaled {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have wed_100 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel.valuation_extension_bound

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V MvPolynomial w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.DifferentialMatrixModel NumberFieldPolynomials_7.DifferentialMatrixModel.valuation_extension_bound
  NumberFieldPolynomials_7.DifferentialMatrixModel.PolynomialSubstitution_5 _root_.AbcStatement_1
open Fintype (card)

theorem integral_of_differential_matrix_model (relation : DifferentialMatrixModel.vanishing_specialization_of_iterated_majorant) (derivative : DifferentialMatrixModel.augmented_substitution_pderiv_identity)
    (factor : DifferentialMatrixModel.bounded_monic_presentation) :
    valuation_extension_polynomial_height_condition := by
  intro a G G' exists_square_parameter_configuration hquot h_loc_11860 h_loc_7890 g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := exists_square_parameter_configuration.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have h_le_7551 : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu wed_100 => (hB i).symm ▸ DifferentialMatrixModel.valuation_extension_bound.scaled_span_pow_mul_mem hG hu wed_100
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g :=
      fun h => DifferentialMatrixModel.valuation_extension_bound.iterate_mono_of_prime_power_window hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => DifferentialMatrixModel.valuation_extension_bound.ht_nonneg_of_number_field (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG h_loc_11860 g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, h_mem_1413, hxl⟩ :=
      derivative s F K ι (MultivariateArithmetic.exponential_integrability_inequality.subst c P) x (x ∘ e) hP0 hind hPx
  have h_le_1 : (MultivariateArithmetic.exponential_integrability_inequality.subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact DifferentialMatrixModel.PolynomialSubstitution_5.total_degree_aeval_le_of_weighted_homogeneous _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have h_le_6842 : V.totalDegree ≤ G^[2] g := (DifferentialMatrixModel.PolynomialSubstitution_5.total_degree_le_of_dvd_1 hP0
      hVW).trans h_le_1
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have h_le_3290 : ∀ α, ht ((MultivariateArithmetic.exponential_integrability_inequality.subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [DifferentialMatrixModel.PolynomialSubstitution_5.subst_eq_specialize_left,
        DifferentialMatrixModel.PolynomialSubstitution_5.coeff_specialize_left]
    exact hquot _ F γ c _ ⟨_, 1, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_equiv_coeff_2
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le hPb Sum.swap) α,
        DifferentialMatrixModel.PolynomialSubstitution_5.bounded_of_variable_or_constant _, by simp,
      by simp⟩
  have h_loc_6752 := h_loc_7890 (G^[2] g) F (ι ⊕ Option (Fin s)) (MultivariateArithmetic.exponential_integrability_inequality.subst c P) V _ hcard
      hP0 h_le_1 h_le_3290 hVW hV1
  set h_loc_18741 : K := ∑ l, (μ l : K) * x l with h_le_7333
  have h_loc_7705 : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim h_loc_18741 (x ∘ e)) (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_nat_parameters μ R) =
          aeval (DifferentialMatrixModel.extended_coordinate_tuple μ x (x ∘ e)) R := by
    intro R
    rw [DifferentialMatrixModel.PolynomialSubstitution_5.specialize_nat_parameters, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [DifferentialMatrixModel.extended_coordinate_tuple, h_le_7333]
  set V₁ := DifferentialMatrixModel.PolynomialSubstitution_5.specialize_nat_parameters μ V with hV₁
  have h_loc_1899 : aeval (fun o : Option (Fin s) => o.elim h_loc_18741 (x ∘ e)) V₁ = 0 := by
    rw [hV₁, h_loc_7705]; exact hVx
  have h_ne_zero_949 : V₁ ≠ 0 := by
    intro h0
    apply h_mem_1413
    rw [← h_loc_7705, ← DifferentialMatrixModel.PolynomialSubstitution_5.pderiv_specialize_nat, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, h_arg_7945, h_arg_4952, h_arg_14093, has_matrix_derivative_at_ratio, stable_subspace_of_commuting_span⟩ := factor s F K V₁ h_loc_18741 (x ∘ e) h_ne_zero_949 hind h_loc_1899
  have h_le_6329 : V₁.totalDegree ≤ G^[2] g := (DifferentialMatrixModel.PolynomialSubstitution_5.total_degree_specialize_nat_le μ
      V).trans h_le_6842
  have h_le_1059 : V₂.totalDegree ≤ G^[2] g := (DifferentialMatrixModel.PolynomialSubstitution_5.total_degree_le_of_dvd_1 h_ne_zero_949
      h_arg_7945).trans h_le_6329
  have h2 : 2 ≤ G^[2] g :=
      by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (DifferentialMatrixModel.valuation_extension_bound.lem_100 hG _)
  have h_le_6741 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), Bounded_1 (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
        (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
            MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
        (by omega) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
    · refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const ?_
      simpa using (hμ l).trans (h_le_1.trans Nat.lt_two_pow_self.le)
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
        (by omega) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
  have h_loc_11274 : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, Bounded_1 m R →
      Bounded_1 (m + m * G^[2] g) (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_exponents μ R) :=
          fun hR => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_height_aeval_le hR _ h_le_6741
  have h_le_7040 : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have h_loc_20549 : V₁ = DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables
        (fun α : V.support => V.coeff α)
            (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_exponents μ (DifferentialMatrixModel.PolynomialSubstitution_5.tangent_finrank_eq_trdeg_of_adjoin_eq_top V id)) := by
      rw [DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_nat_commute,
          DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_reconstruct V id _ (fun _ => rfl)]
    rw [h_loc_20549, DifferentialMatrixModel.PolynomialSubstitution_5.coeff_specialize_left]
    exact hquot _ F V.support _ _ ⟨_, 1, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_equiv_coeff_2
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le (h_loc_11274
          (DifferentialMatrixModel.PolynomialSubstitution_5.sum_abs_tangent_coeff_le V id)) Sum.swap) β,
              DifferentialMatrixModel.PolynomialSubstitution_5.bounded_of_variable_or_constant _, by simp, by simp⟩
  have h_loc_11165 : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at has_matrix_derivative_at_ratio stable_subspace_of_commuting_span
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero has_matrix_derivative_at_ratio.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨h_arg_8197, h_ne_zero_518, h_arg_3872⟩ : ∃ h_arg_8197 : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
          DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c' h_arg_8197 = V ∧
          Bounded_1 (V.totalDegree + 1 + V.support.card) h_arg_8197 :=
    ⟨DifferentialMatrixModel.PolynomialSubstitution_5.tangent_finrank_eq_trdeg_of_adjoin_eq_top V
        fun α => Sum.inr (Sum.inl α), DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_reconstruct _ _ _
            fun _ => rfl,
        DifferentialMatrixModel.PolynomialSubstitution_5.sum_abs_tangent_coeff_le _ _⟩
  obtain ⟨W₂, h_arg_1205, h_arg_8951⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), W₂.map
          (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c').toRingHom =
        optionEquivLeft F (Fin s) V₂ ∧ height_polynomial_bound (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨DifferentialMatrixModel.PolynomialSubstitution_5.exists_homogeneous_dot_product (DifferentialMatrixModel.PolynomialSubstitution_5.tangent_finrank_eq_trdeg_of_adjoin_eq_top V₂
        fun β => Sum.inr (Sum.inr β)), by
        rw [DifferentialMatrixModel.PolynomialSubstitution_5.specialize_option_ring_hom, DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_reconstruct
            V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      DifferentialMatrixModel.PolynomialSubstitution_5.height_bound_of_bounded_polynomial (DifferentialMatrixModel.PolynomialSubstitution_5.sum_abs_tangent_coeff_le _
          _)⟩
  have hℓ : DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin
      s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← h_arg_1205, Polynomial.coeff_map]; rfl
  have h_ne_zero_134 : DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨h_loc_6597, h_loc_19004, h_loc_7283⟩ : ∃ h_loc_6597 : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), h_loc_6597.map
          (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c').toRingHom =
        optionEquivLeft F (Fin s) (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_nat_parameters μ (pderiv (Sum.inr none) V)) ∧
          height_polynomial_bound (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) h_loc_6597 :=
    ⟨DifferentialMatrixModel.PolynomialSubstitution_5.exists_homogeneous_dot_product (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_exponents μ (pderiv (Sum.inr
        (Sum.inr none)) h_arg_8197)),
      by rw [DifferentialMatrixModel.PolynomialSubstitution_5.specialize_option_ring_hom, DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_nat_commute,
           ← DifferentialMatrixModel.PolynomialSubstitution_5.pderiv_specialize_left, h_ne_zero_518],
      DifferentialMatrixModel.PolynomialSubstitution_5.height_bound_of_bounded_polynomial (h_loc_11274
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pderiv_3 h_arg_3872 _))⟩
  have hA : ∀ l, ∃ h_loc_23273 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      h_loc_23273.map (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c').toRingHom =
        optionEquivLeft F (Fin s) (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_nat_parameters μ (-pderiv (Sum.inl l) V)) ∧
          height_polynomial_bound (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) h_loc_23273 := fun l =>
    ⟨DifferentialMatrixModel.PolynomialSubstitution_5.exists_homogeneous_dot_product (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_exponents μ (-pderiv (Sum.inr
        (Sum.inl l)) h_arg_8197)),
      by rw [DifferentialMatrixModel.PolynomialSubstitution_5.specialize_option_ring_hom, DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_nat_commute,
           map_neg, ← DifferentialMatrixModel.PolynomialSubstitution_5.pderiv_specialize_left, h_ne_zero_518],
      DifferentialMatrixModel.PolynomialSubstitution_5.height_bound_of_bounded_polynomial (h_loc_11274
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_neg
              (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pderiv_3 h_arg_3872 _)))⟩
  choose h_loc_23273 h_loc_19825 h_loc_23078 using hA
  have he := DifferentialMatrixModel.PolynomialSubstitution_5.specialize_comp_eq c' (x ∘ e)
  have scaled_root_bound : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      eval_parameter_polynomial (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c').toRingHom).eval₂ (aeval (x ∘
            e)).toRingHom y := by
    intro q y
    rw [eval_parameter_polynomial, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ), (q.map (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), eval_sum_vars (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k
            =
          eval_parameter_polynomial (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [scaled_root_bound, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have h_ne_zero_144 : eval_sum_vars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => h_ne_zero_134 (hind (h.trans (map_zero _).symm))
  have eval_weighted_homogeneous_smul_1 : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ), (q.map (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c').toRingHom).natDegree ≤ D →
        eval_parameter_polynomial (algebraMap F K ∘ c') (x ∘ e)
            (eval_sum_vars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_loc_18741)
          (DifferentialMatrixModel.PolynomialSubstitution_5.eval_weighted_homogeneous_scale (W₂.coeff (d + 1)) D q) =
        eval_sum_vars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * eval_parameter_polynomial
            (algebraMap F K ∘ c')
            (x ∘ e) h_loc_18741 q := by
    intro q D hD
    rw [eval_parameter_polynomial, DifferentialMatrixModel.PolynomialSubstitution_5.eval_map_weighted_scale, hsum q h_loc_18741 D hD]
  have h_loc_12674 : eval_parameter_polynomial (algebraMap F K ∘ c') (x ∘ e) h_loc_18741 h_loc_6597 =
      aeval (DifferentialMatrixModel.extended_coordinate_tuple μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [scaled_root_bound, h_loc_19004, DifferentialMatrixModel.PolynomialSubstitution_5.eval_two_option_equiv_left_eq_aeval_1, h_loc_7705]
  have hAv : ∀ l, eval_parameter_polynomial (algebraMap F K ∘ c') (x ∘ e) h_loc_18741 (h_loc_23273 l) =
      -aeval (DifferentialMatrixModel.extended_coordinate_tuple μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [scaled_root_bound, h_loc_19825, DifferentialMatrixModel.PolynomialSubstitution_5.eval_two_option_equiv_left_eq_aeval_1, h_loc_7705, map_neg]
  have h_loc_18432 : eval_parameter_polynomial (algebraMap F K ∘ c') (x ∘ e) h_loc_18741 W₂ = 0 := by
    rw [scaled_root_bound, h_arg_1205, DifferentialMatrixModel.PolynomialSubstitution_5.eval_two_option_equiv_left_eq_aeval_1]
    exact h_arg_14093
  have h_lt_1284 : (DifferentialMatrixModel.PolynomialSubstitution_5.eval_weighted_homogeneous_scale (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le
              (DifferentialMatrixModel.PolynomialSubstitution_5.nat_degree_weighted_scale_le _ d W₂))
  have h_loc_14067 : (Polynomial.X ^ (d + 1) + DifferentialMatrixModel.PolynomialSubstitution_5.eval_weighted_homogeneous_scale (W₂.coeff (d + 1)) d
      W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have h_loc_3366 : eval_parameter_polynomial (algebraMap F K ∘ c') (x ∘ e)
      (eval_sum_vars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_loc_18741)
      (Polynomial.X ^ (d + 1) + DifferentialMatrixModel.PolynomialSubstitution_5.eval_weighted_homogeneous_scale (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ h_loc_18741 (d + 1) (by rw [h_arg_1205, hQ₂])
    rw [h_loc_18432, Finset.sum_range_succ] at h1
    rw [eval_parameter_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        DifferentialMatrixModel.PolynomialSubstitution_5.eval_map_weighted_scale]
    linear_combination (eval_sum_vars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : eval_sum_vars (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          eval_sum_vars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_loc_18741 := by
    rw [map_mul, map_sum, h_le_7333]
    congr 1
    · simp [eval_sum_vars, eval₂_rename, Sum.elim_comp_map]
    · simp [eval_sum_vars]
  have hBD : (h_loc_6597.map (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (h_loc_7283.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((h_loc_23273 l).map (DifferentialMatrixModel.PolynomialSubstitution_5.specialize_left_variables c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((h_loc_23078 l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu wed_100 => hij ▸ (hB _).symm ▸ DifferentialMatrixModel.valuation_extension_bound.scaled_span_pow_mul_mem hG hu wed_100
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (exists_square_parameter_configuration.2 g)
  have h_le_1103 : V.support.card ≤ G^[3] g := by
    refine (DifferentialMatrixModel.PolynomialSubstitution_5.support_card_le_of_total_degree V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (DifferentialMatrixModel.valuation_extension_bound.pow_le_monotone_majorant hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_4749 : V₂.support.card ≤ G^[3] g := by
    refine (DifferentialMatrixModel.PolynomialSubstitution_5.support_card_le_of_total_degree V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (DifferentialMatrixModel.valuation_extension_bound.pow_le_monotone_majorant hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have h_loc_19667 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h_le_6842.trans h23) h_le_1103
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h_le_1059.trans h23) h_le_4749
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with h_arg_3471
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with h_arg_9636
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have abv_100 := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with h_arg_1973
  have h_le_7810 : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have h_loc_16959 : Bounded_1 D (W₂.coeff (d + 1)) := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
      (by omega) (h_arg_8951.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + DifferentialMatrixModel.PolynomialSubstitution_5.eval_weighted_homogeneous_scale (W₂.coeff (d + 1)) d W₂,
    DifferentialMatrixModel.PolynomialSubstitution_5.eval_weighted_homogeneous_scale (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) h_loc_6597,
    fun l => DifferentialMatrixModel.PolynomialSubstitution_5.eval_weighted_homogeneous_scale (W₂.coeff (d + 1))
        (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) (h_loc_23273 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add h_lt_1284, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨h_loc_3366, DifferentialMatrixModel.PolynomialSubstitution_5.specialize_polynomial_of_degree c' (x ∘ e) h_loc_18741 _ (d + 1) _ h_loc_14067 h_ne_zero_134 stable_subspace_of_commuting_span,
        ?_, fun l => ?_⟩
    · rw [eval_weighted_homogeneous_smul_1 h_loc_6597 _ hBD, h_loc_12674]
      exact mul_ne_zero (pow_ne_zero _ h_ne_zero_144) h_mem_1413
    · rw [eval_weighted_homogeneous_smul_1 h_loc_6597 _ hBD, eval_weighted_homogeneous_smul_1 (h_loc_23273 l) _ (hAD l), h_loc_12674, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) h_le_1103 h_le_4749
    have h_le_4488 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans h_le_4488) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (h_loc_6752 α).trans ((DifferentialMatrixModel.valuation_extension_bound.mul_one_add_le_scaled (u := G (G^[2] g)) (v := G (G^[2] g)) hX
          le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have h_loc_3779 : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have h_le_7300 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (h_le_7040 β).trans ((DifferentialMatrixModel.valuation_extension_bound.mul_one_add_le_scaled hX h_loc_3779).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ h_loc_19667
        omega
      have wed_100 : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (h_le_1103.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu wed_100
    have h_le_1288 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (h_loc_7890 (G^[2] g) F (Option (Fin s)) V₁ V₂ _ h_loc_11165 h_ne_zero_949 h_le_6329 h_le_7300 h_arg_7945 h_arg_4952
          β).trans
        ((DifferentialMatrixModel.valuation_extension_bound.mul_one_add_le_scaled (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have h_loc_69 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (exists_square_parameter_configuration.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => DifferentialMatrixModel.valuation_extension_bound.ht_nonneg_of_number_field (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (DifferentialMatrixModel.valuation_extension_bound.lem_100 hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ h_loc_69
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans h_loc_69)
    · exact (h_le_1288 β).trans h_loc_69
  · have h_loc_5629 : ∀ l ∈ (Finset.univ : Finset ι), Bounded_1 (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const
          (by simpa using (hμ l).trans (h_le_1.trans Nat.lt_two_pow_self.le)))
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
    refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_ (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le (h_arg_8951.2 (d + 1)) (Sum.map id e))
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two Finset.univ _ h_loc_5629))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((DifferentialMatrixModel.valuation_extension_bound.le_majorant_of_le_pow_1 hG g).trans (hmono (i := 1)
        (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) h_loc_19667 ha4
    have abv_100 := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) abv_100) (by norm_num)
  · have h_diff_20 : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans h_le_1059
    refine DifferentialMatrixModel.PolynomialSubstitution_5.height_polynomial_bound_mono
        (DifferentialMatrixModel.PolynomialSubstitution_5.height_bound_add_monomial
      (DifferentialMatrixModel.PolynomialSubstitution_5.height_bound_weighted_scale (D := d) h_arg_8951 (h_arg_8951.2 (d + 1))) (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact DifferentialMatrixModel.PolynomialSubstitution_5.height_polynomial_bound_mono
      (DifferentialMatrixModel.PolynomialSubstitution_5.height_bound_weighted_scale
          (DifferentialMatrixModel.PolynomialSubstitution_5.height_polynomial_bound_mono h_loc_7283 (by omega)) h_loc_16959) h_le_7810
  · exact fun l => DifferentialMatrixModel.PolynomialSubstitution_5.height_polynomial_bound_mono
        (DifferentialMatrixModel.PolynomialSubstitution_5.height_bound_weighted_scale
        (DifferentialMatrixModel.PolynomialSubstitution_5.height_polynomial_bound_mono (h_loc_23078 l) (by omega)) h_loc_16959) h_le_7810

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
