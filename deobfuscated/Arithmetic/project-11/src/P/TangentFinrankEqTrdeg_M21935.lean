import P.AevalScaledAlgebraMapOfHomogeneous_M24600
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints
open Fintype (card)

open PolynomialSubstitution_7 in
theorem tangent_finrank_eq_trdeg : growth_of_integral_polynomial_bound := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      h_loc_23711 hind hx0
    hnd h_ne_zero_73 stable_subspace_of_commuting_span h_arg_3744 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := eval_sum_vars c' x θ with theta_pos_1
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, matrix_comparison_of_local_data, h_arg_4083, valuation_condition_of_analytic_hypotheses⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := nested_derivative_evaluation c' t ϑ h_loc_23711 h_ne_zero_73 stable_subspace_of_commuting_span
  let N₁ := 10 * (g + 1) ^ 2
  let IsFractionFieldImage : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded_1 N₁ b₁ ∧
    Bounded_1 N₁ b₂ ∧ ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have bounded_field_representation_one : ∀ N, Bounded_1 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded_1 N₁ p → IsFractionFieldImage (ev p) := fun p hp => ⟨p, 1, hp, bounded_field_representation_one N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = eval_parameter_polynomial c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aeval_option_equiv_left_symm c' t ϑ B)
  have h_loc_12144 : Bounded_1 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 (bounded_option_equiv_symm_of_height hB) g)
  have exists_mvpolynomial_of_bivariate : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 g Q → ∃ b, Bounded_1 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * eval_sum_vars c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := height_bound_substitution c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have h_ne_zero_1056 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h_arg_3744
  have h_loc_4511 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 g Q → IsFractionFieldImage (eval_sum_vars c' x Q) :=
      fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := exists_mvpolynomial_of_bivariate Q hQ
    exact ⟨b, _, hb, h_loc_12144, h_ne_zero_1056, hbe.symm⟩
  have hinv : ∀ y, IsFractionFieldImage y → y ≠ 0 → IsFractionFieldImage y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let NoetherianSetSystem : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h_loc_18107 : eval_sum_vars c' x NoetherianSetSystem = ∏ i, t i := by simp [NoetherianSetSystem, eval_sum_vars]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
    (fun f => eval_sum_vars c' x (num f) / eval_sum_vars c' x (den f)) ∪ Finset.univ.image
        fun f =>
        eval_sum_vars c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), eval_parameter_polynomial c' t ϑ
            (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ IsFractionFieldImage y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (bounded_option_equiv_symm_of_height (hA l)),
        MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (bounded_option_equiv_symm_of_height hB), ?_, ?_⟩
      · exact (aeval_option_equiv_left_symm c' t ϑ B).trans_ne h_arg_3744
      · exact (congrArg (· * x l) (aeval_option_equiv_left_symm c' t ϑ B)).trans
          ((hBA l).trans (aeval_option_equiv_left_symm c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, form_nonneg_of_mem, has_matrix_derivative_at_ratio⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := exists_mvpolynomial_of_bivariate _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := exists_mvpolynomial_of_bivariate _ hd
      refine ⟨div_ne_zero form_nonneg_of_mem has_matrix_derivative_at_ratio, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero h_ne_zero_1056 has_matrix_derivative_at_ratio, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, h_loc_4511 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← h_loc_18107]
      exact h_loc_4511 NoetherianSetSystem (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by simp; omega)
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod Finset.univ _
              fun i _ => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _))
    · refine ⟨h_arg_4083, ?_⟩
      have := hconst (X none + C k) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_add_2 (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable none)
            (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const (by simpa using valuation_condition_of_analytic_hypotheses))))
      simpa [ev] using this
    · refine ⟨matrix_comparison_of_local_data, ?_⟩
      have := hconst (C k) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const (g := 1) (by simpa using valuation_condition_of_analytic_hypotheses)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (bounded_option_equiv_symm_of_height (height_polynomial_bound_derivative hW)))
      rwa [aeval_option_equiv_left_symm] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ IsFractionFieldImage y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have h_mem_194 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h_le_7842 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have h_loc_14161 : height_polynomial_bound N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded_1 N₂ D ∧ Bounded_1 N₂ P ∧ eval_sum_vars c' t D
          ≠ 0 ∧
          eval_sum_vars c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h_loc_19178⟩ := PolynomialSubstitution_7.monic_specialization_bound inverse c' t ϑ h_loc_23711 h_loc_14161
        h_ne_zero_73 stable_subspace_of_commuting_span h₁
        h₂ h0 hy
    exact ⟨D, P, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) hD, hP, hD0, h_loc_19178⟩
  choose D P hD hP hD0 h_loc_19178 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h_loc_12342 : eval_sum_vars c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {eval_sum_vars c' t dl, (eval_sum_vars c' t dl)⁻¹}
  have h_mem_278 : ∀ y ∈ F, y ∈ F₀ ∨ y = eval_sum_vars c' t dl ∨ y = (eval_sum_vars c' t dl)⁻¹ :=
      fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have h_mem_1492 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h_mem_278 y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h_loc_12342
    · exact inv_ne_zero h_loc_12342
  have h_cont_68 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h_mem_278 y hy with h | rfl | rfl
    · exact h_mem_1492 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := eval_sum_vars c' t dl) (b := (eval_sum_vars c' t
            dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have h_le_2620 : ∀ f : {y // y ∈ F}, ∃ p, Bounded_1 N₃ p ∧ eval_sum_vars c' t dl * f.1 = ev p := by
    intro f
    rcases h_mem_278 f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'),
        MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (hP _)
            (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le
                (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h_loc_19178, aeval_rename_some, map_prod, map_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod Finset.univ _ fun f' _ => hD f')
            (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aeval_rename_some, h, map_mul]
    · refine ⟨1, bounded_field_representation_one N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h_loc_12342, map_one]
  choose h_arg_3255 h_arg_9092 h_le_2620 using h_le_2620
  have definable_valuation_condition : ∀ y ∈ F₁, y ∈ F := fun y hy => h_mem_1492 _ (h_mem_194 _ hy)
  have h_mem_87 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h_cont_68 _ (definable_valuation_condition _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, definable_valuation_condition _ (by simp [F₁])⟩
  let sym : Ψ → Φ :=
      fun f => ⟨eval_sum_vars c' x (num f) / eval_sum_vars c' x (den f), definable_valuation_condition _ (by simp [F₁])⟩
  let fderiv_inv_apply_1 : Ψ → Φ := fun f => ⟨(eval_sum_vars c' x (den f))⁻¹, h_mem_87 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, definable_valuation_condition _ (by simp [F₁])⟩
  let uniform_bound_self_adjoint_integral_matrix : Φ := ⟨ϑ + k, definable_valuation_condition _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, definable_valuation_condition _ (by simp [F₁])⟩
  let exists_subst_hom_preserving_constant : Φ := ⟨(eval_sum_vars c' t dl)⁻¹, by simp [F]⟩
  let matrix_transform_bound_mono_1 : Φ := ⟨(eval_parameter_polynomial c' t ϑ (Polynomial.derivative W))⁻¹, h_mem_87 (by simp [F₁])⟩
  let 𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (h_arg_3255 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, h_cont_68 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      normalized_coordinate_ratio := fun _ => pt
      monic := ⟨h_loc_23711, fun _ => Polynomial.monic_one⟩
      algebraic_of_affine_coordinates := fun _ => Nat.zero_le _
      adjoin_bound_of_root := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, eval_sum_vars c' t 𝓜.dl * f.1 = eval_parameter_polynomial c' t ϑ (𝓜.el f) := fun f =>
    (h_le_2620 f).trans (eval_nested_option_equiv_left_eq_aeval c' t ϑ (h_arg_3255 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      vanishes_on_ideal (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials c) c'' → IsUnit (eval_sum_vars c'' T 𝓜.dl) →
          eval_parameter_polynomial c'' T Θ 𝓜.W = 0 →
      (∀ f, eval_sum_vars c'' T 𝓜.dl * v' f = eval_parameter_polynomial c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment c' t ϑ
          Subtype.val) H = 0 →
        aeval (ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ wed_100 H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' h_loc_23711 stable_subspace_of_commuting_span h_ne_zero_73 hgen
      (fun f hf => nested_eval_transfer c t hind c'' T hc hf) hu hΘ wed_100 H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let BoundedLatticePairs : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have h_loc_18213 : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      vanishes_on_ideal (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials c) c'' → IsUnit (eval_sum_vars c'' T 𝓜.dl) →
          eval_parameter_polynomial c'' T Θ 𝓜.W = 0 →
      (∀ f, eval_sum_vars c'' T 𝓜.dl * v' f = eval_parameter_polynomial c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e
          i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ wed_100 i
    have h := spec S c'' T Θ v' hc hu hΘ wed_100
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment, co, t])
    simpa [ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      vanishes_on_ideal (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials c) c'' → IsUnit (eval_sum_vars c'' T 𝓜.dl) →
          eval_parameter_polynomial c'' T Θ 𝓜.W = 0 →
      (∀ f, eval_sum_vars c'' T 𝓜.dl * v' f = eval_parameter_polynomial c'' T Θ (𝓜.el f)) →
      v' matrix_transform_bound_mono_1 * eval_parameter_polynomial c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ wed_100
    have h := spec S c'' T Θ v' hc hu hΘ wed_100 (X (Sum.inr (some matrix_transform_bound_mono_1)) * BoundedLatticePairs - 1) (by
      rw [map_sub, map_mul, map_one, eval_renamed_substitution, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, eval_renamed_substitution, aeval_X, sub_eq_zero] at h
  have statement_proved_2 : presentation_ideal_condition_1 𝓜 (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials c) := by
    intro S _ c'' T Θ v' hc hu hΘ wed_100
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ wed_100), fun f => ?_,
      h_loc_18213 S c'' T Θ v' hc hu hΘ wed_100, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ wed_100
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ wed_100 (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment, pt])
      simpa [ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment, sub_eq_zero] using h
  have complete : presentation_ideal_condition 𝓜 (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials c) := by
    refine ⟨uniform_bound_self_adjoint_integral_matrix, sa', exists_subst_hom_preserving_constant, matrix_transform_bound_mono_1, fun S _ c'' T Θ v' hc hu hΘ wed_100 =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ wed_100⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ wed_100
          (X (Sum.inr (some uniform_bound_self_adjoint_integral_matrix)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment, uniform_bound_self_adjoint_integral_matrix, sa'])
      simpa [ExplicitBounds_1.ParametricPolynomialPresentation.combined_variable_assignment, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ wed_100 (X (Sum.inr (some exists_subst_hom_preserving_constant)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, eval_sum_vars_rename_left, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h_loc_12342))
      rwa [map_sub, map_mul, map_one, eval_sum_vars_rename_left, aeval_X, sub_eq_zero] at h
  have h_loc_11455 := le_majorant_of_le_pow_1 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := h_loc_11455 b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (h_loc_11455 g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have neg_three_quarters_lt_im : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have coefficient_linear_map_3 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (linear_le_quadratic_bound g) ((h_loc_11455 g).trans (h12.trans (h23.trans neg_three_quarters_lt_im)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := product_le_quadratic_bound_1 _
    exact e1.trans (e2.trans ((h_loc_11455 _).trans neg_three_quarters_lt_im))
  have bounded : ArithmeticPolynomials.effective_presentation_condition (G^[4] g) 𝓜 := by
    refine ⟨?_, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono ((?_ : _ ≤ N₃).trans hN₃)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans
          (by omega), fun j => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) (hW.2 j)⟩,
      fun f => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono hN₃ (h_arg_9092 f)), fun _ =>
              MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨statement_proved_2, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h_loc_12342, h_ne_zero_73, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, wed_100⟩
  refine ⟨funext (h_loc_18213 S c'' T Θ v' hc hu hΘ wed_100), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ wed_100 (X (Sum.inr (some (fderiv_inv_apply_1 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aeval_rename_sum_coords, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aeval_rename_sum_coords, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ wed_100
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aeval_rename_sum_coords, aeval_rename_sum_coords, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aeval_rename_sum_coords, aeval_rename_sum_coords, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ wed_100 (rename ρ h)
        (by rw [aeval_rename_sum_coords]; exact hh)
    rwa [aeval_rename_sum_coords] at h'

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
