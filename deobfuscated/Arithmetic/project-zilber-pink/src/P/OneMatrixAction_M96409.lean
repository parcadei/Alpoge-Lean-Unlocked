import Mathlib
import P.AnalyticLocalSection_M21610
import P.ExistsCommonPolynomialDenominator_M63649

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem eval_smul_of_homogeneous_ternary {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : ι → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hk]
  ring

private theorem exists_boundary_eval_norm_le {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (x : ι → ℂ) :
    ‖eval x P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖x‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  rw [← hk, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _

private theorem norm_eq_of_equiv_1 {ι : Type} [Fintype ι] (π : ι ≃ ι) (a b : ι → ℂ)
    (h : ∀ i, ‖a (π i)‖ = ‖b i‖) : ‖a‖ = ‖b‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      rw [← π.apply_symm_apply j, h]; exact norm_le_pi_norm b _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [← h]; exact norm_le_pi_norm a _)

private theorem homogeneous_elimination_refl {κ : Type} (x : κ → ℂ) : HomogeneousEliminationData x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

private theorem polarization_symm {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem div_eq_of_homogeneous_elimination_1 {κ : Type} {x y z : κ → ℂ} (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := by
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ)
  exact Matrix.map_mul

private theorem extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem matrix_action_mem_of_maps_le (hL : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem matrix_mul_action_eq_comp_apply (hL : nondegenerate_matrix_conditions) (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (γ * δ).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) := by
  simp only [(hL g).1]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, germ_value_mul]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 γ).1

private theorem one_matrix_action (hL : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  rw [(hL g).1, show (1 : GermExpressionBound g).1 = 1 from rfl, extension_map_one]
  exact ((hL g).2.2.1 τ).1

private theorem arithmetic_action_inv_cancel (hL : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 (arithmeticAction_1 γ⁻¹.1 τ) = τ := by
  rw [← matrix_mul_action_eq_comp_apply hL _ _ hτ, mul_inv_cancel, one_matrix_action hL]

private theorem inverse_arithmetic_action (hL : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ⁻¹.1 (arithmeticAction_1 γ.1 τ) = τ := by
  rw [← matrix_mul_action_eq_comp_apply hL _ _ hτ, inv_mul_cancel, one_matrix_action hL]

private theorem evaluation_arithmetic_action (hL : nondegenerate_matrix_conditions) {M : ℕ} (γ : GermExpressionBound g) :
    γ ∈ trace_span_of_paired_scalars g M ↔ ∀ τ ∈ exi_130 g, HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => intro τ _; rw [one_matrix_action hL]; exact homogeneous_elimination_refl _
  | mul x y _ _ hx hy =>
    intro τ hτ
    rw [matrix_mul_action_eq_comp_apply hL _ _ hτ]
    exact div_eq_of_homogeneous_elimination_1 (hy τ hτ) (hx _ (matrix_action_mem_of_maps_le hL y hτ))
  | inv x _ hx =>
    intro τ hτ
    have h := hx _ (matrix_action_mem_of_maps_le hL x⁻¹ hτ)
    rw [arithmetic_action_inv_cancel hL x hτ] at h
    exact polarization_symm h

section Base
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

private theorem exists_theta_multiplier_1 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) :
    ∃ (π : FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) (ζ : FiniteRelationWitnesses g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
      ∀ τ ∈ exi_130 g, ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ ^ 2 = ‖(den γ.1 τ).det‖ ∧
        ∀ i, number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) (π i) = s * ζ i * number_field_evaluation_estimate M τ i := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  refine ⟨π, ζ, hζ, fun τ hτ => ?_⟩
  obtain ⟨s, hs, hi⟩ := h τ hτ
  have hd : (den γ.1 τ).det ≠ 0 := (((hL g).2.1 γ).2 τ hτ).1
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at hs
    exact hd ((pow_eq_zero_iff hn).1 hs.symm)
  refine ⟨s, hs0, ?_, hi⟩
  have h2 := congrArg norm hs
  rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at h2
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hn).1 h2

private theorem arithmetic_action_compatibility (hM : 0 < M) (hB : Base g M c 𝒯) (hL : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ₁ τ₂ : WittCoordinateLift g}
    (h₁ : τ₁ ∈ exi_130 g) (h₂ : τ₂ ∈ exi_130 g) (h : HomogeneousEliminationData (number_field_evaluation_estimate M τ₁) (number_field_evaluation_estimate M τ₂)) :
    HomogeneousEliminationData (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ₁)) (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ₂)) := by
  obtain ⟨π, ζ, -, hm⟩ := exists_theta_multiplier_1 hM hB hL γ
  obtain ⟨s₁, hs₁, -, e₁⟩ := hm τ₁ h₁
  obtain ⟨s₂, hs₂, -, e₂⟩ := hm τ₂ h₂
  obtain ⟨t, ht, e⟩ := h
  refine ⟨s₂ * t / s₁, div_ne_zero (mul_ne_zero hs₂ ht) hs₁, funext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [Pi.smul_apply, smul_eq_mul, e₁, e₂, e, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff hs₁]
  ring

private theorem level_function_germ_bound (hM : 0 < M) (hB : Base g M c 𝒯) (hL : nondegenerate_matrix_conditions) (γ : GermExpressionBound g)
    {f : WittCoordinateLift g → ℂ} (hf : f ∈ level_function_space (g := g) M) :
    ∃ f' ∈ level_function_space (g := g) M, ∀ τ ∈ exi_130 g, (f' τ = 0 ↔ f (arithmeticAction_1 γ.1 τ) = 0) := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨π, ζ, -, hm⟩ := exists_theta_multiplier_1 hM hB hL γ
  let q : FiniteRelationWitnesses g M → MvPolynomial (FiniteRelationWitnesses g M) ℂ := fun j => C (ζ (π.symm j)) * X (π.symm j)
  have hQ : (bind₁ q P).IsHomogeneous k := by
    have h := hP.aeval q (n := 1) fun j => isHomogeneous_C_mul_X _ _
    rwa [one_mul, aeval_eq_bind₁] at h
  refine ⟨fun τ => eval (number_field_evaluation_estimate M τ) (bind₁ q P), ⟨k, _, hQ, fun _ => trivial, rfl⟩, fun τ hτ => ?_⟩
  obtain ⟨s, hs, -, e⟩ := hm τ hτ
  have hact : number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) = s • fun j => ζ (π.symm j) * number_field_evaluation_estimate M τ (π.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [e, Pi.smul_apply, smul_eq_mul, π.symm_apply_apply]
    ring
  have exi_115 : eval (number_field_evaluation_estimate M τ) (bind₁ q P) = eval (fun j => ζ (π.symm j) * number_field_evaluation_estimate M τ (π.symm j)) P := by
    change aeval (number_field_evaluation_estimate M τ) (bind₁ q P) = aeval (fun j => ζ (π.symm j) * number_field_evaluation_estimate M τ (π.symm j)) P
    rw [aeval_bind₁]
    refine congrArg (fun F => aeval F P) (funext fun j => ?_)
    simp [q]
  show eval (number_field_evaluation_estimate M τ) (bind₁ q P) = 0 ↔ eval (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)) P = 0
  rw [hact, eval_smul_of_homogeneous_ternary hP, exi_115, mul_eq_zero_iff_left (pow_ne_zero k hs)]

private theorem witt_function_eval (hB : Base g M c 𝒯) (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ) :
    witt_function_condition fun τ => eval (number_field_evaluation_estimate M τ) P := by
  unfold witt_function_condition
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hB.integral_of_derivation_valuation_bounds i)

end Base

theorem binary_map_spec : binary_lie_comparison_property := by
  intro g M 𝒯 h_arg_1258
  obtain ⟨hM, -, c, c', η, -, -, -, -, -, hB⟩ := h_arg_1258
  have hL := nondegenerate_matrix_conditions_hold
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hN : (trace_span_of_paired_scalars g M).Normal := ⟨fun n hn γ => by
    rw [evaluation_arithmetic_action hL] at hn ⊢
    intro τ hτ
    have h₁ := matrix_action_mem_of_maps_le hL γ⁻¹ hτ
    have h := arithmetic_action_compatibility hM hB hL γ h₁ (matrix_action_mem_of_maps_le hL n h₁) (hn _ h₁)
    rwa [arithmetic_action_inv_cancel hL γ hτ, ← matrix_mul_action_eq_comp_apply hL _ _ h₁, ← matrix_mul_action_eq_comp_apply hL _ _ hτ] at h⟩
  refine ⟨evaluation_arithmetic_action hL, hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have key : ∀ γ : GermExpressionBound g, ∃ p : (FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) × (FiniteRelationWitnesses g M → ℂ), (∀ i, p.2 i ^ (8 * M ^ 2) = 1) ∧
        ∀ τ ∈ exi_130 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) (p.1 i) = s * p.2 i * number_field_evaluation_estimate M τ i :=
      fun γ => by
        obtain ⟨π, ζ, hζ, h⟩ := exists_theta_multiplier_1 hM hB hL γ
        exact ⟨(π, ζ), hζ, fun τ hτ => by
          obtain ⟨s, hs, -, e⟩ := h τ hτ
          exact ⟨s, hs, e⟩⟩
    choose Φ hΦ using key
    have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite :=
      (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
        exact hz
    have hfin : (Set.range Φ).Finite :=
      ((Set.finite_univ (α := FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M)).prod
        (Set.Finite.pi (t := fun _ : FiniteRelationWitnesses g M => {z : ℂ | z ^ (8 * M ^ 2) = 1}) fun _ => hroots)).subset
        (by rintro _ ⟨γ, rfl⟩; exact ⟨trivial, fun i _ => (hΦ γ).1 i⟩)
    have h_loc_19963 : ∀ γ δ, Φ γ = Φ δ → δ * γ⁻¹ ∈ trace_span_of_paired_scalars g M := by
      intro γ δ e
      rw [evaluation_arithmetic_action hL]
      intro τ hτ
      have h₁ := matrix_action_mem_of_maps_le hL γ⁻¹ hτ
      obtain ⟨s, hs, eval_sum_smul_basis⟩ := (hΦ γ).2 _ h₁
      obtain ⟨t, -, exists_unique_adic_variable_lift⟩ := (hΦ δ).2 _ h₁
      have es' : ∀ i, number_field_evaluation_estimate M τ ((Φ δ).1 i) = s * (Φ δ).2 i * number_field_evaluation_estimate M (arithmeticAction_1 γ⁻¹.1 τ) i := by
        intro i
        have h := eval_sum_smul_basis i
        rwa [e, arithmetic_action_inv_cancel hL γ hτ] at h
      refine ⟨t / s, div_ne_zero ?_ hs, funext fun j => ?_⟩
      · rintro rfl
        obtain ⟨T, hT, adj_101⟩ := hB.exists_bounded_eliminant_of_invariant_family _ (matrix_action_mem_of_maps_le hL δ h₁)
        obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
        obtain ⟨i', rfl⟩ := (Φ δ).1.surjective i
        exact adj_101 (Finset.prod_eq_zero hi (by rw [exists_unique_adic_variable_lift, zero_mul, zero_mul]))
      · obtain ⟨i, rfl⟩ := (Φ δ).1.surjective j
        rw [matrix_mul_action_eq_comp_apply hL _ _ hτ, exists_unique_adic_variable_lift, Pi.smul_apply, smul_eq_mul, es', div_mul_eq_mul_div, eq_div_iff hs]
        ring
    have : Finite (GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) := by
      have : Finite (Set.range Φ) := hfin.to_subtype
      refine Finite.of_surjective
        (fun p : Set.range Φ => (QuotientGroup.mk p.2.choose : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M)) fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H γ =>
        refine ⟨⟨Φ γ, γ, rfl⟩, ?_⟩
        have hc := (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose_spec
        show (QuotientGroup.mk _ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) = QuotientGroup.mk γ
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hN.conj_mem _ (h_loc_19963 _ _ hc) (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose⁻¹
    exact Subgroup.finiteIndex_of_finite_quotient
  ·
    intro τ hτ h0
    obtain ⟨T, hT, adj_101⟩ := hB.exists_bounded_eliminant_of_invariant_family τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    exact adj_101 (Finset.prod_eq_zero hi (congrFun h0 i))
  ·
    rintro γ W ⟨T, hT, rfl⟩
    refine ⟨{f' | f' ∈ level_function_space M ∧ ∃ f ∈ T, ∀ τ ∈ exi_130 g, (f' τ = 0 ↔ f (arithmeticAction_1 γ⁻¹.1 τ) = 0)},
      fun f' hf' => hf'.1, ?_⟩
    ext τ
    constructor
    · rintro ⟨σ, ⟨hσ, hz⟩, rfl⟩
      refine ⟨matrix_action_mem_of_maps_le hL γ hσ, fun f' ⟨_, f, hf, hiff⟩ => (hiff _ (matrix_action_mem_of_maps_le hL γ hσ)).2 ?_⟩
      rw [inverse_arithmetic_action hL γ hσ]
      exact hz f hf
    · rintro ⟨hτ, hz⟩
      refine ⟨arithmeticAction_1 γ⁻¹.1 τ, ⟨matrix_action_mem_of_maps_le hL _ hτ, fun f hf => ?_⟩, arithmetic_action_inv_cancel hL γ hτ⟩
      obtain ⟨f', hf', hiff⟩ := level_function_germ_bound hM hB hL γ⁻¹ (hT hf)
      exact (hiff τ hτ).1 (hz f' ⟨hf', f, hf, hiff⟩)
  ·
    rintro W ⟨T, hT, rfl⟩
    ext τ
    constructor
    · rintro ⟨γ, hγ, τ', ⟨hτ', hz⟩, rfl⟩
      refine ⟨matrix_action_mem_of_maps_le hL γ hτ', fun f hf => ?_⟩
      obtain ⟨t, -, e⟩ := (evaluation_arithmetic_action hL γ).1 hγ τ' hτ'
      have h0 := hz f hf
      obtain ⟨k, P, hP, -, rfl⟩ := hT hf
      show eval (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ')) P = 0
      have h_loc_23187 : eval (number_field_evaluation_estimate M τ') P = 0 := h0
      rw [e, eval_smul_of_homogeneous_ternary hP, h_loc_23187, mul_zero]
    · intro hτ
      exact ⟨1, one_mem _, τ, hτ, (one_matrix_action hL τ).symm⟩
  ·
    intro γ τ hτ
    obtain ⟨π, ζ, hζ, hm⟩ := exists_theta_multiplier_1 hM hB hL γ
    obtain ⟨s, -, hs, e⟩ := hm τ hτ
    have h : ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ = ‖s‖ * ‖number_field_evaluation_estimate M τ‖ := by
      rw [← norm_smul]
      refine norm_eq_of_equiv_1 π _ _ fun i => ?_
      rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_eq_one_of_pow_eq_one (hζ i) hn, mul_one]
    rw [h, mul_pow, hs]
  ·
    intro k P hP
    refine ⟨witt_function_eval hB P, fun τ _ τ' _ s e => ?_, ⟨∑ d ∈ P.support, ‖P.coeff d‖, fun τ _ => ?_⟩⟩
    · show eval (number_field_evaluation_estimate M τ') P = s ^ k * eval (number_field_evaluation_estimate M τ) P
      rw [e, eval_smul_of_homogeneous_ternary hP]
    · exact exists_boundary_eval_norm_le hP _

end SiegelGeometry
