module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ValuationExponentMul_M24412
public import P.ResidueFactorizationEq_M44052
public import P.ProjectionColoringApply_M72997
public import P.JointInformationSwapLeft_M26592
public import P.ComponentSizeEqFilterRatio_M90108
public import P.ProductProbabilitySumRight_M07784

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.IdealNormSums
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))

theorem residue_factorization_eq_and_congr (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P)
    (a a' : K) :
    exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) a = exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) a' ↔
      exists_surjective_residue_map_1 P n a = exists_surjective_residue_map_1 P n a' ∧ a - a' ∈ power_series_derivative_condition.valuation_subgroup q (n q + 1) := by
  have hle : n ≤ Function.update n q (n q + 1) := by
    intro q'
    by_cases h : q' = q
    · subst h
      simp
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨HeightOneDivisors.residue_factorization_eq P hle h, ?_⟩
    have h' := congrFun h q
    rw [power_series_derivative_condition.residue_eq_iff_sub_mem_1 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, hx⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [power_series_derivative_condition.residue_eq_iff_sub_mem_1 q' _ a a' hq']
      by_cases hlo_172 : q' = q
      · subst hlo_172
        simpa using hx
      · have h' := congrFun h q'
        rw [power_series_derivative_condition.residue_eq_iff_sub_mem_1 q' _ a a' hq'] at h'
        simpa [Function.update_of_ne hlo_172] using h'
    · simp [exists_surjective_residue_map_1, hq']

theorem residue_factorization_sub_congr (n : HeightOneSpectrum (𝓞 K) → ℤ) (s : K) {a a' : K} (h : exists_surjective_residue_map_1 P n a = exists_surjective_residue_map_1 P n a') :
    exists_surjective_residue_map_1 P n (s - a) = exists_surjective_residue_map_1 P n (s - a') := by
  funext q
  by_cases hq : q ∈ P
  · rw [power_series_derivative_condition.residue_eq_iff_sub_mem_1 q _ _ _ hq]
    have h' := congrFun h q
    rw [power_series_derivative_condition.residue_eq_iff_sub_mem_1 q _ a a' hq] at h'
    have := (power_series_derivative_condition.valuation_subgroup q (n q)).neg_mem h'
    simpa [sub_sub_sub_cancel_left] using this
  · simp [exists_surjective_residue_map_1, hq]

abbrev valuation_quotient_class (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a : K) :
    K ⧸ power_series_derivative_condition.valuation_subgroup q (n q + 1) :=
  QuotientAddGroup.mk a

theorem residue_eq_iff_sub_mem (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a a' : K) :
    valuation_quotient_class n q a = valuation_quotient_class n q a' ↔ a - a' ∈ power_series_derivative_condition.valuation_subgroup q (n q + 1) := by
  rw [valuation_quotient_class, valuation_quotient_class, QuotientAddGroup.eq]
  constructor
  · intro h
    have := (power_series_derivative_condition.valuation_subgroup q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this
  · intro h
    have := (power_series_derivative_condition.valuation_subgroup q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this

theorem information_residue_increment {Ω β : Type} (hL : number_field_arithmetic_condition_2) {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (a : Ω → K) (Y₀ : Ω → β) :
    μ.joint_information a (fun ω => (Y₀ ω, exists_surjective_residue_map_1 P n (a ω))) -
        μ.joint_information a (fun ω => (Y₀ ω, exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) (a ω))) =
      μ.joint_information (fun ω => valuation_quotient_class n q (a ω)) (fun ω => (Y₀ ω, exists_surjective_residue_map_1 P n (a ω))) := by
  set x : Ω → K ⧸ power_series_derivative_condition.valuation_subgroup q (n q + 1) := fun ω => valuation_quotient_class n q (a ω) with hx
  set Y : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (Y₀ ω, exists_surjective_residue_map_1 P n (a ω)) with hY
  set Y' : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun ω => (Y₀ ω, exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) (a ω)) with hY'
  have h1 : μ.joint_information a Y = μ.joint_information (fun ω => (a ω, x ω)) Y := by
    refine FiniteDistribution_2.joint_information_eq_of_independence hL hμ a (fun ω => (a ω, x ω)) Y ?_ ?_
    · intro ω _ ω' _ h
      have ha : a ω = a ω' := (Prod.ext_iff.1 h).2
      simp only [hx, ha]
    · intro ω _ ω' _ h
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have h2 := (hL μ a Y x hμ).2.2.2.2.2
  have h3 : μ.joint_information a (fun ω => (Y ω, x ω)) = μ.joint_information a Y' := by
    refine FiniteDistribution_2.joint_information_congr_right hL hμ a _ Y' ?_ ?_
    · intro ω _ ω' _ h
      simp only [Prod.mk.injEq, hY, hx] at h
      simp only [hY', Prod.mk.injEq]
      exact ⟨h.1.1, (residue_factorization_eq_and_congr P n hq _ _).2 ⟨h.1.2, (residue_eq_iff_sub_mem n q _ _).1 h.2⟩⟩
    · intro ω _ ω' _ h
      simp only [hY', Prod.mk.injEq] at h
      have hr := (residue_factorization_eq_and_congr P n hq _ _).1 h.2
      simp only [hY, hx, Prod.mk.injEq]
      exact ⟨⟨h.1, hr.1⟩, (residue_eq_iff_sub_mem n q _ _).2 hr.2⟩
  linarith

theorem adic_bound_condition_of_nonempty {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (AdicLiftingConditions.exists_uniform_eventual_bound s).adic_lifting_property := by
  refine ⟨fun _ => by simp [AdicLiftingConditions.exists_uniform_eventual_bound], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [AdicLiftingConditions.exists_uniform_eventual_bound, this]

theorem product_measure_fst {Ω₁ Ω₂ : Type} (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₂ : μ₂.adic_lifting_property) (E : Ω₁ → Prop) :
    (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size (fun ω => E ω.1) = μ₁.analytic_component_size E := by
  rw [AdicLifting.product_probability_sum_right]
  dsimp only
  rw [← sum_mul, h₂.2, one_mul]

theorem product_component_size_snd {Ω₁ Ω₂ : Type} (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₁ : μ₁.adic_lifting_property) (E : Ω₂ → Prop) :
    (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size (fun ω => E ω.2) = μ₂.analytic_component_size E := by
  rw [AdicLifting.product_probability_sum_right]
  unfold AdicLiftingConditions.analytic_component_size
  rw [sum_filter]
  refine sum_congr rfl fun ω₂ _ => ?_
  by_cases h : E ω₂
  · simp only [h, filter_true_of_mem fun _ _ => trivial, ite_true]
    rw [h₁.2, mul_one]
  · simp [h]

theorem joint_information_unit_left {Ω α β : Type} (hL : number_field_arithmetic_condition_2) {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β) :
    μ.joint_information X Y = μ.joint_information X (fun ω => ((), Y ω)) :=
  FiniteDistribution_2.joint_information_congr_right hL hμ X Y _ (fun _ _ _ _ h => by rw [h])
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)

theorem rational_shadow_lower_bound (hL : number_field_arithmetic_condition_2) {ε κ κ' : ℝ} (hA : real_parameter_pair_condition ε κ) (A B C : Finset K) (σ : RationalShadowApproximation K)
    (R₀ : ℕ) (hσ : σ.approximation_threshold P A B C ε κ' R₀) (hB : B.Nonempty) (hC : C.Nonempty) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) :
    κ < (((AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod (AdicLiftingConditions.exists_uniform_eventual_bound B)).nonempty_limit_model_reindex fun ω => (ω.1 + ω.2, exists_surjective_residue_map_1 P σ.n ω.1)).analytic_component_size
      fun p => p.1.1 - p.2.1 ∉ power_series_derivative_condition.valuation_subgroup q (σ.n q + 1) := by
  set n := σ.n
  set n' := Function.update n q (n q + 1)
  set μ₁ := AdicLiftingConditions.exists_uniform_eventual_bound σ.A'
  set μ₂ := AdicLiftingConditions.exists_uniform_eventual_bound B
  set L := AdicLiftingConditions.exists_uniform_eventual_bound (σ.A' ×ˢ B ×ˢ C)
  have h₁ : μ₁.adic_lifting_property := adic_bound_condition_of_nonempty hσ.1.2.1
  have h₂ : μ₂.adic_lifting_property := adic_bound_condition_of_nonempty hB
  have h_le_7967 : (μ₁.witt_filtration_finset_prod μ₂).adic_lifting_property := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    have := product_measure_fst μ₁ μ₂ h₂ (fun _ => True)
    simp only [AdicLiftingConditions.analytic_component_size, filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, h₁.2]
  have h_loc_1885 : L.adic_lifting_property := adic_bound_condition_of_nonempty (hσ.1.2.1.product (hB.product hC))
  set W : K × K → K × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (ω.1 + ω.2, exists_surjective_residue_map_1 P n ω.1) with hW
  set x : K → K ⧸ power_series_derivative_condition.valuation_subgroup q (n q + 1) := valuation_quotient_class n q with hx
  have hlt := HeightOnePrimes_3.shadow_increment_estimate P A B C σ ε κ' R₀ hσ hq
  have h_le_3117 : σ.local_log_height P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : RationalShadowApproximation K).local_log_height P B C =
      (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => x ω.1) W := by
    have e₁ : L.joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P n ω.1)) =
        (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2, exists_surjective_residue_map_1 P n ω.1)) :=
      FiniteRealSums.joint_information_eq_of_same_law _ _ _ _ _ _ fun E =>
        FiniteRealSums.uniform_product_mass σ.A' B C hC fun norm_bound_operator_action => E (norm_bound_operator_action.1, (norm_bound_operator_action.1 + norm_bound_operator_action.2, exists_surjective_residue_map_1 P n norm_bound_operator_action.1))
    have e₂ : L.joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P n' ω.1)) =
        (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2, exists_surjective_residue_map_1 P n' ω.1)) :=
      FiniteRealSums.joint_information_eq_of_same_law _ _ _ _ _ _ fun E =>
        FiniteRealSums.uniform_product_mass σ.A' B C hC fun norm_bound_operator_action => E (norm_bound_operator_action.1, (norm_bound_operator_action.1 + norm_bound_operator_action.2, exists_surjective_residue_map_1 P n' norm_bound_operator_action.1))
    have e₃ := information_residue_increment P hL h_le_7967 n hq (fun ω => ω.1) (fun ω => ω.1 + ω.2)
    simp only [RationalShadowApproximation.local_log_height, RationalShadowApproximation.exists_computable_theta_level]
    linarith
  have h_loc_21441 : σ.wedge_derivative_formula P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : RationalShadowApproximation K).wedge_derivative_formula P B C =
      μ₁.joint_information x (exists_surjective_residue_map_1 P n) + μ₂.joint_information x (exists_surjective_residue_map_1 P n) := by
    have ta : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P m ω.1) = μ₁.joint_information (fun a => a) (exists_surjective_residue_map_1 P m) :=
      fun m => FiniteRealSums.joint_information_eq_of_same_law _ _ _ _ _ _ fun E => by
        rw [FiniteRealSums.uniform_product_mass σ.A' B C hC fun norm_bound_operator_action => E (norm_bound_operator_action.1, exists_surjective_residue_map_1 P m norm_bound_operator_action.1)]
        exact product_measure_fst μ₁ μ₂ h₂ fun a => E (a, exists_surjective_residue_map_1 P m a)
    have tb : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P m ω.2.1) = μ₂.joint_information (fun b => b) (exists_surjective_residue_map_1 P m) :=
      fun m => FiniteRealSums.joint_information_eq_of_same_law _ _ _ _ _ _ fun E => by
        rw [FiniteRealSums.uniform_product_mass σ.A' B C hC fun norm_bound_operator_action => E (norm_bound_operator_action.2, exists_surjective_residue_map_1 P m norm_bound_operator_action.2)]
        exact product_component_size_snd μ₁ μ₂ h₁ fun b => E (b, exists_surjective_residue_map_1 P m b)
    have complex_linear_part_basis := information_residue_increment P hL h₁ n hq (fun a => a) (fun _ => ())
    have antilinear_part_eq := information_residue_increment P hL h₂ n hq (fun b => b) (fun _ => ())
    rw [← joint_information_unit_left hL h₁, ← joint_information_unit_left hL h₁, ← joint_information_unit_left hL h₁] at complex_linear_part_basis
    rw [← joint_information_unit_left hL h₂, ← joint_information_unit_left hL h₂, ← joint_information_unit_left hL h₂] at antilinear_part_eq
    simp only [RationalShadowApproximation.wedge_derivative_formula, RationalShadowApproximation.exists_computable_theta_level]
    rw [ta n, ta n', tb n, tb n']
    linarith
  have dif_105 : (μ₁.witt_filtration_finset_prod μ₂).observable_dependence W (fun ω => (exists_surjective_residue_map_1 P n ω.1, exists_surjective_residue_map_1 P n ω.2, x ω.1 + x ω.2)) := by
    intro ω _ ω' _ h
    simp only [hW, Prod.mk.injEq] at h
    have hb : ω.2 = ω.1 + ω.2 - ω.1 := by ring
    have hb' : ω'.2 = ω'.1 + ω'.2 - ω'.1 := by ring
    have hr : exists_surjective_residue_map_1 P n ω.2 = exists_surjective_residue_map_1 P n ω'.2 := by
      rw [hb, hb', h.1]
      exact residue_factorization_sub_congr P n _ h.2
    have hs : x ω.1 + x ω.2 = x ω'.1 + x ω'.2 := by
      simp only [hx, valuation_quotient_class, ← QuotientAddGroup.mk_add, h.1]
    simp only [Prod.mk.injEq]
    exact ⟨h.2, hr, hs⟩
  have exi_115 : (fun p : (K × K) × (K × K) => x p.1.1 ≠ x p.2.1) =
      fun p => p.1.1 - p.2.1 ∉ power_series_derivative_condition.valuation_subgroup q (σ.n q + 1) :=
    funext fun p => propext (by rw [ne_eq, hx, residue_eq_iff_sub_mem])
  by_contra hle
  push Not at hle
  rw [← exi_115] at hle
  have h_loc_14464 := hA μ₁ μ₂ x (exists_surjective_residue_map_1 P n) x (exists_surjective_residue_map_1 P n) W h₁ h₂ dif_105 hle
  rw [← h_le_3117, ← h_loc_21441] at h_loc_14464
  linarith

end Corollaries_1.SumProduct_1.IdealNormSums
