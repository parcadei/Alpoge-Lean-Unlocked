module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ValuationExponentMul_M24412
public import P.ComponentSizeEqFilterRatio_M90108
public import P.HomCongruenceOfTraceNondegenerate_M95083
public import P.ReindexedWeightNonneg_M43052
public import P.PairCostLeOfMinimal_M67009
public import P.JointInformationSwapLeft_M26592
public import P.ProductMeasureFst_M38984

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.NumberRingDedekind
open Finset Real NumberField IsDedekindDomain HeightOneBalls
open scoped Classical

variable {Ω α β γ δ : Type}

private lemma joint_information_pair_le_add (hE : number_field_arithmetic_condition_2) {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) (X : Ω → α) (Z : Ω → γ)
    (Y : Ω → β) : μ.joint_information (fun ω => (X ω, Z ω)) Y ≤ μ.joint_information X Y + μ.joint_information Z Y := by
  have h1 := (hE μ X Y Z hμ).2.2.2.2.2
  have h2 := (hE μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 fun ω _ ω' _ h => congrArg Prod.fst h
  linarith

private lemma joint_information_le_of_dependence (hE : number_field_arithmetic_condition_2) {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.observable_dependence (fun ω => (W ω, Y ω)) X) : μ.joint_information X W ≤ μ.joint_information Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := FiniteDistribution_2.joint_information_swap_left μ X Y W
  linarith

private lemma joint_information_le_of_dependence_1 (hE : number_field_arithmetic_condition_2) {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : μ.observable_dependence Z Y) : μ.joint_information X Z ≤ μ.joint_information X Y :=
  (hE μ X Y Z hμ).2.2.2.1 h

private lemma adic_lifting_reindex (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (W : Ω → γ) : (μ.nonempty_limit_model_reindex W).adic_lifting_property := by
  refine ⟨DedekindNumberRing_2.reindexed_weight_nonneg μ hμ W, ?_⟩
  have h := FiniteRealSums.component_size_reindex μ W hμ fun _ => True
  simp only [AdicLiftingConditions.analytic_component_size, filter_true] at h
  rw [h]
  exact hμ.2

variable {K : Type} [Field K] [NumberField K]

theorem adic_approximation_local_bound (hE : number_field_arithmetic_condition_2) {ε κ padic_subfield h_loc_12850 : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : RationalShadowApproximation K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.approximation_threshold P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} {Δ : ℕ} (m : K → ℤ)
    (hy : (σ.exists_computable_theta_level B C).joint_information (fun ω => prime_valuation_neighborhood q (σ.n q + lift Δ) ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) ≤ padic_subfield)
    (hξ : (σ.exists_computable_theta_level B C).joint_information
      (fun ω => (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (σ.n q + lift Δ + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ h_loc_12850) :
    ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)).joint_information
      (fun x => (hom_congruence_of_trace_nondegenerate q m Δ x.1.2.2, prime_valuation_neighborhood q (σ.n q + lift Δ + hom_congruence_of_trace_nondegenerate q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        prime_valuation_neighborhood q (σ.n q + lift Δ + hom_congruence_of_trace_nondegenerate q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        prime_valuation_neighborhood q (σ.n q + lift Δ) x.1.2.1, prime_valuation_neighborhood q (σ.n q + lift Δ) x.2.2.1))
      (fun x => (Quotient.mk σ.F (x.1.1, x.1.2.2), exists_surjective_residue_map_1 P σ.n x.1.2.1)) ≤ 2 * padic_subfield + 2 * h_loc_12850 := by
  have wed_100 := hst.1
  set μ := σ.exists_computable_theta_level B C with h_arg_11858
  have hμ : μ.adic_lifting_property := DedekindNumberRing_2.adic_lifting_of_nonempty wed_100.2.1 hB hC
  set ν := μ.nonempty_limit_model_reindex fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1) with h_loc_3343
  have hν : ν.adic_lifting_property := adic_lifting_reindex μ hμ _
  have hsupp : ∀ x ∈ ν.supp, (x.1.1 ∈ σ.A' ∧ x.1.2.1 ∈ B ∧ x.1.2.2 ∈ C) ∧ (x.2.1 ∈ σ.A' ∧ x.2.2.1 ∈ B ∧ x.2.2.2 ∈ C) ∧
      x.1.1 + x.1.2.1 = x.2.1 + x.2.2.1 ∧ exists_surjective_residue_map_1 P σ.n x.1.1 = exists_surjective_residue_map_1 P σ.n x.2.1 := by
    intro x hx
    simp only [h_loc_3343, h_arg_11858, AdicLiftingConditions.nonempty_limit_model_reindex, RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, mem_filter, mem_product, Prod.mk.injEq] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  set e : K → ℤ := hom_congruence_of_trace_nondegenerate q m Δ
  set k : ℤ := σ.n q + lift Δ
  set AuxiliaryHypotheses : K × K × K → Quotient σ.F := fun ω => Quotient.mk σ.F (ω.1, ω.2.2)
  set V : (K × K × K) × (K × K × K) → Quotient σ.F × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun x => (AuxiliaryHypotheses x.1, exists_surjective_residue_map_1 P σ.n x.1.2.1)
  set X₁ : (K × K × K) × (K × K × K) → ℤ × Set K := fun x => (e x.1.2.2, prime_valuation_neighborhood q (k + e x.1.2.2) (x.1.1 * x.1.2.2))
  set X₂ : (K × K × K) × (K × K × K) → Set K := fun x => prime_valuation_neighborhood q (k + e x.1.2.2) (x.2.1 * x.1.2.2)
  set X₃ : (K × K × K) × (K × K × K) → Set K := fun x => prime_valuation_neighborhood q k x.1.2.1
  set X₄ : (K × K × K) × (K × K × K) → Set K := fun x => prime_valuation_neighborhood q k x.2.2.1
  have h_loc_18572 : ν.joint_information (fun x => (e x.1.2.2, prime_valuation_neighborhood q (k + e x.1.2.2) (x.1.1 * x.1.2.2), X₂ x, X₃ x, X₄ x)) V ≤
      ν.joint_information (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V :=
    joint_information_le_of_dependence hE hν _ _ V fun x _ x' _ h => by
      simp only [Prod.mk.injEq, X₁] at h ⊢
      exact ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsplit : ν.joint_information (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V ≤
      ν.joint_information X₁ V + ν.joint_information X₂ V + ν.joint_information X₃ V + ν.joint_information X₄ V := by
    have a1 := joint_information_pair_le_add hE hν X₁ (fun x => (X₂ x, X₃ x, X₄ x)) V
    have a2 := joint_information_pair_le_add hE hν X₂ (fun x => (X₃ x, X₄ x)) V
    have a3 := joint_information_pair_le_add hE hν X₃ X₄ V
    linarith
  have h₁ : ν.joint_information X₁ V ≤ h_loc_12850 := by
    have s1 := joint_information_le_of_dependence_1 hE hν X₁ (fun x => AuxiliaryHypotheses x.1) V fun x _ x' _ h => congrArg Prod.fst h
    have s2 : ν.joint_information X₁ (fun x => AuxiliaryHypotheses x.1) = μ.joint_information
        (fun ω => (e ω.2.2, prime_valuation_neighborhood q (k + e ω.2.2) (ω.1 * ω.2.2))) AuxiliaryHypotheses :=
      FiniteRealSums.joint_information_eq_of_same_law ν μ _ _ _ _ fun E =>
        FiniteRealSums.component_size_reindex μ _ hμ fun ω => E ((e ω.2.2, prime_valuation_neighborhood q (k + e ω.2.2) (ω.1 * ω.2.2)), AuxiliaryHypotheses ω)
    linarith
  have h₂ : ν.joint_information X₂ V ≤ h_loc_12850 := by
    have s0 := joint_information_le_of_dependence hE hν X₂
      (fun x => (e x.1.2.2, prime_valuation_neighborhood q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) V fun x _ x' _ h => by
        simp only [Prod.mk.injEq] at h
        exact h.2.2
    have dif_105 : ν.observable_dependence V (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) := by
      intro x hx x' hx' h
      simp only [V, AuxiliaryHypotheses, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := hsupp x hx
      obtain ⟨h_loc_21736, h2', h_loc_24669, h_loc_2751⟩ := hsupp x' hx'
      have e1 : Quotient.mk σ.F (x.2.1, x.1.2.2) = Quotient.mk σ.F (x.1.1, x.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (wed_100.2.2.2.2 _ h1.1 _ h2.1 _ h1.2.2 h4))
      have e2 : Quotient.mk σ.F (x'.2.1, x'.1.2.2) = Quotient.mk σ.F (x'.1.1, x'.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (wed_100.2.2.2.2 _ h_loc_21736.1 _ h2'.1 _ h_loc_21736.2.2 h_loc_2751))
      dsimp only
      rw [e1, e2]
      exact h.1
    have s1 := joint_information_le_of_dependence_1 hE hν
      (fun x => (e x.1.2.2, prime_valuation_neighborhood q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) _ V dif_105
    have s2 : ν.joint_information (fun x => (e x.1.2.2, prime_valuation_neighborhood q (k + e x.1.2.2) (x.2.1 * x.1.2.2)))
        (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) =
        μ.joint_information (fun ω => (e ω.2.2, prime_valuation_neighborhood q (k + e ω.2.2) (ω.1 * ω.2.2))) AuxiliaryHypotheses := by
      refine FiniteRealSums.joint_information_eq_of_same_law ν μ _ _ _ _ fun E => ?_
      have hx := FinsetCardinality.product_event_reindex σ.A' B C (fun p => (p.1 + p.2, exists_surjective_residue_map_1 P σ.n p.1))
        fun x => E ((e x.1.2.2, prime_valuation_neighborhood q (k + e x.1.2.2) (x.1.1 * x.1.2.2)), AuxiliaryHypotheses x.1)
      rw [← FiniteRealSums.component_size_reindex μ _ hμ fun ω => E ((e ω.2.2, prime_valuation_neighborhood q (k + e ω.2.2) (ω.1 * ω.2.2)), AuxiliaryHypotheses ω)]
      exact hx
    linarith
  have h₃ : ν.joint_information X₃ V ≤ padic_subfield := by
    have s1 := joint_information_le_of_dependence_1 hE hν X₃ (fun x => exists_surjective_residue_map_1 P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have s2 : ν.joint_information X₃ (fun x => exists_surjective_residue_map_1 P σ.n x.1.2.1) =
        μ.joint_information (fun ω => prime_valuation_neighborhood q k ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) :=
      FiniteRealSums.joint_information_eq_of_same_law ν μ _ _ _ _ fun E =>
        FiniteRealSums.component_size_reindex μ _ hμ fun ω => E (prime_valuation_neighborhood q k ω.2.1, exists_surjective_residue_map_1 P σ.n ω.2.1)
    linarith
  have h₄ : ν.joint_information X₄ V ≤ padic_subfield := by
    have s1 := joint_information_le_of_dependence_1 hE hν X₄ (fun x => exists_surjective_residue_map_1 P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have hb : ∀ x ∈ ν.supp, exists_surjective_residue_map_1 P σ.n x.1.2.1 = exists_surjective_residue_map_1 P σ.n x.2.2.1 := by
      intro x hx
      obtain ⟨-, -, h3, h4⟩ := hsupp x hx
      have antilinear_part_eq : x.1.2.1 = (x.1.1 + x.1.2.1) - x.1.1 := by ring
      have eb' : x.2.2.1 = (x.1.1 + x.1.2.1) - x.2.1 := by rw [h3]; ring
      rw [antilinear_part_eq, eb']
      exact IdealNormSums.residue_factorization_sub_congr P σ.n _ h4
    have s2 : ν.joint_information X₄ (fun x => exists_surjective_residue_map_1 P σ.n x.1.2.1) = ν.joint_information X₄ (fun x => exists_surjective_residue_map_1 P σ.n x.2.2.1) :=
      FiniteDistribution_2.joint_information_congr_right hE hν _ _ _
        (fun x hx x' hx' h => by rw [← hb x hx, ← hb x' hx']; exact h)
        (fun x hx x' hx' h => by rw [hb x hx, hb x' hx']; exact h)
    have mul_vec_eq_zero_of_det_ne_zero : ν.joint_information X₄ (fun x => exists_surjective_residue_map_1 P σ.n x.2.2.1) =
        μ.joint_information (fun ω => prime_valuation_neighborhood q k ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) :=
      FiniteRealSums.joint_information_eq_of_same_law ν μ _ _ _ _ fun E =>
        FiniteRealSums.mass_product_snd μ _ hμ fun ω => E (prime_valuation_neighborhood q k ω.2.1, exists_surjective_residue_map_1 P σ.n ω.2.1)
    linarith
  have := h_loc_18572.trans hsplit
  linarith

end Corollaries_1.SumProduct_1.NumberRingDedekind
