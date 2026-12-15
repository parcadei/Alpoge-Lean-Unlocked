import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Core.DifferentiableWithin
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X]

private lemma radical_le_dim_mul_norm_sq {N : ℕ} (v : Space_1 N) : exists_bounded_radical_certificate v ≤ N * ‖v‖ ^ 2 := by
  unfold exists_bounded_radical_certificate
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

theorem normalized_germ_estimate (hS : extend_family_off_zero_locus) {N : ℕ} {U : BoundaryClosedFlags X N} (hU : U.radial_contraction_condition) {D : Set X}
    (hD : U.Ω ⊆ closure D) (h_loc_16229 : D ⊆ U.Ω) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) {g e : X → ℂ} (hg : U.DifferentiablePointGerm g)
    (he : U.DifferentiablePointGerm e) (he1 : e x₀ = 1) {Λ : X → ℝ} (hΛ : ContinuousOn Λ U.Ω) {C : ℝ} (μ : ℕ)
    (hb : ∀ w ∈ D, ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (exists_bounded_radical_certificate (U.p w - U.p x₀) + ‖1 - e w‖ ^ 2) ^ μ) :
    U.regular_at_point g x₀ μ := by
  obtain ⟨hpc, -, -, h_le_1139, h_loc_23680, hcont, -, -⟩ := hS N X U hU
  obtain ⟨O, σ, hσ, h_loc_13692, h_loc_12867, hdiff⟩ := (h_loc_23680 e).1 he x₀ hx₀
  set h_loc_13854 := U.p x₀
  have h_le_1245 : DifferentiableAt ℂ (e ∘ σ) h_loc_13854 := hdiff.differentiableAt (hσ.1.mem_nhds h_loc_13692)
  obtain ⟨K, hK⟩ := h_le_1245.hasFDerivAt.isBigO_sub.bound
  have htend : Tendsto U.p (𝓝[U.Ω] x₀) (𝓝 h_loc_13854) := hpc x₀ hx₀
  have h1 : ∀ᶠ w in 𝓝[U.Ω] x₀, ‖e (σ (U.p w)) - e (σ h_loc_13854)‖ ≤ K * ‖U.p w - h_loc_13854‖ := htend.eventually hK
  have h2 : ∀ᶠ w in 𝓝[U.Ω] x₀, σ (U.p w) = w := by
    have := h_le_1139 O σ hσ h_loc_13854 h_loc_13692
    rwa [h_loc_12867] at this
  have h3 : ∀ᶠ w in 𝓝[U.Ω] x₀, Λ w < Λ x₀ + 1 :=
    (hΛ x₀ hx₀).eventually (gt_mem_nhds (lt_add_one (Λ x₀)))
  set A : ℝ := max C 0 * Real.exp (Λ x₀ + 1) * (N + K ^ 2) ^ μ with hA
  have h_ne_zero_861 : 0 ≤ A := by positivity
  have hloc : ∀ᶠ w in 𝓝[U.Ω] x₀, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - h_loc_13854‖ ^ μ := by
    filter_upwards [h1, h2, h3] with w hw1 exists_norm_reduction h_le_4175 h_mem_1693
    rw [exists_norm_reduction, h_loc_12867, he1] at hw1
    have h_loc_7200 : ‖1 - e w‖ ^ 2 ≤ K ^ 2 * ‖U.p w - h_loc_13854‖ ^ 2 := by
      rw [norm_sub_rev, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hw1 2
    have hsum : exists_bounded_radical_certificate (U.p w - h_loc_13854) + ‖1 - e w‖ ^ 2 ≤ (N + K ^ 2) * ‖U.p w - h_loc_13854‖ ^ 2 := by
      have := radical_le_dim_mul_norm_sq (U.p w - h_loc_13854)
      nlinarith
    have hnn : 0 ≤ exists_bounded_radical_certificate (U.p w - h_loc_13854) + ‖1 - e w‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    have ten_101 : (exists_bounded_radical_certificate (U.p w - h_loc_13854) + ‖1 - e w‖ ^ 2) ^ μ ≤ (N + K ^ 2) ^ μ * (‖U.p w - h_loc_13854‖ ^ μ) ^ 2 := by
      calc _ ≤ ((N + K ^ 2) * ‖U.p w - h_loc_13854‖ ^ 2) ^ μ := pow_le_pow_left₀ hnn hsum μ
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 μ]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (Λ w) ≤ Real.exp (Λ x₀ + 1) := Real.exp_le_exp.2 h_le_4175.le
    have hsq : ‖g w‖ ^ 2 ≤ A * (‖U.p w - h_loc_13854‖ ^ μ) ^ 2 := by
      calc ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (exists_bounded_radical_certificate (U.p w - h_loc_13854) + ‖1 - e w‖ ^ 2) ^ μ := hb w h_mem_1693
        _ ≤ max C 0 * Real.exp (Λ w) * (exists_bounded_radical_certificate (U.p w - h_loc_13854) + ‖1 - e w‖ ^ 2) ^ μ := by
          gcongr
          · exact le_max_left _ _
        _ ≤ max C 0 * Real.exp (Λ x₀ + 1) * ((N + K ^ 2) ^ μ * (‖U.p w - h_loc_13854‖ ^ μ) ^ 2) := by
          gcongr
        _ = A * (‖U.p w - h_loc_13854‖ ^ μ) ^ 2 := by rw [hA]; ring
    calc ‖g w‖ = Real.sqrt (‖g w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A * (‖U.p w - h_loc_13854‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt A * ‖U.p w - h_loc_13854‖ ^ μ := by
        rw [Real.sqrt_mul h_ne_zero_861, Real.sqrt_sq (by positivity)]
  obtain ⟨S, hS, h_mem_1940⟩ : ∃ S ∈ 𝓝[U.Ω] x₀, ∀ w ∈ S, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - h_loc_13854‖ ^ μ :=
    ⟨_, hloc, fun w hw => hw⟩
  obtain ⟨t, ht, hxt, htS⟩ := mem_nhdsWithin.1 hS
  refine ⟨Real.sqrt A, ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)) self_mem_nhdsWithin] with z hz
  obtain ⟨hzt, h_mem_1646⟩ := hz
  have h_mem_1414 : z ∈ closure (t ∩ D) := ht.inter_closure ⟨hzt, hD h_mem_1646⟩
  have h_subset_100 : t ∩ D ⊆ U.Ω := fun w hw => h_loc_16229 hw.2
  have mem_bot_of_is_algebraic : ContinuousWithinAt (fun w => ‖g w‖) (t ∩ D) z :=
    ((hcont g hg z h_mem_1646).norm).mono h_subset_100
  have h_cont_29 : ContinuousWithinAt (fun w => Real.sqrt A * ‖U.p w - h_loc_13854‖ ^ μ) (t ∩ D) z :=
    (((((hpc z h_mem_1646).sub continuousWithinAt_const).norm).pow μ).const_smul (Real.sqrt A)).mono h_subset_100
  exact ContinuousWithinAt.closure_le h_mem_1414 mem_bot_of_is_algebraic h_cont_29 fun w hw => h_mem_1940 w (htS ⟨hw.1, h_subset_100 hw⟩) hw.2

end w_arith.PolynomialLinearAlgebra_1.Core.DifferentiableWithin
