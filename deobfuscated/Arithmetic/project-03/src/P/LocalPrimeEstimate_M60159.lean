module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ValuationExponentMul_M24412
public import P.ComponentSizeEqFilterRatio_M90108
public import P.HomCongruenceOfTraceNondegenerate_M95083
public import P.EntropyReindex_M16439
public import P.ResidueFactorizationEq_M44052
public import P.ProjectionColoringApply_M72997
public import P.JointInformationSwapLeft_M26592
public import P.ProductMeasureFst_M38984

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.NumberFieldIdealFactorization
open Finset Real NumberField IsDedekindDomain power_series_derivative_condition HeightOneBalls
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma residue_factorization_update {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {g : ℤ} (hg : 0 ≤ g) (a a' : K) :
    exists_surjective_residue_map_1 P (Function.update n q (n q + g)) a = exists_surjective_residue_map_1 P (Function.update n q (n q + g)) a' ↔
      exists_surjective_residue_map_1 P n a = exists_surjective_residue_map_1 P n a' ∧ a - a' ∈ valuation_subgroup q (n q + g) := by
  have hle : n ≤ Function.update n q (n q + g) := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hg]
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨HeightOneDivisors.residue_factorization_eq P hle h, ?_⟩
    have h' := congrFun h q
    rw [residue_eq_iff_sub_mem_1 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, h'⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [residue_eq_iff_sub_mem_1 q' _ a a' hq']
      by_cases hlo_172 : q' = q
      · subst hlo_172; simpa using h'
      · have := congrFun h q'
        rw [residue_eq_iff_sub_mem_1 q' _ a a' hq'] at this
        simpa [Function.update_of_ne hlo_172] using this
    · simp [exists_surjective_residue_map_1, hq']

private lemma neighborhood_eq_iff_sub_mem (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    prime_valuation_neighborhood q k x = prime_valuation_neighborhood q k y ↔ x - y ∈ valuation_subgroup q k := by
  constructor
  · intro h
    have hx : x ∈ prime_valuation_neighborhood q k x := by simp [prime_valuation_neighborhood]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [prime_valuation_neighborhood, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (valuation_subgroup q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (valuation_subgroup q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

section Laws
variable {Ω α β : Type}

private lemma joint_information_loss_le_log_two (hL : number_field_arithmetic_condition_2) (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Bool) :
    0 ≤ μ.joint_information X Y - μ.joint_information X (fun ω => (Y ω, Z ω)) ∧
      μ.joint_information X Y - μ.joint_information X (fun ω => (Y ω, Z ω)) ≤ Real.log 2 := by
  have dif_105 : μ.observable_dependence (fun ω => (Y ω, Z ω)) Y := fun _ _ _ _ h => (Prod.ext_iff.1 h).1
  have h0 := (hL μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 dif_105
  refine ⟨by linarith, ?_⟩
  have c1 := (hL μ Z Y X hμ).2.2.2.2.2
  have c2 := (hL μ X Y Z hμ).2.2.2.2.2
  have hlo_119 := FiniteDistribution_2.joint_information_swap_left μ X Z Y
  have hn := (hL μ Z (fun ω => (Y ω, X ω)) X hμ).1
  have int_109 := (hL μ Z Y Y hμ).2.1
  have exh_100 := (hL μ Z Y Y hμ).2.2.1
  have key : ∀ s : Finset Bool, Real.log (#s : ℝ) ≤ Real.log 2 := by
    intro s
    have hc : (#s : ℝ) ≤ 2 := by
      have : #s ≤ #(univ : Finset Bool) := card_le_card (subset_univ _)
      simp only [card_univ, Fintype.card_bool] at this
      exact_mod_cast this
    rcases (Nat.cast_nonneg (α := ℝ) #s).lt_or_eq with h | h
    · exact Real.log_le_log h hc
    · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  have h_loc_5194 := exh_100.trans (key _)
  have e : μ.joint_information X Y - μ.joint_information X (fun ω => (Y ω, Z ω)) =
      μ.joint_information Z Y - μ.joint_information Z (fun ω => (Y ω, X ω)) := by linarith
  rw [e]
  linarith

def finset_indicator (t : Finset Ω) (ω : Ω) : Bool := decide (ω ∈ t)

private lemma joint_information_uniform (s t u : Finset Ω) (polynomial_criterion_of_level_bounds : t ⊆ s) (hu : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t) (X : Ω → α)
    (Y : Ω → β) :
    (#t / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound t).joint_information X Y + (#u / #s : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound u).joint_information X Y =
      (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information X (fun ω => (Y ω, finset_indicator t ω)) := by
  have hu' : u = s \ t := by ext ω; simp [hu]
  subst hu'
  exact (AdicRealBound.joint_information_partition_bound s t polynomial_criterion_of_level_bounds X Y).symm

end Laws

omit [Field K] [NumberField K] in
private lemma joint_information_middle_projection {α β : Type} (A₁ B C : Finset K) (hA : A₁.Nonempty) (hC : C.Nonempty) (X : K → α)
    (Y : K → β) :
    (AdicLiftingConditions.exists_uniform_eventual_bound (A₁ ×ˢ B ×ˢ C)).joint_information (fun ω => X ω.2.1) (fun ω => Y ω.2.1) =
      (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information X Y := by
  refine FiniteRealSums.joint_information_eq_of_same_law _ _ _ _ _ _ fun E => ?_
  rw [FiniteRealSums.component_size_eq_filter_ratio, FiniteRealSums.component_size_eq_filter_ratio]
  have hA' : (#A₁ : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hcard : #((A₁ ×ˢ B ×ˢ C).filter fun ω => E (X ω.2.1, Y ω.2.1)) =
      #A₁ * (#(B.filter fun b => E (X b, Y b)) * #C) := by
    rw [show (A₁ ×ˢ B ×ˢ C).filter (fun ω => E (X ω.2.1, Y ω.2.1)) =
      A₁ ×ˢ ((B.filter fun b => E (X b, Y b)) ×ˢ C) by ext ω; simp only [mem_filter, mem_product]; tauto]
    simp [card_product]
  rw [hcard, card_product, card_product]
  push_cast
  field_simp


theorem local_prime_estimate (hE : number_field_arithmetic_condition_2) {ε κ κ₂ : ℝ} (hε : 0 < ε) (hκ₂ : 0 < κ₂) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RationalShadowApproximation K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.approximation_threshold P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K)
    (hx₀ : κ₂ * #σ.A' ≤ #(σ.A'.filter fun a => prime_valuation_neighborhood q (σ.n q + lift Δ) a = x₀ (exists_surjective_residue_map_1 P σ.n a))) :
    (σ.exists_computable_theta_level B C).joint_information (fun ω => prime_valuation_neighborhood q (σ.n q + lift Δ) ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) ≤
      2 * Real.log 2 / (ε * κ₂) := by
  have wed_100 := hst.1
  have hA' : σ.A'.Nonempty := wed_100.2.1
  have hg : 0 ≤ lift Δ := by simp only [lift, analytic_coordinates_of_denominator_ne_zero]; omega
  set g := lift Δ with h_arg_11927
  set A₁ := σ.A'.filter fun a => prime_valuation_neighborhood q (σ.n q + g) a = x₀ (exists_surjective_residue_map_1 P σ.n a) with hA₁
  set n' := Function.update σ.n q (σ.n q + g) with hn'
  have hnn : σ.n ≤ n' := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hn', hg]
    · simp [hn', Function.update_of_ne h]
  have h_loc_7619 : (0 : ℝ) < #σ.A' := by exact_mod_cast hA'.card_pos
  have h_ne_zero_1020 : A₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #A₁ := lt_of_lt_of_le (mul_pos hκ₂ h_loc_7619) hx₀
    exact_mod_cast this
  have exists_square_parameter_configuration := HeightOneDivisors.siegel_step_partition P A C σ wed_100 (filter_subset _ _) h_ne_zero_1020 hnn
  have hnc := hst.2.2.2 ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
  set s := σ.A' ×ˢ B ×ˢ C with hs
  set t := A₁ ×ˢ B ×ˢ C with ht
  have polynomial_criterion_of_level_bounds : t ⊆ s := product_subset_product (filter_subset _ _) subset_rfl
  set u := (σ.A' \ A₁) ×ˢ B ×ˢ C with hu
  have hu' : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t := by
    intro ω
    simp only [hs, ht, hu, mem_sdiff, mem_product]
    tauto
  have hB' : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have h_loc_22028 : (#σ.A' : ℝ) ≠ 0 := h_loc_7619.ne'
  have h_loc_11082 : (#t / #s : ℝ) = #A₁ / #σ.A' := by
    rw [hs, ht, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have h_loc_22101 : (#u / #s : ℝ) = #(σ.A' \ A₁) / #σ.A' := by
    rw [hs, hu, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hμ : (AdicLiftingConditions.exists_uniform_eventual_bound s).adic_lifting_property := IdealNormSums.adic_bound_condition_of_nonempty (hA'.product (hB.product hC))
  have hμt : (AdicLiftingConditions.exists_uniform_eventual_bound t).adic_lifting_property := IdealNormSums.adic_bound_condition_of_nonempty (h_ne_zero_1020.product (hB.product hC))
  have projection_coloring_eq : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β),
      (#A₁ / #σ.A' : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound t).joint_information X Y +
        (#(σ.A' \ A₁) / #σ.A' : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound ((σ.A' \ A₁) ×ˢ B ×ˢ C)).joint_information X Y =
      (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information X (fun ω => (Y ω, finset_indicator t ω)) := by
    intro α β X Y
    rw [← joint_information_uniform s t u polynomial_criterion_of_level_bounds hu' X Y, h_loc_11082, h_loc_22101]
  have hres : ∀ a ∈ A₁, ∀ a' ∈ A₁, exists_surjective_residue_map_1 P σ.n a = exists_surjective_residue_map_1 P σ.n a' → exists_surjective_residue_map_1 P n' a = exists_surjective_residue_map_1 P n' a' := by
    intro a ha a' ha' h
    rw [hn', residue_factorization_update σ.n hq hg]
    refine ⟨h, ?_⟩
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 ha').2
    rw [← neighborhood_eq_iff_sub_mem, h1, h2, h]
  have dif_105 : ∀ {γ : Type} (S : K × K × K → γ),
      (AdicLiftingConditions.exists_uniform_eventual_bound t).joint_information (fun ω => ω.1) (fun ω => (S ω, exists_surjective_residue_map_1 P n' ω.1)) =
        (AdicLiftingConditions.exists_uniform_eventual_bound t).joint_information (fun ω => ω.1) (fun ω => (S ω, exists_surjective_residue_map_1 P σ.n ω.1)) := by
    intro γ S
    refine FiniteDistribution_2.joint_information_congr_right hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' h_loc_10146 h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, HeightOneDivisors.residue_factorization_eq P hnn h.2⟩
    · intro ω hω ω' h_loc_10146 h
      simp only [Prod.mk.injEq] at h ⊢
      have h1 : ω.1 ∈ A₁ := (mem_product.1 hω).1
      have h2 : ω'.1 ∈ A₁ := (mem_product.1 h_loc_10146).1
      exact ⟨h.1, hres _ h1 _ h2 h.2⟩
  have hdet' : (AdicLiftingConditions.exists_uniform_eventual_bound t).joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P n' ω.1) =
      (AdicLiftingConditions.exists_uniform_eventual_bound t).joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) := by
    refine FiniteDistribution_2.joint_information_congr_right hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' h_loc_10146 h
      exact HeightOneDivisors.residue_factorization_eq P hnn h
    · intro ω hω ω' h_loc_10146 h
      exact hres _ (mem_product.1 hω).1 _ (mem_product.1 h_loc_10146).1 h
  have h_loc_3226 : σ.local_log_height P B C - RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (RationalShadowApproximation.local_log_height P B C) =
      ((AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) -
        (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.1)
          (fun ω => ((ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1), finset_indicator t ω))) +
      ((AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) -
        (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.2.2)
          (fun ω => ((ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2), finset_indicator t ω))) := by
    rw [← projection_coloring_eq, ← projection_coloring_eq]
    simp only [RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average, RationalShadowApproximation.local_log_height, RationalShadowApproximation.exists_computable_theta_level]
    rw [dif_105 (fun ω => ω.1 + ω.2.1)]
    ring
  have hb1 := joint_information_loss_le_log_two hE _ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) (finset_indicator t)
  have hb2 := joint_information_loss_le_log_two hE _ hμ (fun ω => ω.2.2)
    (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (finset_indicator t)
  have h_loc_4271 := HeightOnePrimes_3.colored_local_height_bound P A B C σ _ _ ε hε.le exists_square_parameter_configuration hnc (by rw [h_loc_3226]; linarith)
  rw [h_loc_3226] at h_loc_4271
  set t₁ : ℝ := #A₁ / #σ.A' with ht₁
  set t₂ : ℝ := #(σ.A' \ A₁) / #σ.A' with ht₂
  have h_loc_21441 : σ.wedge_derivative_formula P B C - RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (RationalShadowApproximation.wedge_derivative_formula P B C) =
      ((AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) -
        (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.1) (fun ω => (exists_surjective_residue_map_1 P σ.n ω.1, finset_indicator t ω))) +
      ((AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) -
        (t₁ * (AdicLiftingConditions.exists_uniform_eventual_bound t).joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P n' ω.2.1) +
          t₂ * (AdicLiftingConditions.exists_uniform_eventual_bound u).joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1))) +
      ((AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) -
        (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.1) (fun ω => (Quotient.mk σ.lam ω.1, finset_indicator t ω))) +
      ((AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) -
        (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.2.2) (fun ω => (Quotient.mk σ.mu ω.2.2, finset_indicator t ω))) +
      ((AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
        (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => ω.1 * ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), finset_indicator t ω))) := by
    rw [← projection_coloring_eq, ← projection_coloring_eq, ← projection_coloring_eq, ← projection_coloring_eq]
    simp only [RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average, RationalShadowApproximation.wedge_derivative_formula, RationalShadowApproximation.exists_computable_theta_level]
    rw [hdet']
    ring
  have hc1 := joint_information_loss_le_log_two hE _ hμ (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) (finset_indicator t)
  have hc3 := joint_information_loss_le_log_two hE _ hμ (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) (finset_indicator t)
  have hlo_110 := joint_information_loss_le_log_two hE _ hμ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (finset_indicator t)
  have h_loc_9592 := joint_information_loss_le_log_two hE _ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) (finset_indicator t)
  have block_exponential_commute := joint_information_middle_projection σ.A' B C hA' hC (fun b => b) (fun b => exists_surjective_residue_map_1 P σ.n b)
  have h_loc_24417 := joint_information_middle_projection A₁ B C h_ne_zero_1020 hC (fun b => b) (fun b => exists_surjective_residue_map_1 P n' b)
  have scaled_pairing_coeff_square_bound := joint_information_middle_projection σ.A' B C hA' hC (fun b => prime_valuation_neighborhood q (σ.n q + g) b) (fun b => exists_surjective_residue_map_1 P σ.n b)
  have h_loc_8163 : t₂ * (AdicLiftingConditions.exists_uniform_eventual_bound u).joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) =
      t₂ * (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => b) (fun b => exists_surjective_residue_map_1 P σ.n b) := by
    rcases (σ.A' \ A₁).eq_empty_or_nonempty with he | eva_108
    · simp [ht₂, he]
    · rw [joint_information_middle_projection (σ.A' \ A₁) B C eva_108 hC (fun b => b) (fun b => exists_surjective_residue_map_1 P σ.n b)]
  have hμB : (AdicLiftingConditions.exists_uniform_eventual_bound B).adic_lifting_property := IdealNormSums.adic_bound_condition_of_nonempty hB
  have h_loc_3060 : (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => b) (fun b => exists_surjective_residue_map_1 P σ.n b) -
      (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => b) (fun b => exists_surjective_residue_map_1 P n' b) =
      (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => prime_valuation_neighborhood q (σ.n q + g) b) (fun b => exists_surjective_residue_map_1 P σ.n b) := by
    have c1 := (hE (AdicLiftingConditions.exists_uniform_eventual_bound B) (fun b => b) (fun b => exists_surjective_residue_map_1 P σ.n b) (fun b => prime_valuation_neighborhood q (σ.n q + g) b)
      hμB).2.2.2.2.2
    have c2 := (hE (AdicLiftingConditions.exists_uniform_eventual_bound B) (fun b => prime_valuation_neighborhood q (σ.n q + g) b) (fun b => exists_surjective_residue_map_1 P σ.n b) (fun b => b)
      hμB).2.2.2.2.2
    have z := (hE (AdicLiftingConditions.exists_uniform_eventual_bound B) (fun b => prime_valuation_neighborhood q (σ.n q + g) b) (fun b => (exists_surjective_residue_map_1 P σ.n b, b))
      (fun b => prime_valuation_neighborhood q (σ.n q + g) b) hμB).2.2.2.2.1 (fun _ _ _ _ h => by
        have h2 := (Prod.ext_iff.1 h).2
        simp only at h2 ⊢
        rw [h2])
    have ope_100 := FiniteDistribution_2.joint_information_swap_left (AdicLiftingConditions.exists_uniform_eventual_bound B) (fun b => b) (fun b => prime_valuation_neighborhood q (σ.n q + g) b)
      (fun b => exists_surjective_residue_map_1 P σ.n b)
    have cg : (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => b) (fun b => (exists_surjective_residue_map_1 P σ.n b, prime_valuation_neighborhood q (σ.n q + g) b)) =
        (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => b) (fun b => exists_surjective_residue_map_1 P n' b) := by
      refine FiniteDistribution_2.joint_information_congr_right hE hμB _ _ _ ?_ ?_
      · intro b _ b' _ h
        simp only [Prod.mk.injEq] at h
        rw [hn', residue_factorization_update σ.n hq hg]
        exact ⟨h.1, (neighborhood_eq_iff_sub_mem q _ b b').1 h.2⟩
      · intro b _ b' _ h
        simp only at h
        rw [hn', residue_factorization_update σ.n hq hg] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, (neighborhood_eq_iff_sub_mem q _ b b').2 h.2⟩
    linarith
  have h_loc_19000 : t₁ + t₂ = 1 := by
    rw [ht₁, ht₂, ← add_div, div_eq_one_iff_eq h_loc_22028]
    have := card_sdiff_add_card_eq_card (filter_subset (fun a => prime_valuation_neighborhood q (σ.n q + g) a = x₀ (exists_surjective_residue_map_1 P σ.n a)) σ.A')
    rw [← hA₁] at this
    exact_mod_cast (by omega : #A₁ + #(σ.A' \ A₁) = #σ.A')
  have h_ne_zero_173 := (hE (AdicLiftingConditions.exists_uniform_eventual_bound B) (fun b => prime_valuation_neighborhood q (σ.n q + g) b) (fun b => exists_surjective_residue_map_1 P σ.n b)
    (fun b => b) hμB).1
  have mem_base_of_mem_dvr_localizations : κ₂ ≤ t₁ := by rw [ht₁, le_div_iff₀ h_loc_7619]; exact hx₀
  show (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information (fun ω => prime_valuation_neighborhood q (σ.n q + g) ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) ≤ _
  rw [scaled_pairing_coeff_square_bound]
  rw [h_loc_21441, h_loc_8163, h_loc_24417, block_exponential_commute] at h_loc_4271
  rw [le_div_iff₀ (mul_pos hε hκ₂)]
  set H := (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => prime_valuation_neighborhood q (σ.n q + g) b) (fun b => exists_surjective_residue_map_1 P σ.n b)
  have h_loc_5629 : t₁ * H ≤ (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => b) (fun b => exists_surjective_residue_map_1 P σ.n b) -
      (t₁ * (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => b) (fun b => exists_surjective_residue_map_1 P n' b) +
        t₂ * (AdicLiftingConditions.exists_uniform_eventual_bound B).joint_information (fun b => b) (fun b => exists_surjective_residue_map_1 P σ.n b)) := by
    have : t₂ = 1 - t₁ := by linarith
    rw [this, ← h_loc_3060]
    ring_nf
    linarith
  have h_le_7734 : κ₂ * H ≤ t₁ * H := mul_le_mul_of_nonneg_right mem_base_of_mem_dvr_localizations h_ne_zero_173
  nlinarith [hc1.1, hc3.1, hlo_110.1, h_loc_9592.1, hb1.2, hb2.2]

end Corollaries_1.SumProduct_1.NumberFieldIdealFactorization
