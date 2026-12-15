module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ValuationExponentMul_M24412
public import P.ComponentSizeEqFilterRatio_M90108

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.uniform_positive_lower_bound.NumberFieldDedekindDomain_1
open Finset Real NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section Laws
variable {Ω Ω₁ Ω₂ α β : Type}

private lemma entropy_eq_sum_neg_log_mass (μ : AdicLiftingConditions Ω) (X : Ω → α) :
    μ.exists_uniform_residue_bound X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.analytic_component_size fun ω' => X ω' = X ω) := by
  unfold AdicLiftingConditions.exists_uniform_residue_bound
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      μ.w ω * -Real.log (μ.analytic_component_size fun ω' => X ω' = X ω) = μ.w ω * -Real.log (μ.analytic_component_size fun ω' => X ω' = x) := by
    intro ω hω
    rw [(mem_filter.1 hω).2]
  rw [sum_congr rfl h, ← sum_mul]
  simp only [Real.negMulLog, AdicLiftingConditions.analytic_component_size]
  ring

private lemma residue_bound_congr (μ : AdicLiftingConditions Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.exists_uniform_residue_bound X = μ.exists_uniform_residue_bound Y := by
  rw [entropy_eq_sum_neg_log_mass, entropy_eq_sum_neg_log_mass]
  refine sum_congr rfl fun ω _ => ?_
  have hp : (μ.analytic_component_size fun ω' => X ω' = X ω) = μ.analytic_component_size fun ω' => Y ω' = Y ω := by
    unfold AdicLiftingConditions.analytic_component_size
    exact sum_congr (filter_congr fun ω' _ => h ω ω') fun _ _ => rfl
  rw [hp]

private lemma product_measure_fst (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₂ : μ₂.adic_lifting_property) (E : Ω₁ → Prop) :
    (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size (fun ω => E ω.1) = μ₁.analytic_component_size E := by
  unfold AdicLiftingConditions.analytic_component_size AdicLiftingConditions.witt_filtration_finset_prod
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> simp [hE, ← mul_sum, h₂.2]

private lemma product_component_size_snd (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₁ : μ₁.adic_lifting_property) (E : Ω₂ → Prop) :
    (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size (fun ω => E ω.2) = μ₂.analytic_component_size E := by
  unfold AdicLiftingConditions.analytic_component_size AdicLiftingConditions.witt_filtration_finset_prod
  rw [sum_filter, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  by_cases hE : E b <;> simp [hE, ← sum_mul, h₁.2]

private lemma uniform_lifting_property {s : Finset Ω} (hs : s.Nonempty) : (AdicLiftingConditions.exists_uniform_eventual_bound s).adic_lifting_property := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp [AdicLiftingConditions.exists_uniform_eventual_bound], ?_⟩
  simp only [AdicLiftingConditions.exists_uniform_eventual_bound, sum_const, nsmul_eq_mul]
  field_simp

end Laws

private lemma congruent_iff_sub_mem_valuation_subgroups {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K) :
    exists_surjective_residue_map_1 P n x = exists_surjective_residue_map_1 P n y ↔ ∀ q ∈ P, x - y ∈ power_series_derivative_condition.valuation_subgroup q (n q) := by
  constructor
  · intro h q hq
    exact (power_series_derivative_condition.residue_eq_iff_sub_mem_1 q n x y hq).1 (congrFun h q)
  · intro h
    funext q
    by_cases hq : q ∈ P
    · exact (power_series_derivative_condition.residue_eq_iff_sub_mem_1 q n x y hq).2 (h q hq)
    · simp [exists_surjective_residue_map_1, hq]

private lemma residue_update_eq_iff {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (x y : K) :
    exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) x = exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) y ↔
      exists_surjective_residue_map_1 P n x = exists_surjective_residue_map_1 P n y ∧ x - y ∈ power_series_derivative_condition.valuation_subgroup q (n q + 1) := by
  simp only [congruent_iff_sub_mem_valuation_subgroups]
  constructor
  · intro h
    refine ⟨fun q' hq' => ?_, by simpa using h q hq⟩
    have h1 := h q' hq'
    by_cases hlo_172 : q' = q
    · rw [hlo_172] at h1 ⊢
      simp only [Function.update_self] at h1
      exact power_series_derivative_condition.valuation_subgroup_antitone q (by omega : n q ≤ n q + 1) h1
    · simpa [Function.update_of_ne hlo_172] using h1
  · rintro ⟨h, h'⟩ q' hq'
    by_cases hlo_172 : q' = q
    · rw [hlo_172]
      simpa using h'
    · simpa [Function.update_of_ne hlo_172] using h q' hq'

omit [NumberField K] in
private lemma quotient_eq_iff_sub_mem (S : AddSubgroup K) (a a' : K) : (a : K ⧸ S) = a' ↔ a - a' ∈ S := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]

private lemma joint_information_residue_factor {Ω : Type} (μ : AdicLiftingConditions Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) {γ : Type}
    (S : Ω → γ) :
    μ.joint_information Z (fun ω => (S ω, exists_surjective_residue_map_1 P n (Z ω))) -
        μ.joint_information Z (fun ω => (S ω, exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) (Z ω))) =
      μ.joint_information (fun ω => (Z ω : K ⧸ power_series_derivative_condition.valuation_subgroup q (n q + 1))) (fun ω => (S ω, exists_surjective_residue_map_1 P n (Z ω))) := by
  have e1 : μ.exists_uniform_residue_bound (fun ω => (Z ω, (S ω, exists_surjective_residue_map_1 P n (Z ω)))) =
      μ.exists_uniform_residue_bound (fun ω => (Z ω, (S ω, exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) (Z ω)))) := by
    refine residue_bound_congr μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
  have e2 : μ.exists_uniform_residue_bound (fun ω => (S ω, exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) (Z ω))) =
      μ.exists_uniform_residue_bound (fun ω => ((Z ω : K ⧸ power_series_derivative_condition.valuation_subgroup q (n q + 1)), (S ω, exists_surjective_residue_map_1 P n (Z ω)))) := by
    refine residue_bound_congr μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, residue_update_eq_iff n hq, quotient_eq_iff_sub_mem]
    tauto
  unfold AdicLiftingConditions.joint_information
  rw [e1, e2]
  ring

private lemma information_difference_bound {Ω : Type} (μ : AdicLiftingConditions Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) :
    μ.joint_information Z (fun ω => exists_surjective_residue_map_1 P n (Z ω)) -
        μ.joint_information Z (fun ω => exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) (Z ω)) =
      μ.joint_information (fun ω => (Z ω : K ⧸ power_series_derivative_condition.valuation_subgroup q (n q + 1))) (fun ω => exists_surjective_residue_map_1 P n (Z ω)) := by
  have e1 : μ.exists_uniform_residue_bound (fun ω => (Z ω, exists_surjective_residue_map_1 P n (Z ω))) =
      μ.exists_uniform_residue_bound (fun ω => (Z ω, exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) (Z ω))) := by
    refine residue_bound_congr μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
  have e2 : μ.exists_uniform_residue_bound (fun ω => exists_surjective_residue_map_1 P (Function.update n q (n q + 1)) (Z ω)) =
      μ.exists_uniform_residue_bound (fun ω => ((Z ω : K ⧸ power_series_derivative_condition.valuation_subgroup q (n q + 1)), exists_surjective_residue_map_1 P n (Z ω))) := by
    refine residue_bound_congr μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, residue_update_eq_iff n hq, quotient_eq_iff_sub_mem]
    tauto
  unfold AdicLiftingConditions.joint_information
  rw [e1, e2]
  ring

private lemma product_filtration_bound (σ : RationalShadowApproximation K) (B C : Finset K) :
    σ.exists_computable_theta_level B C = (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod (AdicLiftingConditions.exists_uniform_eventual_bound (B ×ˢ C)) := by
  simp only [RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, AdicLiftingConditions.witt_filtration_finset_prod]
  congr 1
  funext p
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem shadow_estimate_at_prime {ε κ : ℝ} (hA : real_parameter_pair_condition ε κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RationalShadowApproximation K} (hB : B.Nonempty) (hC : C.Nonempty)
    (hst : σ.approximation_threshold P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    κ < ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)).analytic_component_size
      fun p => p.1.1 - p.2.1 ∉ power_series_derivative_condition.valuation_subgroup q (σ.n q + 1) := by
  by_contra hlt
  have hle := not_lt.1 hlt
  have hV := hst.1
  have eva_108 : σ.A'.Nonempty := hV.2.1
  set S := power_series_derivative_condition.valuation_subgroup q (σ.n q + 1) with hS
  set n' := Function.update σ.n q (σ.n q + 1) with hn'
  have hP₁ : (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').adic_lifting_property := uniform_lifting_property eva_108
  have hP₂ : (AdicLiftingConditions.exists_uniform_eventual_bound (B ×ˢ C)).adic_lifting_property := uniform_lifting_property (hB.product hC)
  have h_loc_11455 := product_filtration_bound σ B C
  have dif_105 : ((AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod (AdicLiftingConditions.exists_uniform_eventual_bound (B ×ˢ C))).observable_dependence
      (fun ω : K × K × K => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1))
      (fun ω => (exists_surjective_residue_map_1 P σ.n ω.1, exists_surjective_residue_map_1 P σ.n ω.2.1, (ω.1 : K ⧸ S) + (ω.2.1 : K ⧸ S))) := by
    intro ω _ ω' _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hs, hr⟩ := h
    refine ⟨hr, ?_, by rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hs]⟩
    rw [congruent_iff_sub_mem_valuation_subgroups] at hr ⊢
    intro q' hq'
    have hb : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hs
    rw [hb]
    exact neg_mem (hr q' hq')
  have h_mem_832 : (((AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod (AdicLiftingConditions.exists_uniform_eventual_bound (B ×ˢ C))).nonempty_limit_model_reindex
      (fun ω : K × K × K => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1))).analytic_component_size
        (fun p => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) ≤ κ := by
    have exi_115 : (fun p : (K × K × K) × (K × K × K) => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) =
        fun p => p.1.1 - p.2.1 ∉ S := by
      funext p
      simp only [ne_eq, quotient_eq_iff_sub_mem]
    rw [exi_115, ← h_loc_11455]
    exact hle
  have h_loc_14464 := hA (AdicLiftingConditions.exists_uniform_eventual_bound σ.A') (AdicLiftingConditions.exists_uniform_eventual_bound (B ×ˢ C)) (fun a => (a : K ⧸ S)) (fun a => exists_surjective_residue_map_1 P σ.n a)
    (fun p : K × K => (p.1 : K ⧸ S)) (fun p => exists_surjective_residue_map_1 P σ.n p.1)
    (fun ω : K × K × K => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) hP₁ hP₂ dif_105 h_mem_832
  have t1 : (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').joint_information (fun a => (a : K ⧸ S)) (fun a => exists_surjective_residue_map_1 P σ.n a) =
      (σ.exists_computable_theta_level B C).joint_information (fun ω => (ω.1 : K ⧸ S)) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) := by
    rw [h_loc_11455]
    exact (FiniteRealSums.joint_information_eq_of_same_law _ _ _ _ _ _
      fun E => product_measure_fst _ _ hP₂ fun a : K => E ((a : K ⧸ S), exists_surjective_residue_map_1 P σ.n a)).symm
  have t2 : (AdicLiftingConditions.exists_uniform_eventual_bound (B ×ˢ C)).joint_information (fun p : K × K => (p.1 : K ⧸ S)) (fun p => exists_surjective_residue_map_1 P σ.n p.1) =
      (σ.exists_computable_theta_level B C).joint_information (fun ω => (ω.2.1 : K ⧸ S)) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) := by
    rw [h_loc_11455]
    exact (FiniteRealSums.joint_information_eq_of_same_law _ _ _ _ _ _
      fun E => product_component_size_snd _ _ hP₁ fun p : K × K => E ((p.1 : K ⧸ S), exists_surjective_residue_map_1 P σ.n p.1)).symm
  rw [t1, t2, ← h_loc_11455] at h_loc_14464
  refine hst.2.2.2 ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ ⟨⟨?_, Or.inl rfl, ?_, ?_, ?_⟩, ?_,
    Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      fun a ha a' ha' c hc h => hV.2.2.2.2 a ha a' ha' c hc ((residue_update_eq_iff σ.n hq a a').1 h).1⟩
  · exact disjoint_empty_right _
  · exact union_empty _
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, le_rfl, le_rfl⟩
      show σ.n q' ≤ Function.update σ.n q (σ.n q + 1) q'
      rw [Function.update_apply]
      split_ifs with h
      · rw [h]; omega
      · exact le_rfl
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast eva_108.card_pos.ne'
    have h_loc_21451 : ∀ f : RationalShadowApproximation K → ℝ, RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ f =
        f ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ := by
      intro f
      simp [RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average, hc]
    rw [h_loc_21451, h_loc_21451]
    have e1 := joint_information_residue_factor (σ.exists_computable_theta_level B C) σ.n hq (fun ω : K × K × K => ω.1) (fun ω => ω.1 + ω.2.1)
    have e2 := information_difference_bound (σ.exists_computable_theta_level B C) σ.n hq (fun ω : K × K × K => ω.1)
    have spe_100 := information_difference_bound (σ.exists_computable_theta_level B C) σ.n hq (fun ω : K × K × K => ω.2.1)
    have hl : RationalShadowApproximation.exists_computable_theta_level B C ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ = σ.exists_computable_theta_level B C := rfl
    rw [← hn', ← hS] at e1 e2 spe_100
    have h_loc_9570 := congrArg (fun t => ε * t) e2
    have h_loc_11365 := congrArg (fun t => ε * t) spe_100
    simp only [RationalShadowApproximation.local_log_height, RationalShadowApproximation.wedge_derivative_formula, hl]
    linarith

end Corollaries_1.SumProduct_1.uniform_positive_lower_bound.NumberFieldDedekindDomain_1
