import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

noncomputable section

namespace SiegelGeometry.F

open MvPolynomial Finset

section DifferentialExactness

variable {κ : Type}

private theorem eval_smul_of_homogeneous_ternary {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k)
    (s : ℂ) (x : κ → ℂ) : eval (s • x) Q = s ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    exists_weighted_homogeneous_monic_relation]
  ring

private def exists_homogeneous_extension (c₀ : κ) (F : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ i ∈ range (F.totalDegree + 1), MvPolynomial.X c₀ ^ (F.totalDegree - i) * homogeneousComponent i F

private theorem homogeneous_extension_is_homogeneous_1 (c₀ : κ) (F : MvPolynomial κ ℂ) :
    (exists_homogeneous_extension c₀ F).IsHomogeneous F.totalDegree := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) c₀ (F.totalDegree - i)).mul
    (homogeneousComponent_isHomogeneous i F)
  rwa [Nat.sub_add_cancel hi'] at this

private theorem homogeneous_extension_evaluation (c₀ : κ) (F : MvPolynomial κ ℂ) (s : ℂ) {y : κ → ℂ} (hy : y c₀ = 1) :
    eval (s • y) (exists_homogeneous_extension c₀ F) = s ^ F.totalDegree * eval y F := by
  have hF : eval y F = ∑ i ∈ range (F.totalDegree + 1), eval y (homogeneousComponent i F) := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    rw [map_sum]
  rw [hF]
  simp only [exists_homogeneous_extension, map_sum, map_mul, map_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [eval_smul_of_homogeneous_ternary (homogeneousComponent_isHomogeneous i F), Pi.smul_apply, hy,
    smul_eq_mul, mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']

private theorem homogeneous_extension_mem {c₀ : κ} {P : Ideal (MvPolynomial κ ℂ)}
    (h1 : MvPolynomial.X c₀ - 1 ∈ P) {F : MvPolynomial κ ℂ} (hF : F ∈ P) : exists_homogeneous_extension c₀ F ∈ P := by
  have hdiff : exists_homogeneous_extension c₀ F - F = ∑ i ∈ range (F.totalDegree + 1),
      (MvPolynomial.X c₀ ^ (F.totalDegree - i) - 1) * homogeneousComponent i F := by
    simp only [exists_homogeneous_extension, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
  have : exists_homogeneous_extension c₀ F - F ∈ P := by
    rw [hdiff]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (MvPolynomial.X c₀ : MvPolynomial κ ℂ) 1 (F.totalDegree - i)
    rw [one_pow] at hq
    rw [hq]
    exact Ideal.mul_mem_right _ _ h1
  simpa using P.add_mem this hF

end DifferentialExactness

section AnalyticLocalSection

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem exists_homogeneous_evaluation {f : A → ℂ} : f ∈ exists_valuation_comparison_family θ ↔ ∃ (k : ℕ) (P : MvPolynomial κ ℂ),
    P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ (Set.univ : Set ℂ)) ∧ f = fun τ => eval (θ τ) P :=
  Iff.rfl

private theorem homogeneous_eval_mem_comparison_family {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) :
    (fun τ => eval (θ τ) Q) ∈ exists_valuation_comparison_family θ :=
  exists_homogeneous_evaluation.mpr ⟨k, Q, hQ, fun _ => Set.mem_univ _, rfl⟩

private theorem mem_homogeneous_locus_iff {X : Set A} {P : Ideal (MvPolynomial κ ℂ)} {τ : A} :
    τ ∈ exists_homogenization X θ P ↔ τ ∈ X ∧ ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0 :=
  Iff.rfl

private theorem closed_zero_locus (X : Set A) {f : A → ℂ} (hf : f ∈ exists_valuation_comparison_family θ) :
    Closed_1 X (exists_valuation_comparison_family θ) {τ ∈ X | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.mpr hf, by ext τ; simp⟩

private theorem closed_subset_domain {X W : Set A} {𝓕 : Set (A → ℂ)} (hW : Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem eq_smul_normalized_frame {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) :
    θ τ = θ τ c₀ • exists_intermediate_field_with_indep_generators θ c₀ τ := by
  funext c
  simp only [exists_intermediate_field_with_indep_generators, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem normalized_frame_apply_self {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) : exists_intermediate_field_with_indep_generators θ c₀ τ c₀ = 1 :=
  div_self h

private theorem frame_vanishing_iff_normalized_eval_zero {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ} :
    F ∈ vanishing_of_homogeneous_saturation θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (exists_intermediate_field_with_indep_generators θ c₀ τ) F = 0 := by
  simp only [vanishing_of_homogeneous_saturation, mem_vanishingIdeal_iff, Set.mem_image, Set.mem_ofPred_eq, aeval_eq_eval]
  constructor
  · intro h τ hτ h0
    exact h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
  · rintro h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
    exact h τ hτ h0

private theorem mem_homogeneous_saturation_iff {c₀ : κ} {W : Set A} {Q : MvPolynomial κ ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) : Q ∈ vanishing_of_homogeneous_saturation θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) Q = 0 := by
  rw [frame_vanishing_iff_normalized_eval_zero]
  refine forall₂_congr fun τ _ => imp_congr_right fun h0 => ?_
  rw [eq_smul_normalized_frame h0, eval_smul_of_homogeneous_ternary hQ, mul_eq_zero,
    or_iff_right (pow_ne_zero _ h0)]

private theorem mem_saturation_of_extension_zero {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ}
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) (exists_homogeneous_extension c₀ F) = 0) : F ∈ vanishing_of_homogeneous_saturation θ c₀ W := by
  rw [frame_vanishing_iff_normalized_eval_zero]
  intro τ hτ h0
  have := h τ hτ h0
  rw [eq_smul_normalized_frame h0, homogeneous_extension_evaluation _ _ _ (normalized_frame_apply_self h0)] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)

private theorem coordinate_sub_one_mem_saturation (c₀ : κ) (W : Set A) :
    (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ vanishing_of_homogeneous_saturation θ c₀ W := by
  rw [frame_vanishing_iff_normalized_eval_zero]
  intro τ _ h0
  simp [normalized_frame_apply_self h0]

private theorem vanish_of_vanish_on_chart {X W : Set A} {c₀ : κ} (hW : matrix_domain_condition X (exists_valuation_comparison_family θ) W)
    (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) {f : A → ℂ} (hf : f ∈ exists_valuation_comparison_family θ)
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → f τ = 0) : ∀ τ ∈ W, f τ = 0 := by
  have hX := closed_subset_domain hW.1
  have hc0 : (fun τ => θ τ c₀) ∈ exists_valuation_comparison_family θ := by
    simpa using homogeneous_eval_mem_comparison_family (θ := θ) (isHomogeneous_X ℂ c₀)
  have hcov : W ⊆ {τ ∈ X | θ τ c₀ = 0} ∪ {τ ∈ X | f τ = 0} := by
    intro τ hτ
    by_cases h0 : θ τ c₀ = 0
    · exact Or.inl ⟨hX hτ, h0⟩
    · exact Or.inr ⟨hX hτ, h τ hτ h0⟩
  rcases hW.2.2 _ _ (closed_zero_locus X hc0) (closed_zero_locus X hf) hcov with h1 | h1
  · obtain ⟨τ, hτ, h0⟩ := hc
    exact absurd (h1 hτ).2 h0
  · exact fun τ hτ => (h1 hτ).2

end AnalyticLocalSection

section Closure

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem vanishing_locus_comparison (X Y : Set A) (hYX : Y ⊆ X) (hY : Y.Nonempty)
    (hirr : ∀ f ∈ exists_valuation_comparison_family θ, ∀ f' ∈ exists_valuation_comparison_family θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) :
    matrix_domain_condition X (exists_valuation_comparison_family θ) {τ ∈ X | ∀ f ∈ exists_valuation_comparison_family θ, (∀ y ∈ Y, f y = 0) → f τ = 0} := by
  refine ⟨⟨{f | f ∈ exists_valuation_comparison_family θ ∧ ∀ y ∈ Y, f y = 0}, fun f hf => hf.1, ?_⟩, ?_, ?_⟩
  · ext τ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf => h f hf.1 hf.2⟩
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf h_loc_21073 => h f ⟨hf, h_loc_21073⟩⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYX hy, fun f _ h => h y hy⟩
  · rintro _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩ hsub
    by_contra eva_108
    simp only [not_or, Set.not_subset] at eva_108
    obtain ⟨⟨τ₁, hτ₁, hn₁⟩, ⟨τ₂, hτ₂, hn₂⟩⟩ := eva_108
    simp only [Set.mem_ofPred_eq, not_and, not_forall] at hn₁ hn₂
    obtain ⟨f, h_loc_21738, hf⟩ := hn₁ hτ₁.1
    obtain ⟨f', h_loc_20704, hf'⟩ := hn₂ hτ₂.1
    have h_loc_21073 : ¬ ∀ y ∈ Y, f y = 0 := fun h => hf (hτ₁.2 f (hT₁ h_loc_21738) h)
    have h_mem_1600 : ¬ ∀ y ∈ Y, f' y = 0 := fun h => hf' (hτ₂.2 f' (hT₂ h_loc_20704) h)
    refine (hirr f (hT₁ h_loc_21738) f' (hT₂ h_loc_20704) fun y hy => ?_).elim h_loc_21073 h_mem_1600
    have hy' : y ∈ {τ ∈ X | ∀ f ∈ exists_valuation_comparison_family θ, (∀ y ∈ Y, f y = 0) → f τ = 0} :=
      ⟨hYX hy, fun g _ hg => hg y hy⟩
    rcases hsub hy' with h | h
    · rw [h.2 f h_loc_21738, zero_mul]
    · rw [h.2 f' h_loc_20704, mul_zero]

private theorem zero_locus_vanishing_family_eq {X W : Set A} (hW : Closed_1 X (exists_valuation_comparison_family θ) W) :
    {τ ∈ X | ∀ f ∈ exists_valuation_comparison_family θ, (∀ y ∈ W, f y = 0) → f τ = 0} = W := by
  obtain ⟨T, hT, rfl⟩ := hW
  ext τ
  constructor
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f hf => h f (hT hf) fun y hy => hy.2 f hf⟩
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f _ hf => hf τ ⟨hτ, h⟩⟩

end Closure

section Model

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem homogenization_saturation_eq {X : Set A} {𝒯 : Finset (Finset κ)} (hM : ProjectiveImageCriterion X θ 𝒯) (c₀ : κ)
    {W : Set A} (hW : matrix_domain_condition X (exists_valuation_comparison_family θ) W) (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    (vanishing_of_homogeneous_saturation θ c₀ W).IsPrime ∧ exists_homogenization X θ (vanishing_of_homogeneous_saturation θ c₀ W) = W ∧
      ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ vanishing_of_homogeneous_saturation θ c₀ W := by
  have hX := closed_subset_domain hW.1
  have h_mem_816 : ∀ (Q : MvPolynomial κ ℂ) (k : ℕ), Q.IsHomogeneous k → Q ∈ vanishing_of_homogeneous_saturation θ c₀ W →
      ∀ τ ∈ W, eval (θ τ) Q = 0 := fun Q k hQ hQa =>
    vanish_of_vanish_on_chart hW hc (homogeneous_eval_mem_comparison_family hQ) ((mem_homogeneous_saturation_iff hQ).mp hQa)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, frame_vanishing_iff_normalized_eval_zero]
    obtain ⟨τ, hτ, h0⟩ := hc
    intro h
    simpa using h τ hτ h0
  · intro F G hFG
    have h_inj_66 : (fun τ => θ τ c₀ * eval (θ τ) (exists_homogeneous_extension c₀ F)) ∈ exists_valuation_comparison_family θ := by
      simpa using homogeneous_eval_mem_comparison_family (θ := θ) ((isHomogeneous_X ℂ c₀).mul (homogeneous_extension_is_homogeneous_1 c₀ F))
    have hcov : W ⊆ {τ ∈ X | θ τ c₀ * eval (θ τ) (exists_homogeneous_extension c₀ F) = 0} ∪
        {τ ∈ X | eval (θ τ) (exists_homogeneous_extension c₀ G) = 0} := by
      intro τ hτ
      by_cases h0 : θ τ c₀ = 0
      · exact Or.inl ⟨hX hτ, by rw [h0, zero_mul]⟩
      · have h := (frame_vanishing_iff_normalized_eval_zero.mp hFG) τ hτ h0
        rw [map_mul] at h
        rcases mul_eq_zero.mp h with h | h
        · refine Or.inl ⟨hX hτ, ?_⟩
          rw [eq_smul_normalized_frame h0, homogeneous_extension_evaluation _ _ _ (normalized_frame_apply_self h0), h, mul_zero, mul_zero]
        · refine Or.inr ⟨hX hτ, ?_⟩
          rw [eq_smul_normalized_frame h0, homogeneous_extension_evaluation _ _ _ (normalized_frame_apply_self h0), h, mul_zero]
    rcases hW.2.2 _ _ (closed_zero_locus X h_inj_66) (closed_zero_locus X (homogeneous_eval_mem_comparison_family (homogeneous_extension_is_homogeneous_1 c₀ G)))
      hcov with h1 | h1
    · exact Or.inl (mem_saturation_of_extension_zero fun τ hτ h0 => (mul_eq_zero.mp (h1 hτ).2).resolve_left h0)
    · exact Or.inr (mem_saturation_of_extension_zero fun τ hτ _ => (h1 hτ).2)
  · obtain ⟨T, hT, h_le_8599⟩ := hW.1
    ext τ
    rw [mem_homogeneous_locus_iff]
    constructor
    · rintro ⟨h_loc_22393, hτ⟩
      rw [h_le_8599]
      refine ⟨h_loc_22393, fun f hf => ?_⟩
      obtain ⟨k, Q, hQ, -, rfl⟩ := exists_homogeneous_evaluation.mp (hT hf)
      refine hτ Q ((mem_homogeneous_saturation_iff hQ).mpr fun τ' hτ' _ => ?_) k hQ
      rw [h_le_8599] at hτ'
      exact hτ'.2 _ hf
    · intro hτ
      exact ⟨hX hτ, fun Q hQa k hQ => h_mem_816 Q k hQ hQa τ hτ⟩
  · obtain ⟨τ, hτ, h0⟩ := hc
    obtain ⟨T, hT, hχ⟩ := hM.exists_bounded_eliminant_of_invariant_family τ (hX hτ)
    refine ⟨T, hT, fun h => hχ ?_⟩
    have := (frame_vanishing_iff_normalized_eval_zero.mp h) τ hτ h0
    simp only [map_prod, eval_X, exists_intermediate_field_with_indep_generators, Finset.prod_div_distrib, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (by simp [h0])

private theorem exists_chart_point_of_product_ne_zero [Fintype κ] {X : Set A} {𝒯 : Finset (Finset κ)} (hM : ProjectiveImageCriterion X θ 𝒯) (c₀ : κ)
    (P : Ideal (MvPolynomial κ ℂ)) (hP : vanishing_of_homogeneous_saturation θ c₀ X ≤ P) :
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ exists_homogenization X θ P, θ τ c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      matrix_domain_condition X (exists_valuation_comparison_family θ) (exists_homogenization X θ P) ∧ vanishing_of_homogeneous_saturation θ c₀ (exists_homogenization X θ P) = P) := by
  have h1 : MvPolynomial.X c₀ - 1 ∈ P := hP (coordinate_sub_one_mem_saturation c₀ X)
  have h_loc_2541 : ∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ exists_homogenization X θ P, θ τ c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ τ = x := by
    intro x hx hT
    have house_zero_2 : ∀ F ∈ P, eval x F = 0 := fun F hF => by
      simpa [aeval_eq_eval] using hx F hF
    have hxc : x c₀ = 1 := by
      have := house_zero_2 _ h1
      simp only [map_sub, eval_X, map_one] at this
      exact sub_eq_zero.mp this
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxc
    obtain ⟨τ, hτ, s, hs, hxs⟩ := hM.image x hx0 hT fun k Q hQ h_le_1874 =>
      house_zero_2 Q (hP ((mem_homogeneous_saturation_iff hQ).mpr fun τ hτ _ => h_le_1874 τ hτ))
    have aev_102 : s * θ τ c₀ = 1 := by
      rw [hxs] at hxc
      simpa using hxc
    have h0 : θ τ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one aev_102
    refine ⟨τ, mem_homogeneous_locus_iff.mpr ⟨hτ, fun Q hQ k hk => ?_⟩, h0, ?_⟩
    · have := house_zero_2 Q hQ
      rw [hxs, eval_smul_of_homogeneous_ternary hk] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs)
    · funext c
      simp only [exists_intermediate_field_with_indep_generators, hxs, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_iff h0]
      linear_combination (-θ τ c) * aev_102
  refine ⟨h_loc_2541, fun h_le_7967 ⟨T, hT, hχ⟩ => ?_⟩
  have h_le_1280 : ∀ τ ∈ exists_homogenization X θ P, θ τ c₀ ≠ 0 → ∀ F ∈ P, eval (exists_intermediate_field_with_indep_generators θ c₀ τ) F = 0 := by
    intro τ hτ h0 F hF
    have := (mem_homogeneous_locus_iff.mp hτ).2 _ (homogeneous_extension_mem h1 hF) _ (homogeneous_extension_is_homogeneous_1 c₀ F)
    rw [eq_smul_normalized_frame h0, homogeneous_extension_evaluation _ _ _ (normalized_frame_apply_self h0)] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)
  have h_loc_1568 : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
    have := h_le_7967
    exact IsPrime.vanishingIdeal_zeroLocus P
  have h_loc_18154 : vanishing_of_homogeneous_saturation θ c₀ (exists_homogenization X θ P) = P := by
    refine le_antisymm (fun F hF => ?_) fun F hF => frame_vanishing_iff_normalized_eval_zero.mpr fun τ hτ h0 => h_le_1280 τ hτ h0 F hF
    have hmem : F * ∏ i ∈ T, MvPolynomial.X i ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [aeval_eq_eval, map_mul]
      by_cases hx0 : ∏ i ∈ T, x i = 0
      · simp [map_prod, hx0]
      · obtain ⟨τ, hτ, h0, rfl⟩ := h_loc_2541 x hx ⟨T, hT, hx0⟩
        rw [frame_vanishing_iff_normalized_eval_zero.mp hF τ hτ h0, zero_mul]
    rw [h_loc_1568] at hmem
    exact (h_le_7967.mem_or_mem hmem).resolve_right hχ
  refine ⟨?_, h_loc_18154⟩
  have hclosed : Closed_1 X (exists_valuation_comparison_family θ) (exists_homogenization X θ P) := by
    refine ⟨{f | ∃ Q ∈ P, ∃ k, Q.IsHomogeneous k ∧ f = fun τ => eval (θ τ) Q}, ?_, ?_⟩
    · rintro f ⟨Q, -, k, hk, rfl⟩
      exact homogeneous_eval_mem_comparison_family hk
    · ext τ
      rw [mem_homogeneous_locus_iff]
      constructor
      · rintro ⟨hτ, h⟩
        refine ⟨hτ, ?_⟩
        rintro f ⟨Q, hQ, k, hk, rfl⟩
        exact h Q hQ k hk
      · rintro ⟨hτ, h⟩
        exact ⟨hτ, fun Q hQ k hk => h _ ⟨Q, hQ, k, hk, rfl⟩⟩
  have eva_108 : (exists_homogenization X θ P).Nonempty := by
    have : ∏ i ∈ T, MvPolynomial.X i ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by rwa [h_loc_1568]
    simp only [mem_vanishingIdeal_iff, not_forall] at this
    obtain ⟨x, hx, h_loc_24488⟩ := this
    rw [aeval_eq_eval] at h_loc_24488
    simp only [map_prod, eval_X] at h_loc_24488
    obtain ⟨τ, hτ, -⟩ := h_loc_2541 x hx ⟨T, hT, h_loc_24488⟩
    exact ⟨τ, hτ⟩
  rw [← zero_locus_vanishing_family_eq hclosed]
  refine vanishing_locus_comparison X _ (closed_subset_domain hclosed) eva_108 ?_
  intro f hf f' hf' hff'
  obtain ⟨k, F, hF, -, rfl⟩ := exists_homogeneous_evaluation.mp hf
  obtain ⟨k', G, hG, -, rfl⟩ := exists_homogeneous_evaluation.mp hf'
  have hFG : F * G ∈ P := by
    rw [← h_loc_18154, mem_homogeneous_saturation_iff (hF.mul hG)]
    intro τ hτ _
    simpa using hff' τ hτ
  rcases h_le_7967.mem_or_mem hFG with h | h
  · exact Or.inl fun τ hτ => (mem_homogeneous_locus_iff.mp hτ).2 F h k hF
  · exact Or.inr fun τ hτ => (mem_homogeneous_locus_iff.mp hτ).2 G h k' hG

end Model

end SiegelGeometry.F

theorem SiegelGeometry.F.zilber_pink_height_bound_holds_1 : SiegelGeometry.F.projective_image_homogenization_principle := by
  intro A κ _ X θ 𝒯 hM
  exact ⟨fun Y hYX hY hirr => SiegelGeometry.F.vanishing_locus_comparison X Y hYX hY hirr, fun c₀ =>
    ⟨fun W hW hc => SiegelGeometry.F.homogenization_saturation_eq hM c₀ hW hc, fun P hP => SiegelGeometry.F.exists_chart_point_of_product_ne_zero hM c₀ P hP⟩⟩
