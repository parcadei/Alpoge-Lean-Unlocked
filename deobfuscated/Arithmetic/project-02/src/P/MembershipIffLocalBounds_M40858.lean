import P.CommonValuationCriteria_M26430
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField Module

namespace ExtendedValuation

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem same_power_classes_symm {N : IterateUpperBound L t} {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') : AbsoluteValueExtensionPoint.SamePowerClasses N b' b :=
  fun a ha => (h a ha).symm

theorem same_power_classes_trans {N : IterateUpperBound L t} {b b' b'' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b')
    (h' : AbsoluteValueExtensionPoint.SamePowerClasses N b' b'') : AbsoluteValueExtensionPoint.SamePowerClasses N b b'' :=
  fun a ha => (h a ha).trans (h' a ha)

theorem lift_monomial_product {N N' : IterateUpperBound L t} (hle : N.1 ≤ N'.1) {b b' : AbsoluteValueExtensionPoint L t}
    (h : AbsoluteValueExtensionPoint.SamePowerClasses N' b b') : AbsoluteValueExtensionPoint.SamePowerClasses N b b' :=
  fun a ha => h a (hle ha)

theorem coordinate_dichotomy_congr {N : IterateUpperBound L t} {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') :
    b.exists_adjoin_coeffs_of_valuation_cover N = b'.exists_adjoin_coeffs_of_valuation_cover N := by
  unfold AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def matrix_factorization_condition (N : IterateUpperBound L t) (φ : AbsoluteValueExtensionPoint L t → ℝ) : Prop :=
  ∀ b b', AbsoluteValueExtensionPoint.SamePowerClasses N b b' → φ b = φ b'

def place_function_condition_1 (N : IterateUpperBound L t) (φ : AbsoluteValueExtensionPoint L t → ℝ) : Prop :=
  ∃ s : Finset (AbsoluteValueExtensionPoint L t), ∀ b, φ b = 0 ∨ ∃ b' ∈ s, AbsoluteValueExtensionPoint.SamePowerClasses N b b'

def extend_coordinate_data (N : IterateUpperBound L t) (σ : Place_1 L N.1 → AbsoluteValueExtensionPoint L t) (φ : AbsoluteValueExtensionPoint L t → ℝ) : ℝ :=
  ∑ᶠ P, φ (σ P) / ((σ P).exists_adjoin_coeffs_of_valuation_cover N * finrank L⟮t⟯ N.1)

theorem matrix_factorization_condition.mono {N N' : IterateUpperBound L t} (hle : N.1 ≤ N'.1) {φ : AbsoluteValueExtensionPoint L t → ℝ}
    (h : matrix_factorization_condition N φ) : matrix_factorization_condition N' φ :=
  fun b b' hs => h b b' (lift_monomial_product hle hs)

theorem place_function_condition_1.add {N : IterateUpperBound L t} {φ ψ : AbsoluteValueExtensionPoint L t → ℝ} (hφ : place_function_condition_1 N φ)
    (hψ : place_function_condition_1 N ψ) : place_function_condition_1 N (φ + ψ) := by
  classical
  obtain ⟨s₁, h₁⟩ := hφ
  obtain ⟨s₂, h₂⟩ := hψ
  refine ⟨s₁ ∪ s₂, fun b => ?_⟩
  rcases h₁ b with h₁ | ⟨b', hb', hs⟩
  · rcases h₂ b with h₂ | ⟨b', hb', hs⟩
    · left; simp [h₁, h₂]
    · exact Or.inr ⟨b', Finset.mem_union_right _ hb', hs⟩
  · exact Or.inr ⟨b', Finset.mem_union_left _ hb', hs⟩

theorem place_function_condition_1.smul {N : IterateUpperBound L t} {φ : AbsoluteValueExtensionPoint L t → ℝ} (c : ℝ) (hφ : place_function_condition_1 N φ) :
    place_function_condition_1 N (c • φ) := by
  obtain ⟨s, h⟩ := hφ
  refine ⟨s, fun b => ?_⟩
  rcases h b with h | h
  · left; simp [h]
  · exact Or.inr h

section h_arg_10583

variable {N : IterateUpperBound L t} {π : AbsoluteValueExtensionPoint L t → Place_1 L N.1} {σ : Place_1 L N.1 → AbsoluteValueExtensionPoint L t}

theorem exists_local_integral_chart (hπ : place_projection_condition N π) (hσ : ∀ P, π (σ P) = P) {φ : AbsoluteValueExtensionPoint L t → ℝ}
    (hφ : place_function_condition_1 N φ) : ∃ T : Finset (Place_1 L N.1), ∀ P ∉ T, φ (σ P) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hφ
  refine ⟨s.image π, fun P hP => ?_⟩
  rcases hs (σ P) with h | ⟨b', hb', h_loc_19963⟩
  · exact h
  · exfalso
    apply hP
    rw [Finset.mem_image]
    exact ⟨b', hb', by rw [(hπ.2.1 b' (σ P)).mpr (same_power_classes_symm h_loc_19963), hσ]⟩

theorem weighted_place_sum_1 {φ : AbsoluteValueExtensionPoint L t → ℝ} (T : Finset (Place_1 L N.1))
    (hT : ∀ P ∉ T, φ (σ P) = 0) :
    extend_coordinate_data N σ φ = ∑ P ∈ T, φ (σ P) / ((σ P).exists_adjoin_coeffs_of_valuation_cover N * finrank L⟮t⟯ N.1) := by
  unfold extend_coordinate_data
  apply finsum_eq_sum_of_support_subset
  intro P hP
  by_contra h
  exact hP (by simp only [hT P h, zero_div])

theorem extend_coordinate_data_add (hπ : place_projection_condition N π) (hσ : ∀ P, π (σ P) = P) {φ ψ : AbsoluteValueExtensionPoint L t → ℝ}
    (hφ : place_function_condition_1 N φ) (hψ : place_function_condition_1 N ψ) :
    extend_coordinate_data N σ (φ + ψ) = extend_coordinate_data N σ φ + extend_coordinate_data N σ ψ := by
  classical
  obtain ⟨T₁, h₁⟩ := exists_local_integral_chart hπ hσ hφ
  obtain ⟨T₂, h₂⟩ := exists_local_integral_chart hπ hσ hψ
  have h₁' : ∀ P ∉ T₁ ∪ T₂, φ (σ P) = 0 := fun P hP =>
    h₁ P fun h => hP (Finset.mem_union_left _ h)
  have h₂' : ∀ P ∉ T₁ ∪ T₂, ψ (σ P) = 0 := fun P hP =>
    h₂ P fun h => hP (Finset.mem_union_right _ h)
  rw [weighted_place_sum_1 _ h₁', weighted_place_sum_1 _ h₂',
    weighted_place_sum_1 (φ := φ + ψ) _ fun P hP => by simp [h₁' P hP, h₂' P hP],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.add_apply, add_div]

theorem extend_coordinate_data_smul (hπ : place_projection_condition N π) (hσ : ∀ P, π (σ P) = P) {φ : AbsoluteValueExtensionPoint L t → ℝ} (c : ℝ)
    (hφ : place_function_condition_1 N φ) : extend_coordinate_data N σ (c • φ) = c * extend_coordinate_data N σ φ := by
  obtain ⟨T, hT⟩ := exists_local_integral_chart hπ hσ hφ
  rw [weighted_place_sum_1 _ hT, weighted_place_sum_1 (φ := c • φ) T fun P hP => by simp [hT P hP],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem membership_iff_local_bounds (hM : intermediate_field_polynomial_principle) (hc : IsCurveFunctionField L N.1) (hπ : place_projection_condition N π) (b : AbsoluteValueExtensionPoint L t)
    (hu : 0 < b.exists_adjoin_coeffs_of_valuation_cover N) (a : N.1) : a ∈ (π b).R ↔ b.1 a ≤ 1 := by
  have := hc
  rw [hM L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [Place_1.finrank_le_sum_local_contributions]
  rw [Place_1.filtration_iff_le_valuation _ ha]
  have h := hπ.2.2 b a
  have ha' : (a : Ω) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b.1 a := by
    have : b.1 (a : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha'
    exact_mod_cast pos_iff_ne_zero.mpr this
  constructor
  · intro h0
    by_contra h1
    rw [not_le] at h1
    have hl : eta_100 (b.1 a) < 0 := by
      unfold eta_100
      exact neg_neg_of_pos (Real.log_pos (by exact_mod_cast h1))
    rw [h] at hl
    have : (0 : ℝ) ≤ ((π b).valuation_pow_degree_le_of_total_degree_le a : ℝ) := by exact_mod_cast h0
    nlinarith
  · intro h1
    have hl : 0 ≤ eta_100 (b.1 a) := by
      unfold eta_100
      exact neg_nonneg.mpr (Real.log_nonpos analytic_polynomial_condition_of_special_linear.le (by exact_mod_cast h1))
    rw [h] at hl
    exact_mod_cast nonneg_of_mul_nonneg_left hl hu

end h_arg_10583

theorem place_ext_of_ring_eq {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : Place_1 k F}
    (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section bounded_lattice_pairs_of_mem

variable {N N' : IterateUpperBound L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1]
  [FiniteDimensional N.1 N'.1] {π : AbsoluteValueExtensionPoint L t → Place_1 L N.1} {π' : AbsoluteValueExtensionPoint L t → Place_1 L N'.1}

theorem curve_residue_extension_bound (hM : intermediate_field_polynomial_principle) (hc : IsCurveFunctionField L N.1) (hc' : IsCurveFunctionField L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : place_projection_condition N π)
    (hπ' : place_projection_condition N' π') (b : AbsoluteValueExtensionPoint L t) (hu : 0 < b.exists_adjoin_coeffs_of_valuation_cover N) (hu' : 0 < b.exists_adjoin_coeffs_of_valuation_cover N') :
    (π' b).rank_preserving_evaluation_bound N.1 = π b := by
  apply place_ext_of_ring_eq
  ext a
  simp only [Place_1.rank_preserving_evaluation_bound, ValuationSubring.mem_comap]
  rw [membership_iff_local_bounds hM hc' hπ' b hu', membership_iff_local_bounds hM hc hπ b hu, hcoe]

theorem bounded_interpolation_coordinate_bound (hC : Bou_101) (hc : IsCurveFunctionField L N.1) (hc' : IsCurveFunctionField L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : place_projection_condition N π)
    (hπ' : place_projection_condition N' π') (b : AbsoluteValueExtensionPoint L t) (hu : 0 < b.exists_adjoin_coeffs_of_valuation_cover N) (hu' : 0 < b.exists_adjoin_coeffs_of_valuation_cover N') :
    (((π' b).exists_integral_tuple_nonvanishing N.1 : ℕ) : ℝ) = b.exists_adjoin_coeffs_of_valuation_cover N / b.exists_adjoin_coeffs_of_valuation_cover N' := by
  have := hc
  have h_subset_130 := curve_residue_extension_bound hC.field_algebra_condition_4 hc hc' hcoe hπ hπ' b hu hu'
  have h1 := hπ'.2.2 b (algebraMap N.1 N'.1 (π b).exists_bounded_homogeneous_reduction)
  have h2 := hπ.2.2 b (π b).exists_bounded_homogeneous_reduction
  rw [hcoe] at h1
  rw [h1, Place_1.rec_101 _ hC.algebraic_extension_condition_3] at h2
  unfold Place_1.exists_integral_tuple_nonvanishing
  rw [h_subset_130]
  set z := (π' b).valuation_pow_degree_le_of_total_degree_le (algebraMap N.1 N'.1 (π b).exists_bounded_homogeneous_reduction)
  have hz : (z : ℝ) = b.exists_adjoin_coeffs_of_valuation_cover N / b.exists_adjoin_coeffs_of_valuation_cover N' := by
    rw [eq_div_iff hu'.ne', h2]
    simp
  have h_loc_8439 : (0 : ℤ) ≤ z := by
    have : (0 : ℝ) ≤ z := by rw [hz]; positivity
    exact_mod_cast this
  rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg h_loc_8439]

end bounded_lattice_pairs_of_mem

theorem extend_coordinate_data_tower (hC : Bou_101) (hu : ∀ (M : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), 0 < b.exists_adjoin_coeffs_of_valuation_cover M)
    {N N' : IterateUpperBound L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1] [FiniteDimensional N.1 N'.1]
    (hc : IsCurveFunctionField L N.1) (hc' : IsCurveFunctionField L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a)
    (exists_weighted_homogeneous_monic_relation : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1)
    {π : AbsoluteValueExtensionPoint L t → Place_1 L N.1} {π' : AbsoluteValueExtensionPoint L t → Place_1 L N'.1} (hπ : place_projection_condition N π)
    (hπ' : place_projection_condition N' π') {σ : Place_1 L N.1 → AbsoluteValueExtensionPoint L t} {σ' : Place_1 L N'.1 → AbsoluteValueExtensionPoint L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : AbsoluteValueExtensionPoint L t → ℝ} (hfac : matrix_factorization_condition N φ)
    (hfin : place_function_condition_1 N φ) : extend_coordinate_data N' σ' φ = extend_coordinate_data N σ φ := by
  classical
  have := hc
  have := hc'
  have := N.2
  obtain ⟨T, hT⟩ := exists_local_integral_chart hπ hσ hfin
  choose S hS hsum using fun P : Place_1 L N.1 => hC.finite_coefficient_condition L N.1 N'.1 P
  have h_subset_130 : ∀ b, (π' b).rank_preserving_evaluation_bound N.1 = π b := fun b =>
    curve_residue_extension_bound hC.field_algebra_condition_4 hc hc' hcoe hπ hπ' b (hu N b) (hu N' b)
  have h_loc_19963 : ∀ Q, AbsoluteValueExtensionPoint.SamePowerClasses N (σ' Q) (σ (Q.rank_preserving_evaluation_bound N.1)) := fun Q => by
    apply (hπ.2.1 _ _).mp
    rw [← h_subset_130, hσ', hσ]
  have h_loc_5629 : ∀ Q, φ (σ' Q) / ((σ' Q).exists_adjoin_coeffs_of_valuation_cover N' * finrank L⟮t⟯ N'.1) =
      φ (σ (Q.rank_preserving_evaluation_bound N.1)) / ((σ (Q.rank_preserving_evaluation_bound N.1)).exists_adjoin_coeffs_of_valuation_cover N * finrank L⟮t⟯ N'.1) * Q.exists_integral_tuple_nonvanishing N.1 := by
    intro Q
    have hr := bounded_interpolation_coordinate_bound hC hc hc' hcoe hπ hπ' (σ' Q) (hu N _) (hu N' _)
    rw [hσ'] at hr
    rw [hr, hfac _ _ (h_loc_19963 Q), coordinate_dichotomy_congr (h_loc_19963 Q)]
    have h1 := (hu N (σ (Q.rank_preserving_evaluation_bound N.1))).ne'
    have h2 := (hu N' (σ' Q)).ne'
    have h3 : (finrank L⟮t⟯ N'.1 : ℝ) ≠ 0 := by
      rw [exists_weighted_homogeneous_monic_relation]
      have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
      have : 0 < finrank N.1 N'.1 := finrank_pos
      positivity
    field_simp
  have hdisj : (T : Set (Place_1 L N.1)).PairwiseDisjoint S := by
    intro P _ P' _ eva_108
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ hQ'
    exact eva_108 (((hS P Q).mpr hQ).symm.trans ((hS P' Q).mpr hQ'))
  have hsupp : ∀ Q ∉ T.biUnion S, φ (σ' Q) = 0 := by
    intro Q hQ
    rw [hfac _ _ (h_loc_19963 Q)]
    apply hT
    intro hP
    exact hQ (Finset.mem_biUnion.mpr ⟨_, hP, (hS _ Q).mp rfl⟩)
  rw [weighted_place_sum_1 _ hsupp, weighted_place_sum_1 _ hT, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hQ : ∀ Q ∈ S P, Q.rank_preserving_evaluation_bound N.1 = P := fun Q hQ => (hS P Q).mpr hQ
  rw [Finset.sum_congr rfl fun Q hQ' => by rw [h_loc_5629 Q, hQ Q hQ'], ← Finset.mul_sum]
  have hs : (∑ Q ∈ S P, (Q.exists_integral_tuple_nonvanishing N.1 : ℝ)) = finrank N.1 N'.1 := by exact_mod_cast hsum P
  rw [hs, exists_weighted_homogeneous_monic_relation]
  have h1 := (hu N (σ P)).ne'
  have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
  have : 0 < finrank N.1 N'.1 := finrank_pos
  field_simp

theorem exists_place_projection (hC : Bou_101) (hu : ∀ (M : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), 0 < b.exists_adjoin_coeffs_of_valuation_cover M)
    {N N' : IterateUpperBound L t} (hle : N.1 ≤ N'.1) (hc : IsCurveFunctionField L N.1) (hc' : IsCurveFunctionField L N'.1)
    {π : AbsoluteValueExtensionPoint L t → Place_1 L N.1} {π' : AbsoluteValueExtensionPoint L t → Place_1 L N'.1} (hπ : place_projection_condition N π)
    (hπ' : place_projection_condition N' π') {σ : Place_1 L N.1 → AbsoluteValueExtensionPoint L t} {σ' : Place_1 L N'.1 → AbsoluteValueExtensionPoint L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : AbsoluteValueExtensionPoint L t → ℝ} (hfac : matrix_factorization_condition N φ)
    (hfin : place_function_condition_1 N φ) : extend_coordinate_data N' σ' φ = extend_coordinate_data N σ φ := by
  have := N.2
  have := N'.2
  let _ : Algebra N.1 N'.1 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower L⟮t⟯ N.1 N'.1 :=
    IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hle).commutes x).symm
  have : IsScalarTower L N.1 N'.1 := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : FiniteDimensional N.1 N'.1 := FiniteDimensional.right L⟮t⟯ N.1 N'.1
  have hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a := fun a => rfl
  have : Module.Free L⟮t⟯ N.1 := Module.Free.of_divisionRing _ _
  have : Module.Free N.1 N'.1 := Module.Free.of_divisionRing _ _
  have exists_weighted_homogeneous_monic_relation : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1 := by
    rw [← finrank_mul_finrank L⟮t⟯ N.1 N'.1, Nat.cast_mul]
  exact extend_coordinate_data_tower hC hu hc hc' hcoe exists_weighted_homogeneous_monic_relation hπ hπ' hσ hσ' hfac hfin

end ExtendedValuation

open ExtendedValuation in
theorem coordinate_extension_property : valuation_scaling_condition := by
  intro hC _ hR hU hF hO L Ω _ _ _ t hb
  classical
  have hu : ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), 0 < b.exists_adjoin_coeffs_of_valuation_cover N := fun N b => (hU L Ω t hb N b).1
  choose hme_108 π hπ using hR L Ω t hb
  let σ : ∀ N : IterateUpperBound L t, Place_1 L N.1 → AbsoluteValueExtensionPoint L t := fun N => Function.surjInv (hπ N).1
  have hσ : ∀ N P, π N (σ N P) = P := fun N => Function.surjInv_eq (hπ N).1
  have h_loc_14836 : ∀ φ, Isn_100 φ → ∀ N, place_function_condition_1 N φ := fun φ hφ N =>
    hF L Ω t hb N (fun b => φ b = 0) hφ.2
  have hcmp : ∀ (N₁ N₂ : IterateUpperBound L t) (φ : AbsoluteValueExtensionPoint L t → ℝ), matrix_factorization_condition N₁ φ → matrix_factorization_condition N₂ φ →
      place_function_condition_1 N₁ φ → place_function_condition_1 N₂ φ → extend_coordinate_data N₁ (σ N₁) φ = extend_coordinate_data N₂ (σ N₂) φ := by
    intro N₁ N₂ φ h₁ h₂ f₁ f₂
    have := N₁.2
    have := N₂.2
    let N₃ : IterateUpperBound L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
    rw [← exists_place_projection hC hu (N := N₁) (N' := N₃) le_sup_left (hme_108 N₁) (hme_108 N₃) (hπ N₁) (hπ N₃)
        (hσ N₁) (hσ N₃) h₁ f₁,
      exists_place_projection hC hu (N := N₂) (N' := N₃) le_sup_right (hme_108 N₂) (hme_108 N₃) (hπ N₂) (hπ N₃)
        (hσ N₂) (hσ N₃) h₂ f₂]
  let I : (AbsoluteValueExtensionPoint L t → ℝ) → ℝ := fun φ =>
    if h : ∃ N, matrix_factorization_condition N φ then extend_coordinate_data h.choose (σ h.choose) φ else 0
  have hI : ∀ N φ, matrix_factorization_condition N φ → (∀ N', place_function_condition_1 N' φ) → I φ = extend_coordinate_data N (σ N) φ := by
    intro N φ hN hfin
    have h : ∃ N, matrix_factorization_condition N φ := ⟨N, hN⟩
    simp only [I, dite_eq_left h]
    exact hcmp _ _ _ h.choose_spec hN (hfin _) (hfin _)
  have h_loc_21451 : PositivePlaceFunctional I := by
    refine ⟨fun φ ψ hφ hψ => ?_, fun c φ hφ => ?_, fun φ hφ h0 => ?_, fun N b => ?_⟩
    · obtain ⟨N₁, h₁⟩ := hφ.1
      obtain ⟨N₂, h₂⟩ := hψ.1
      have := N₁.2
      have := N₂.2
      let N₃ : IterateUpperBound L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      have h₁' : matrix_factorization_condition N₃ φ := matrix_factorization_condition.mono (N := N₁) le_sup_left h₁
      have h₂' : matrix_factorization_condition N₃ ψ := matrix_factorization_condition.mono (N := N₂) le_sup_right h₂
      rw [hI N₃ (φ + ψ) (fun b b' hs => by simp only [Pi.add_apply, h₁' b b' hs, h₂' b b' hs])
          fun M => (h_loc_14836 φ hφ M).add (h_loc_14836 ψ hψ M),
        hI N₃ φ h₁' (h_loc_14836 φ hφ), hI N₃ ψ h₂' (h_loc_14836 ψ hψ),
        extend_coordinate_data_add (hπ N₃) (hσ N₃) (h_loc_14836 φ hφ N₃) (h_loc_14836 ψ hψ N₃)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N (c • φ) (fun b b' hs => by simp only [Pi.smul_apply, hN b b' hs])
          fun M => (h_loc_14836 φ hφ M).smul c,
        hI N φ hN (h_loc_14836 φ hφ), extend_coordinate_data_smul (hπ N) (hσ N) c (h_loc_14836 φ hφ N)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N φ hN (h_loc_14836 φ hφ)]
      exact finsum_nonneg fun P => div_nonneg (h0 _) (mul_nonneg (hu N _).le (Nat.cast_nonneg _))
    · let χ : AbsoluteValueExtensionPoint L t → ℝ := fun b' => if AbsoluteValueExtensionPoint.SamePowerClasses N b b' then b.exists_adjoin_coeffs_of_valuation_cover N else 0
      show I χ = _
      have hfac : matrix_factorization_condition N χ := by
        intro b' b'' hs
        by_cases h : AbsoluteValueExtensionPoint.SamePowerClasses N b b'
        · simp only [χ, ite_eq_left h, ite_eq_left (same_power_classes_trans h hs)]
        · have h' : ¬AbsoluteValueExtensionPoint.SamePowerClasses N b b'' := fun h' => h (same_power_classes_trans h' (same_power_classes_symm hs))
          simp only [χ, ite_eq_right h, ite_eq_right h']
      have h_gt_6 : Isn_100 χ := by
        refine ⟨⟨N, hfac⟩, ?_⟩
        obtain ⟨a, ha, h⟩ := hO L Ω t hb N b
        exact ⟨a, ha, fun b' hb' => ite_eq_right (h b' hb')⟩
      have hT : ∀ P ∉ ({π N b} : Finset (Place_1 L N.1)), χ (σ N P) = 0 := by
        intro P hP
        have hs : ¬AbsoluteValueExtensionPoint.SamePowerClasses N b (σ N P) := fun hs =>
          hP (Finset.mem_singleton.mpr ((hσ N P).symm.trans (((hπ N).2.1 _ _).mpr hs).symm))
        simp only [χ, ite_eq_right hs]
      have hs : AbsoluteValueExtensionPoint.SamePowerClasses N b (σ N (π N b)) := ((hπ N).2.1 _ _).mp (hσ N _).symm
      rw [hI N χ hfac (h_loc_14836 χ h_gt_6), weighted_place_sum_1 _ hT, Finset.sum_singleton]
      simp only [χ, ite_eq_left hs]
      rw [← coordinate_dichotomy_congr hs]
      have := N.2
      have h1 := (hu N b).ne'
      have h2 : (finrank L⟮t⟯ N.1 : ℝ) ≠ 0 := by
        have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
        positivity
      field_simp
  unfold mul_volume_ball_le_lintegral_of_circle_average
  exact Classical.epsilon_spec ⟨I, h_loc_21451⟩

end w_arith.IntermediateFieldIndependence_2
