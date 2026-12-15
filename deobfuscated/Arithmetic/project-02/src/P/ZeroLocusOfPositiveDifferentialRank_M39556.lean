module
public import P.DifferentialExpression_M29544
public import P.ExistsChartForParameterFiber_M04861
public import P.OneMatrixAction_M60378
public import P.SumSmulDerivationApply_M94372
public import P.NumberFieldPolynomialValuation_M38301
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial

namespace is_intermediate_number_field_1

theorem zero_locus_of_positive_differential_rank {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hξ : ∃ l, ξ l ∉ Set.range (algebraMap E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with h_arg_6165
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have h_loc_1568 : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases exists_ad_nilpotent_eigenvector_of_row_pairings : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings
    obtain ⟨l, hl⟩ := hξ
    have h : ξ l = algebraMap E K (x l) := by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    exact hl ⟨x l, h.symm⟩
  · push_neg at exists_ad_nilpotent_eigenvector_of_row_pairings
    choose! p hp0 hpne using exists_ad_nilpotent_eigenvector_of_row_pairings
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := h_loc_1568.le hq'
    have tan_101 : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at tan_101
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) tan_101

variable (S : SmoothHomogeneousPresentation)

theorem infinite_of_point_derivation_ne_zero {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.FieldValuedPoint L) (D : Derivation S.E L L) (hD : S.point_derivation_coordinate D δ ≠ 0) : (S.binary_witt_polynomials δ).Infinite := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, β, hβ, h_loc_7221⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous (δ : S.ω.FieldValuedPoint L)
  have h_loc_21805 : ∀ a, S.point_derivation_coordinate D δ a = S.ω.value_1 a o β D := fun a =>
    S.G.sum_assignment_terms S.homogeneous a _ h_loc_7221 hβ
  have hnc : ∃ l, β l ∉ Set.range (algebraMap S.E L) := by
    by_contra h
    push_neg at h
    apply hD
    funext a
    rw [h_loc_21805 a, Pi.zero_apply]
    simp only [HomogeneousCoefficientSystem.value_1]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨c, hc⟩ := h l
    rw [← hc, Derivation.map_algebraMap, mul_zero]
  have int_109 := zero_locus_of_positive_differential_rank (E := S.E) hnc
  set Z := zeroLocus S.E (RingHom.ker (aeval β : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L)) with h_arg_7554
  have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval β q = 0 → aeval x q = 0 :=
    fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
  have hex : ∀ x ∈ Z, ∃ p : S.G.FieldValuedPoint S.E, p.BaseChangeCompatibility x ∧ p ∈ S.binary_witt_polynomials δ ∧ x o = 1 := by
    intro x hx
    have hxo : x o = 1 := by
      have := hmem x hx (X o - 1) (by simp [hβ.2.1])
      simpa [sub_eq_zero] using this
    obtain ⟨p, hp⟩ : ∃ p : S.G.FieldValuedPoint S.E, p.BaseChangeCompatibility x :=
      HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous (fun i => by
        have := hmem x hx (map (algebraMap S.k S.E) (S.ρ i)) (by
          rw [aeval_map_algebraMap]; exact hβ.2.2 i)
        simpa [aeval_map_algebraMap] using this) ⟨o, hβ.1, by rw [hxo]; exact one_ne_zero⟩
    exact ⟨p, hp, (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_7221 hp hβ.2.1 hxo).2 (hmem x hx), hxo⟩
  choose! pt exists_ad_nilpotent_eigenvector_of_row_pairings using hex
  refine Set.infinite_of_injOn_mapsTo (f := pt) (fun x hx y hy hxy => ?_) (fun x hx => (exists_ad_nilpotent_eigenvector_of_row_pairings x hx).2.1) int_109
  obtain ⟨hpx, -, hxo⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings x hx
  obtain ⟨hpy, -, hyo⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings y hy
  rw [hxy] at hpx
  obtain ⟨u, -, hu⟩ := hpx.exists_nonzero_smul_of_common_image hpy
  have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
  simpa [hu1] using hu.symm

theorem projective_chart_descent (descends_to_subfield : subfield_derivation_condition) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [CharZero K] (P : S.G.FieldValuedPoint K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hξ : S.ω.projective_chart_condition_1 o ξ) (h_loc_17812 : P.BaseChangeCompatibility ξ) (hK : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (C : IntermediateField S.E K) (h_loc_5262 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (homogeneous_pred : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.value_1 a o ξ v = 0) :
    ∃ (n : ℕ) (δ : S.G.FieldValuedPoint K), 0 < n ∧ (∀ (D' : Derivation S.E K K) i, ∑ a, lam i a • S.point_derivation_coordinate D' δ a = 0) ∧
      ∀ D : Derivation S.E K K, (∀ f ∈ C, D f = 0) → ∀ a, S.point_derivation_coordinate D δ a = n • S.ω.value_1 a o ξ D := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsScalarTower S.k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E K, IsScalarTower.algebraMap_apply S.E C K,
      ← IsScalarTower.algebraMap_apply S.k S.E C]
  have h_loc_21805 : ∀ (D' : Derivation S.E K K) a, S.point_derivation_coordinate D' P a = S.ω.value_1 a o ξ D' := fun D' a =>
    S.G.sum_assignment_terms S.homogeneous a _ h_loc_17812 hξ
  obtain ⟨n, h_arg_2955, h_arg_7500, hn, h_loc_25110, hψ⟩ := descends_to_subfield S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.closed S.E C K o ξ hξ hK h_loc_5262 p
    lam homogeneous_pred
  obtain ⟨ψ, h_loc_13337⟩ : ∃ ψ : S.G.FieldValuedPoint C, ψ.BaseChangeCompatibility h_arg_7500 :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous h_loc_25110.2.2 ⟨h_arg_2955, h_loc_25110.1, by rw [h_loc_25110.2.1]; exact one_ne_zero⟩
  have h_loc_17722 : ∀ (D' : Derivation S.E K K) a,
      S.point_derivation_coordinate D' (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        S.ω.value_1 a h_arg_2955 (fun l => algebraMap C K (h_arg_7500 l)) D' := fun D' a =>
    S.G.sum_assignment_terms S.homogeneous a _ (S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k C K) h_loc_13337)
      (subfield_derivation_condition.projective_chart_map (IsScalarTower.toAlgHom S.k C K) h_loc_25110)
  have h_loc_2632 : ∀ (D' : Derivation S.E K K) a,
      S.point_derivation_coordinate D' (n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        n • S.ω.value_1 a o ξ D' - S.ω.value_1 a h_arg_2955 (fun l => algebraMap C K (h_arg_7500 l)) D' := by
    intro D' a
    rw [← h_loc_21805, ← h_loc_17722]
    show S.G.gram_form_eq_quadratic_of_sum S.homogeneous a _ (n • P - _) = _
    rw [map_sub, map_nsmul]
    rfl
  refine ⟨n, n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ, hn, fun D' i => ?_,
    fun D hD a => ?_⟩
  · rw [Finset.sum_congr rfl fun a _ => by rw [h_loc_2632 D' a, smul_sub, smul_comm (lam i a) n],
      Finset.sum_sub_distrib, ← Finset.smul_sum, sub_eq_zero]
    obtain ⟨polynomial_scale_index, y_eq_b_and_c, h_loc_14410⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := C) hK
    obtain ⟨Dc, IsHypersurfacePresentation, v, h_loc_9617, hD⟩ := lie_subalgebra_valuation_condition.exists_derivations_of_transcendence_basis h_loc_14410 D'
    have h_loc_3150 : ∀ (z : Fin (S.r + 1) → K) o', ∑ a, lam i a • S.ω.value_1 a o' z D' =
        ∑ j, D' (algebraMap C K (y_eq_b_and_c j)) * ∑ a, lam i a • S.ω.value_1 a o' z (IsHypersurfacePresentation j) +
          ∑ a, lam i a • S.ω.value_1 a o' z v := by
      intro z o'
      have coefficient_linear_map_3 : ∀ a, S.ω.value_1 a o' z D' =
          ∑ j, D' (algebraMap C K (y_eq_b_and_c j)) * S.ω.value_1 a o' z (IsHypersurfacePresentation j) + S.ω.value_1 a o' z v := by
        intro a
        simp only [HomogeneousCoefficientSystem.value_1]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (S.ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [coefficient_linear_map_3, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have h_loc_13641 : ∑ a, lam i a • S.ω.value_1 a h_arg_2955 (fun l => algebraMap C K (h_arg_7500 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [HomogeneousCoefficientSystem.value_1, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [h_loc_3150, h_loc_3150, h_loc_13641, homogeneous_pred v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← lie_subalgebra_valuation_condition.scalar_tower_linear_forms S.ω lam h_arg_2955 h_arg_7500 (Dc j) (IsHypersurfacePresentation j) (h_loc_9617 j) i, hψ (IsHypersurfacePresentation j) (Dc j) (h_loc_9617 j) i,
      mul_smul_comm]
  · have h_ne_zero_999 : S.ω.value_1 a h_arg_2955 (fun l => algebraMap C K (h_arg_7500 l)) D = 0 := by
      simp only [HomogeneousCoefficientSystem.value_1]
      exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hD _ (h_arg_7500 l).2)
    rw [h_loc_2632, h_ne_zero_999, sub_zero]

end is_intermediate_number_field_1

open is_intermediate_number_field_1 core_hypothesis_2.fraction_generator_specialization_condition in
theorem intermediate_number_field_predicate_holds : is_intermediate_number_field_1 := by
  intro CK descends_to_subfield complex_transform_relation S K _ _ _ _ P hP D hD0 h_loc_21743
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.k K).injective
  obtain ⟨o, ξ, hξ, h_loc_17812, hK⟩ := hP
  have h_loc_21805 : ∀ (D' : Derivation S.E K K) a, S.point_derivation_coordinate D' P a = S.ω.value_1 a o ξ D' := fun D' a =>
    S.G.sum_assignment_terms S.homogeneous a _ h_loc_17812 hξ
  have hCK := CK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ hξ hK
  dsimp only at hCK
  obtain ⟨⟨m₁, e₁, hcon⟩, C, h_loc_16681, h_mem_1238⟩ := hCK
  have h_loc_20155 : derivation_coordinate_condition_1 (fun (D' : Derivation S.E K K) a => S.ω.value_1 a o ξ D') D := by
    have e : (fun (D' : Derivation S.E K K) a => S.ω.value_1 a o ξ D') = fun D' => S.point_derivation_coordinate D' P :=
      funext fun D' => funext fun a => (h_loc_21805 D' a).symm
    rw [e]
    exact h_loc_21743
  have h_loc_5262 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    have hfC : f ∈ C := h_mem_1238 f fun D' hD' => by
      obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (C := C) D' fun c => (h_loc_16681 D').1 hD' c c.2
      rw [← wed_100]
      exact hf v
    exact ⟨⟨f, hfC⟩, rfl⟩
  obtain ⟨m, p, e, lam, -, hlo_136, exists_det_difference_representation⟩ := S.exists_span_description_at_point P
  have h_loc_18134 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := exists_det_difference_representation S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have is_unit_of_matrix_base_change : ∀ (h_loc_24045 : Fin S.ω.g → S.E) (t : Fin S.ω.g → S.E), ∑ a, h_loc_24045 a * t a = 0 →
      ∑ a, h_loc_24045 a • algebraMap S.E K (t a) = 0 := fun h_loc_24045 t h => by
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
  have homogeneous_pred : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.value_1 a o ξ v = 0 := by
    intro v i
    have wed_100 : derivation_coordinate_condition_1 (fun (D' : Derivation S.E K K) a => S.ω.value_1 a o ξ D') (v.restrictScalars S.E) :=
      (h_loc_16681 _).2 fun f hf => v.map_algebraMap (⟨f, hf⟩ : C)
    have hw := (hcon _).1 ⟨_, wed_100, rfl⟩
    refine linear_relation_of_mem_span (lam i) _ (fun j => is_unit_of_matrix_base_change _ _ ?_) hw
    obtain ⟨IsRelativeDerivation_1, -, h_le_2821⟩ := (hcon _).2 (Submodule.subset_span ⟨j, rfl⟩)
    have h_loc_4284 : ∀ a, S.point_derivation_coordinate IsRelativeDerivation_1 P a = algebraMap S.E K (e₁ j a) := fun a => by
      rw [h_loc_21805]
      exact congrFun h_le_2821 a
    exact (h_loc_18134 _).2 ((hlo_136 (e₁ j)).1 ⟨IsRelativeDerivation_1, funext h_loc_4284⟩) i
  obtain ⟨n, δ, hn, h_arg_5692, h_le_2837⟩ := projective_chart_descent S descends_to_subfield P hξ h_loc_17812 hK C h_loc_5262 lam homogeneous_pred
  have h_loc_17145 : S.ThetaRelationEmbedding P δ := by
    intro h_loc_24045 h_lt_96 D'
    refine linear_relation_of_mem_span h_loc_24045 _ (fun j => is_unit_of_matrix_base_change _ _ ?_) ((exists_det_difference_representation K _).1 (h_arg_5692 D'))
    exact h_lt_96 (e j) ((hlo_136 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
  have eva_108 : S.point_derivation_coordinate D δ ≠ 0 := by
    intro h0
    apply hD0
    have hw0 : ∀ a, S.ω.value_1 a o ξ D = 0 := fun a => by
      have h := congrFun h0 a
      rw [h_le_2837 D ((h_loc_16681 D).1 h_loc_20155) a, Pi.zero_apply] at h
      exact (smul_eq_zero.1 h).resolve_left hn.ne'
    have h_ne_zero_246 := S.spanning K o ξ hξ (D.restrictScalars S.k) hw0
    refine Derivation.ext fun f => ?_
    have hf : f ∈ IntermediateField.adjoin S.E (Set.range ξ) := hK ▸ IntermediateField.mem_top
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact h_ne_zero_246 l)
      (isAlgebraic_algebraMap (⟨f, hf⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have hinf := infinite_of_point_derivation_ne_zero S δ D eva_108
  obtain ⟨c₀, hc₀⟩ := hinf.nonempty
  have hsub := complex_transform_relation S K K P δ ⟨o, ξ, hξ, h_loc_17812, hK⟩ h_loc_17145
  haveI : Infinite (S.binary_witt_polynomials δ) := hinf.to_subtype
  exact Infinite.of_injective (fun c : S.binary_witt_polynomials δ => (⟨c - c₀, hsub c c.2 c₀ hc₀⟩ : S.point_subgroup P))
    fun c c' h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))

end Corollaries_1.LogCotangent_1
