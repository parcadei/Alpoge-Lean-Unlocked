module
public import P.TangentMinorCrossIdentity_M43764
public import P.ExistsMultiplierLiftingPolynomial_M94053
public import P.ExistsHomogeneousSubstitution_M91990

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial IntermediateField w_arith.tower_pairing_criterion w_arith.V

namespace number_field_absolute_value_estimate_1

section Point
variable {k F : Type} [Field k] [Field F] (z : FieldValuedPoint k F)

theorem val_eq_hom (u : z.A) : z.val u = z.φ u := by
  simp [FieldValuedPoint.val]

theorem map_polynomial_at_point_subtype (B : z.A[X]) : map_polynomial_at_point z (B.map z.A.subtype) = B.map z.φ := by
  ext j
  simp only [map_polynomial_at_point, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map]
  split_ifs with h
  · exact val_eq_hom z _
  · have h0 : B.coeff j = 0 := Subtype.val_injective (by simpa using h)
    rw [h0, map_zero]

theorem annihilator_le_of_evaluation (T : z.A[X][X]) : spec z (T.map (mapRingHom z.A.subtype)) = T.map (mapRingHom z.φ) := by
  ext1 j
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map,
    coe_mapRingHom]
  split_ifs with h
  · exact map_polynomial_at_point_subtype z _
  · have h0 : T.coeff j = 0 := map_injective _ Subtype.val_injective (by simpa using h)
    rw [h0, Polynomial.map_zero]

theorem nat_degree_spec_le (G : k[X][X]) : (spec z G).natDegree ≤ G.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)

variable {z} {S : Finset k} (hS : ∀ s ∈ S, s ≠ 0) (hA : ∀ s ∈ S, s ∈ z.A) (hinv : ∀ s ∈ S, s⁻¹ ∈ z.A)

include hA in
theorem exists_bivariate_lift_of_coeff_mem_range [DecidableEq k] {T : k[X][X]} (hT : polynomial_specialization_obstruction.complex_coeff_set T ⊆ S) :
    ∃ T' : z.A[X][X], T'.map (mapRingHom z.A.subtype) = T :=
  polynomial_specialization_obstruction.exists_bivariate_lift_of_coeff_mem_range _ T fun j i => by
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · exact ⟨⟨_, hA _ (hT (polynomial_specialization_obstruction.coeff_mem_complex_coeff_set h0))⟩, rfl⟩

include hA in
theorem exists_common_number_field [DecidableEq k] {p : k[X]} (hp : polynomial_specialization_obstruction.complex_coeff_set (C p) ⊆ S) :
    ∃ p' : z.A[X], p'.map z.A.subtype = p := by
  obtain ⟨T, hT⟩ := exists_bivariate_lift_of_coeff_mem_range hA hp
  refine ⟨T.coeff 0, ?_⟩
  have := congrArg (fun T => T.coeff 0) hT
  simpa [coeff_map] using this

include hS hinv in
theorem map_pair_ne_zero {u : z.A} (hu : (u : k) ∈ S) : z.φ u ≠ 0 := by
  have h1 : u * ⟨_, hinv _ hu⟩ = 1 := Subtype.ext (by simpa using mul_inv_cancel₀ (hS _ hu))
  intro h0
  have := congrArg z.φ h1
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

include hS hinv in
theorem specialize_leading_coeff_ne_zero [DecidableEq k] {p : k[X]} {p' : z.A[X]} (h : p'.map z.A.subtype = p) (hp : p ≠ 0)
    (hsub : polynomial_specialization_obstruction.complex_coeff_set (C p) ⊆ S) : z.φ p'.leadingCoeff ≠ 0 := by
  apply map_pair_ne_zero hS hinv
  have hl : (p'.leadingCoeff : k) = p.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  have hmem := polynomial_specialization_obstruction.coeff_mem_complex_coeff_set (P := C p) (j := 0) (i := p.natDegree)
    (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
  rw [coeff_C_zero] at hmem
  exact hsub hmem

include hS hinv in
theorem specialized_leading_coeff_ne_zero [DecidableEq k] {T : k[X][X]} {T' : z.A[X][X]}
    (h : T'.map (mapRingHom z.A.subtype) = T) (hT : T ≠ 0) (hsub : polynomial_specialization_obstruction.complex_coeff_set T ⊆ S) :
    z.φ T'.leadingCoeff.leadingCoeff ≠ 0 := by
  apply map_pair_ne_zero hS hinv
  have hl : (T'.leadingCoeff.leadingCoeff : k) = T.leadingCoeff.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective (map_injective _ Subtype.val_injective), coe_mapRingHom,
      leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  exact hsub (polynomial_specialization_obstruction.coeff_mem_complex_coeff_set (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hT)))

end Point

theorem map_ne_zero_of_leading_coeff {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) {p : R[X]}
    (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := fun h0 => h (by rw [leadingCoeff, ← coeff_map, h0, coeff_zero])

theorem mem_and_inv_mem_of_coordinate_condition {k F : Type} [Field k] [Field F] [DecidableEq k] {z : FieldValuedPoint k F} {S : Finset k}
    (h : point_preserves_bounded_nonvanishing z (S ∪ S.image (·⁻¹))) : (∀ s ∈ S, s ∈ z.A) ∧ ∀ s ∈ S, s⁻¹ ∈ z.A :=
  ⟨fun s hs => h.1 s (Finset.mem_union_left _ hs),
    fun _ hs => h.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩

theorem exists_upper_triangular_factor {k : Type} [Field k] (G : k[X][X]) (hpos : 0 < G.natDegree)
    (hirr : ¬ Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))) :
    ∃ (A B : k[X][X]) (d : k[X]), d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * G := by
  set ψ := algebraMap k[X] (FractionRing k[X]) with hψ
  have hinj : Function.Injective ψ := IsFractionRing.injective _ _
  have hS : ∀ s : FractionRing k[X], ∃ m ∈ nonZeroDivisors k[X], ψ m * s ∈ Set.range ψ := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors k[X]) s
    exact ⟨b, b.2, a, by rw [mul_comm]; exact hab.symm⟩
  have exists_weighted_homogeneous_monic_relation : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hunit : ¬ IsUnit (G.map ψ) := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at exists_weighted_homogeneous_monic_relation; omega
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, G.map ψ = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hunit
  have hP0 : G.map ψ ≠ 0 := fun h => by rw [h, natDegree_zero] at exists_weighted_homogeneous_monic_relation; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, zero_mul])
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, mul_zero])
  obtain ⟨α, hα, hA⟩ := number_field_polynomial_degree_bound_1.exists_multiplier_lifting_polynomial _ _ hS a
  obtain ⟨β, hβ, hB⟩ := number_field_polynomial_degree_bound_1.exists_multiplier_lifting_polynomial _ _ hS b
  obtain ⟨A, hA⟩ := (mem_lifts _).1 hA
  obtain ⟨B, hB⟩ := (mem_lifts _).1 hB
  have h_loc_5107 : A.natDegree = a.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj A, hA,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hα))]
  have h_loc_9944 : B.natDegree = b.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj B, hB,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hβ))]
  refine ⟨A, B, α * β, mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ),
    h_loc_5107 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha0 ha),
    h_loc_9944 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit analytic_polynomial_condition_of_special_linear hb), ?_⟩
  apply map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, hA, hB, Polynomial.map_C, hab, map_mul, C_mul]
  ring

open polynomial_specialization_obstruction in
theorem point_coordinate_extension {k : Type} [Field k] {G A B : k[X][X]} {d : k[X]} (hd : d ≠ 0) (hA : 0 < A.natDegree)
    (hB : 0 < B.natDegree) (hAB : A * B = C d * G) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K), IsCurveFunctionField F K →
        ¬ IntegralProjectiveFamily (spec z G) t y := by
  classical
  set S := complex_coeff_set A ∪ complex_coeff_set B ∪ complex_coeff_set (C d) ∪ complex_coeff_set G with h_arg_6805
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [h_arg_6805, Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h <;> exact ne_zero_of_mem_coeff_set h
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K _ _ t y _ hM => ?_⟩
  obtain ⟨h_loc_7099, hinv⟩ := mem_and_inv_mem_of_coordinate_condition hz
  have hsA : complex_coeff_set A ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  have hsB : complex_coeff_set B ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  have module_condition_of_valuation_and_aut : complex_coeff_set (C d) ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  have hsG : complex_coeff_set G ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  obtain ⟨A', hA'⟩ := exists_bivariate_lift_of_coeff_mem_range h_loc_7099 hsA
  obtain ⟨B', hB'⟩ := exists_bivariate_lift_of_coeff_mem_range h_loc_7099 hsB
  obtain ⟨d', hd'⟩ := exists_common_number_field h_loc_7099 module_condition_of_valuation_and_aut
  obtain ⟨G', hG'⟩ := exists_bivariate_lift_of_coeff_mem_range h_loc_7099 hsG
  have h_inj_10 : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ h_inj_10
  have local_valuation_transfer_of_variable_family : A' * B' = C d' * G' := hinj (by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, hA', hB', hd', hG', hAB])
  rw [← hG', annihilator_le_of_evaluation] at hM
  have h_le_1245 : A'.natDegree = A.natDegree := by rw [← hA', natDegree_map_eq_of_injective h_inj_10]
  have h_loc_15222 : B'.natDegree = B.natDegree := by rw [← hB', natDegree_map_eq_of_injective h_inj_10]
  exact number_field_polynomial_degree_bound_1.specialization_degree_of_leading_coeff_ne_zero z.φ local_valuation_transfer_of_variable_family (h_le_1245 ▸ hA) (h_loc_15222 ▸ hB)
    (specialize_leading_coeff_ne_zero hS hinv hd' hd module_condition_of_valuation_and_aut)
    (specialized_leading_coeff_ne_zero hS hinv hA' (ne_zero_of_natDegree_gt hA) hsA)
    (specialized_leading_coeff_ne_zero hS hinv hB' (ne_zero_of_natDegree_gt hB) hsB) t y hM

open polynomial_specialization_obstruction in
theorem point_coordinate_base_change {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}
    (hM : IntegralProjectiveFamily G t y) (hnc : ¬ IsCurveFunctionField k K) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : FieldValuedPoint k F), point_preserves_bounded_nonvanishing z Γ → ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), IsCurveFunctionField F K' →
        ¬ IntegralProjectiveFamily (spec z G) t' y' := by
  classical
  obtain ⟨x, h_loc_4679, h_loc_12352⟩ : ∃ x : K, IsAlgebraic k x ∧ ∀ c, algebraMap k K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, finite_dimensional_of_algebraic_subextension hM⟩, hcon⟩
  obtain ⟨μ, hμ0, h_ne_zero_379⟩ := h_loc_4679
  obtain ⟨P, b, analytic_polynomial_condition_of_special_linear, hPdeg, hPx⟩ := exists_reduced_fraction_representation hM x
  obtain ⟨E, Q, h_loc_1940, h_le_784⟩ := span_finrank_bound hM (H := exists_homogeneous_substitution μ P b μ.natDegree)
    (by rw [eval_homogeneous_substitution_3 μ P b le_rfl hPx, h_ne_zero_379, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply h_loc_12352 c
    have hb' := rational_eval_of_projective_valuation hM.transcendental analytic_polynomial_condition_of_special_linear
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := exists_nonzero_principal_minor analytic_polynomial_condition_of_special_linear hPb
  set S := complex_coeff_set P ∪ complex_coeff_set (C b) ∪ complex_coeff_set (C μ) ∪ complex_coeff_set (C E) ∪ complex_coeff_set Q ∪ complex_coeff_set G ∪
    {principal_minor_matrix P b j i b.natDegree} with h_arg_6805
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [h_arg_6805, Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (((((h | h) | h) | h) | h) | h) | h
    all_goals first
      | exact ne_zero_of_mem_coeff_set h
      | (subst h; exact hw)
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K' _ _ t' y' h_loc_11649 hM' => ?_⟩
  obtain ⟨h_loc_7099, hinv⟩ := mem_and_inv_mem_of_coordinate_condition hz
  have hsP : complex_coeff_set P ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  have qua_113 : complex_coeff_set (C b) ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  have hsμ : complex_coeff_set (C μ) ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  have h_le_329 : complex_coeff_set (C E) ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  have h_le_313 : complex_coeff_set Q ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  have hsG : complex_coeff_set G ⊆ S := fun s hs => by simp [h_arg_6805, hs]
  obtain ⟨P', hP'⟩ := exists_bivariate_lift_of_coeff_mem_range h_loc_7099 hsP
  obtain ⟨Q', hQ'⟩ := exists_bivariate_lift_of_coeff_mem_range h_loc_7099 h_le_313
  obtain ⟨G', hG'⟩ := exists_bivariate_lift_of_coeff_mem_range h_loc_7099 hsG
  obtain ⟨b', hb'⟩ := exists_common_number_field h_loc_7099 qua_113
  obtain ⟨μ', hμ'⟩ := exists_common_number_field h_loc_7099 hsμ
  obtain ⟨E', hle_121⟩ := exists_common_number_field h_loc_7099 h_le_329
  have h_inj_10 : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ h_inj_10
  have local_valuation_transfer_of_variable_family : C E' * exists_homogeneous_substitution μ' P' b' μ.natDegree = G' * Q' := by
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_homogeneous_substitution, coe_mapRingHom, hle_121, hμ', hP', hb', hG', hQ',
      h_le_784]
  rw [← hG', annihilator_le_of_evaluation] at hM'
  have h_loc_15811 := map_ne_zero_of_leading_coeff _ (specialize_leading_coeff_ne_zero hS hinv hle_121 h_loc_1940 h_le_329)
  have h_loc_4172 := map_ne_zero_of_leading_coeff _ (specialize_leading_coeff_ne_zero hS hinv hb' analytic_polynomial_condition_of_special_linear qua_113)
  have h_loc_4822 := map_ne_zero_of_leading_coeff _ (specialize_leading_coeff_ne_zero hS hinv hμ' hμ0 hsμ)
  have h_loc_83 := map_ne_zero_of_leading_coeff _
    (specialized_leading_coeff_ne_zero hS hinv hG' (ne_zero_of_natDegree_gt hM.natDegree_pos) hsG)
  have h_le_8386 : (G'.map (mapRingHom z.φ)).natDegree = G.natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ h_loc_83, ← hG',
      natDegree_map_eq_of_injective (by rw [coe_mapRingHom]; exact h_inj_10)]
  have h_loc_16191 : C (E'.map z.φ) * exists_homogeneous_substitution (μ'.map z.φ) (P'.map (mapRingHom z.φ)) (b'.map z.φ) μ.natDegree =
      G'.map (mapRingHom z.φ) * Q'.map (mapRingHom z.φ) := by
    have := congrArg (Polynomial.map (mapRingHom z.φ)) local_valuation_transfer_of_variable_family
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, map_homogeneous_substitution, coe_mapRingHom] at this
  have exi_115 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') h_loc_16191
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at exi_115
  have hbt := rational_eval_of_projective_valuation hM'.transcendental h_loc_4172
  set x' := (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map z.φ)
  have hx' : (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map z.φ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have h_le_417 : (μ'.map z.φ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective Subtype.val_injective])
  rw [eval_homogeneous_substitution_3 _ _ _ h_le_417 hx'] at exi_115
  have scaled_root_bound : aeval x' (μ'.map z.φ) = 0 := by
    rcases mul_eq_zero.mp exi_115 with h | h
    · exact absurd h (rational_eval_of_projective_valuation hM'.transcendental h_loc_15811)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := h_loc_11649.2 x' ⟨μ'.map z.φ, h_loc_4822, scaled_root_bound⟩
  have house_zero_2 : P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ) = 0 := by
    apply eq_zero_of_eval_zero_of_degree_lt hM'
    · calc (P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ)).natDegree
          ≤ max (P'.map (mapRingHom z.φ)).natDegree (C (C c * b'.map z.φ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom z.φ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective h_inj_10]
        _ < G.natDegree := hPdeg
        _ = (G'.map (mapRingHom z.φ)).natDegree := h_le_8386.symm
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  have hmem : ((principal_minor_matrix P' b' j i b.natDegree : z.A) : k) ∈ S := by
    rw [show ((principal_minor_matrix P' b' j i b.natDegree : z.A) : k) = z.A.subtype (principal_minor_matrix P' b' j i b.natDegree) from rfl,
      ← principal_minor_matrix_map, hP', hb']
    simp [h_arg_6805]
  apply map_pair_ne_zero hS hinv hmem
  rw [← principal_minor_matrix_map, sub_eq_zero.mp house_zero_2, principal_minor_scalar_multiple_eq_zero]

end number_field_absolute_value_estimate_1

open number_field_absolute_value_estimate_1 in
theorem number_field_abs_estimate_2 : number_field_absolute_value_estimate_1 := by
  intro _ k _ _ G
  by_cases hc : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IsCurveFunctionField k K ∧ IntegralProjectiveFamily G t y
  · exact Or.inl hc
  refine Or.inr ?_
  rcases Nat.eq_zero_or_pos G.natDegree with h0 | hpos
  · refine ⟨∅, fun F _ _ z _ K _ _ t y _ hM => ?_⟩
    have := nat_degree_spec_le z G
    have := hM.natDegree_pos
    omega
  by_cases hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))
  · obtain ⟨K, _, _, t, y, hM⟩ := number_field_polynomial_degree_bound_1.integral_projective_family_universal G hpos hirr
    exact point_coordinate_base_change hM fun hC => hc ⟨K, _, _, t, y, hC, hM⟩
  · obtain ⟨A, B, d, hd, hA, hB, hAB⟩ := exists_upper_triangular_factor G hpos hirr
    exact point_coordinate_extension hd hA hB hAB

end Corollaries_1.Curves_1
