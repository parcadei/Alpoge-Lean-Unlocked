import Mathlib
import P.BoundedLatticePairs_M92253

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 root_coroot_compatibility ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates ScaledLaurentMonomialData GermExpressionBound has_normalized_inverse_data PeriodIsogenyData mem_and_fixed_by_compatible_automorphisms SublatticeShiftAndTailConditions graded_family_bound_2 point_set_condition bounded_root_coordinate_condition AdjointReductionConditions)

theorem eventual_valuation_and {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : eventual_valuation_property P) (hQ : eventual_valuation_property Q) :
    eventual_valuation_property fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem eventually_ring_hom_mono_2 {P Q : ∀ p, PadicComplexValuation p → Prop} (hP : EventuallyRingHom P) (h : ∀ p v, P p v → Q p v) : EventuallyRingHom Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem eventually_ring_hom_and_1 {P Q : ∀ p, PadicComplexValuation p → Prop} (hP : EventuallyRingHom P) (hQ : EventuallyRingHom Q) : EventuallyRingHom fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := eventual_valuation_and hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem weight_filtration_splitting_of_subfield {K K' : BoundedLieFiltration} (hle : K ≤ K') {V : ValuationSubring ℂ} {p : ℕ} (h : WeightFiltrationSplitting K' V p) : WeightFiltrationSplitting K V p :=
  fun a ha => h a (hle ha)

theorem finite_extension_and {P Q : ∀ p, PadicComplexValuation p → Prop} (hP : holds_after_finite_extension P) (hQ : holds_after_finite_extension Q) : holds_after_finite_extension fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, eventually_ring_hom_mono_2 (eventually_ring_hom_and_1 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact weight_filtration_splitting_of_subfield le_sup_left hs
  · exact weight_filtration_splitting_of_subfield le_sup_right hs

theorem finite_extension_of_imp {P Q R : ∀ p, PadicComplexValuation p → Prop} (hP : holds_after_finite_extension P) (hQ : EventuallyRingHom Q) (h : ∀ p v, P p v → Q p v → R p v) : holds_after_finite_extension R := by
  obtain ⟨K, hK, hP⟩ := hP
  exact ⟨K, hK, eventually_ring_hom_mono_2 (eventually_ring_hom_and_1 hP hQ) fun p v h' hs => h p v (h'.1 hs) h'.2⟩

theorem valuation_restriction_condition_holds_2 : polynomial_valuation_of_local_and_even_theta := by
  intro h_arg_6975 h_arg_7830 hRA h_arg_11563 h_arg_13307 h_arg_272 h_arg_6684 h_loc_8440 h_arg_2665 h_arg_12793 h_arg_1130 h_arg_9634
  intro S hS D c 𝔱 M T o m contains_special_linear_2 hM h3 hIs
  have abc_polynomial_bound : plane_map_condition (S.C D) c 𝔱 := h_arg_1130 D (S.C D) c 𝔱 ⟨S⟩ contains_special_linear_2
  obtain ⟨r, -, hr, hrM, h_loc_2886⟩ := h_arg_6684.2 _ (h_arg_9634 S hS D c 𝔱 M T o m contains_special_linear_2 hM h3 hIs) M hM
  have h_loc_14284 := h_arg_13307 D (S.C D) M T o m hM h3 hIs c 𝔱 r contains_special_linear_2 abc_polynomial_bound hr hrM h_loc_2886
  have h_loc_15807 := (h_loc_8440 D c 𝔱 contains_special_linear_2).1
  obtain ⟨x, hxc, hxQ⟩ := (h_arg_272 D (S.C D) M T o m hM h3 hIs).1 c h_loc_15807
  have h_loc_11712 : EventuallyRingHom fun p v => m.WittCoordinateLift v.V x := by
    obtain ⟨N, hN, h⟩ := (h_arg_6975 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have h_loc_24266 := h_arg_11563 D c 𝔱 3 contains_special_linear_2 (by norm_num)
  have h_loc_4856 := (h_arg_2665 D c 𝔱 contains_special_linear_2).1
  have hG := (h_arg_272 D (S.C D) M T o m hM h3 hIs).2
  have hL := h_arg_12793 D (S.C D) M T o m hM h3 hIs
  have period_coordinates_2 := hL.2.2 c 𝔱 contains_special_linear_2
  refine finite_extension_of_imp (finite_extension_and h_loc_14284 h_loc_24266)
    (eventually_ring_hom_and_1 hG (eventually_ring_hom_and_1 hL.2.1 (eventually_ring_hom_and_1 period_coordinates_2 h_loc_11712))) ?_
  rintro p v ⟨hb, ht⟩ ⟨hgd, exc_100, h_loc_12444, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ N j A hN hA
  obtain ⟨δ', prime_measure_eq_3⟩ := ht _ h_loc_4856
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := prime_measure_eq_3.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_arg_7830 T m v.V p hgd.1 x).1 exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨s, Φ, h_subset_119, -⟩ := hb δ x I τ prime_measure_eq_3 hxc hxQ hτ
  obtain ⟨A', hA', h_loc_24748, -⟩ := exc_100 N j hN
  have h_loc_18478 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst h_loc_18478
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A h_subset_119 h_loc_24748 (h_loc_12444 N j A δ hN hA prime_measure_eq_3)

end finite_scale_index.ValuationLinearAlgebra
