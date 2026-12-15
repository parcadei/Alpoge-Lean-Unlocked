import P.CommuteOrBoundedCommonMultiple_M03498
import P.ContainsSpecialLinear_M70313

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace intermediate_polynomial_elimination_holds

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {ρ : ℕ}

theorem repr_eq_zero_of_mem_span_lt (e : Basis (Fin ρ) K W) {i j : Fin ρ} {z : W}
    (hz : z ∈ Submodule.span K (e '' {k | k < i})) (hj : i ≤ j) : e.repr z j = 0 := by
  rw [e.mem_span_image] at hz
  by_contra h
  exact absurd (hz (Finsupp.mem_support_iff.mpr h)) (not_lt.mpr hj)

theorem leading_coordinate_iff_repr (e : Basis (Fin ρ) K W) (S : Set W) (i : Fin ρ) (a : K) :
    (∃ z ∈ Submodule.span K (e '' {k | k < i}), a • e i + z ∈ S) ↔
      ∃ w ∈ S, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = a := by
  constructor
  · rintro ⟨z, hz, hw⟩
    refine ⟨_, hw, fun j hj => ?_, ?_⟩
    · simp [repr_eq_zero_of_mem_span_lt e hz hj.le, hj.ne]
    · simp [repr_eq_zero_of_mem_span_lt e hz le_rfl]
  · rintro ⟨w, hw, height_linear_forms_le, hi⟩
    refine ⟨w - a • e i, ?_, by simpa using hw⟩
    rw [e.mem_span_image]
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
    simp only [Set.mem_ofPred_eq]
    by_contra hji
    rcases (not_lt.mp hji).lt_or_eq with h | h
    · exact hj (by simp [height_linear_forms_le j h, h.ne])
    · subst h
      exact hj (by simp [hi])

end intermediate_polynomial_elimination_holds

theorem intermediate_polynomial_elimination_holds : intermediate_polynomial_elimination := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ ρ G e o M h_arg_14583
  have := hx.closed
  have hA : ∀ i : Fin ρ, {j | index_precedes o j i} = {j | j < i} := fun i => Set.ext fun j => h_arg_14583 j i
  have key : ∀ (V : ValuationSubring K) i a,
      (∃ z ∈ Submodule.span K (e '' {j | index_precedes o j i}), a • e i + z ∈ pow_mul_mem_of_span_mul_le V 1 (G : Set W)) ↔
        polynomial_variable_condition_1 G e V i a := by
    intro V i a
    rw [hA i]
    refine (intermediate_polynomial_elimination_holds.leading_coordinate_iff_repr e (pow_mul_mem_of_span_mul_le V 1 (G : Set W)) i a).trans ?_
    simp only [polynomial_variable_condition_1, mem_iff_mem_homogeneous_span, SetLike.mem_coe]
  have h_loc_21941 : ∀ i, e i ∉ Submodule.span K (e '' {j | index_precedes o j i}) := by
    intro i h
    rw [hA i, e.mem_span_image, e.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero] at h
    exact lt_irrefl i (h (Finset.mem_singleton_self i))
  have h_iff_6 : ProjectiveKobayashiChain L Ω o G e M ↔
      ∀ V, Over L Ω V → ∀ i a, polynomial_variable_condition_1 G e V i a ↔ V.valuation a ≤ hom_100 (M i) V := by
    constructor
    · intro h V hV i a
      rw [← key]
      exact (h i).2 V hV a
    · intro h i
      exact ⟨h_loc_21941 i, fun V hV a => (key V i a).trans (h V hV i a)⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [h_iff_6]
    constructor
    · rintro ⟨hab, hle⟩ V hV i a
      obtain ⟨u, hu⟩ := exists_witt_coefficients_of_support_bound (M i) V
      have hu0 := general_position_ne_zero hu
      have wed_100 := general_position_iff.mp hu
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr hu0
      constructor
      · intro ha
        have h1 := (V.valuation_le_one_iff _).mpr (hle V hV i u a hu ha)
        calc V.valuation a = V.valuation (a / u) * V.valuation u := by
              rw [← map_mul, div_mul_cancel₀ a hu0]
          _ ≤ 1 * V.valuation u := mul_le_mul_left h1 _
          _ = hom_100 (M i) V := by rw [one_mul, wed_100]
      · intro ha
        rw [← wed_100] at ha
        have h1 : V.valuation (a / u) ≤ 1 := by
          rw [map_div₀, div_eq_mul_inv]
          calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left ha _
            _ = 1 := mul_inv_cancel₀ hvu
        obtain ⟨w, hw, height_linear_forms_le, hi⟩ := hab V hV i u hu
        refine ⟨(a / u) • w, mem_iff_mem_homogeneous_span.mpr (smul_mem_series_bound _ (by simpa using h1) (mem_iff_mem_homogeneous_span.mp hw)),
          fun j hj => by simp [height_linear_forms_le j hj], ?_⟩
        simp [hi, div_mul_cancel₀ a hu0]
    · intro h
      refine ⟨fun V hV i u hu => (h V hV i u).mpr (general_position_iff.mp hu).le,
        fun V hV i u u' hu hu' => ?_⟩
      have h1 := (h V hV i u').mp hu'
      rw [← general_position_iff.mp hu] at h1
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr (general_position_ne_zero hu)
      rw [← V.valuation_le_one_iff, map_div₀, div_eq_mul_inv]
      calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left h1 _
        _ = 1 := mul_inv_cancel₀ hvu
  · have szp_100 : ∀ i, e i ∈ Submodule.span K (G : Set W) := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        obtain ⟨u, hu0, hu⟩ := exists_valuation_realizer (M i) (⊤ : ValuationSubring K)
        obtain ⟨z, hz, hw⟩ := ((h i).2 ⊤ over_top u).mpr hu.le
        have h_loc_9730 : z ∈ Submodule.span K (G : Set W) := by
          refine Submodule.span_le.mpr ?_ hz
          rintro _ ⟨j, hj, rfl⟩
          exact ih j ((h_arg_14583 j i).mp hj)
        have h2 : u • e i ∈ Submodule.span K (G : Set W) := by
          simpa using Submodule.sub_mem _ (mem_span_of_valuation_tests hw) h_loc_9730
        exact (Submodule.smul_mem_iff _ hu0).mp h2
    rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact szp_100 i

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
