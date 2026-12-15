module
public import P.HomogeneousKernelPresentationCondition_M15964

@[expose] public section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open GradedFreeComplex

private lemma supported_on_variables_zero {ι B : Type*} [CommRing B] (J : Finset ι) :
    supported_on_variables J (0 : polynomial_algebra_2 ι B) := by
  simp [supported_on_variables]

private lemma zero_homogeneous {ι B : Type*} [Fintype ι] [CommRing B] (m : ℤ) :
    is_homogeneous_degree m (0 : polynomial_algebra_2 ι B) := by
  simp [is_homogeneous_degree]

theorem finite_projective_polynomial_condition : projective_polynomial_hypothesis_1.{u} := by
  intro wed_100 ι B _ _ _ C j n m e he hhom
  classical
  have hlift := fun J => wed_100 ι B C j J m (e J) (he.supported_on_of_depends_on J) (hhom J)
  refine ⟨fun J => if J.card = n then (hlift J).choose else 0, ⟨fun J blo_104 => ?_, fun J l => ?_⟩,
    fun J l => ?_, funext fun J => ?_⟩
  · by_contra h
    exact blo_104 (by simp [h])
  · split_ifs
    · exact (hlift J).choose_spec.1 l
    · exact supported_on_variables_zero J
  · dsimp only
    split_ifs
    · exact (hlift J).choose_spec.2.1 l
    · exact zero_homogeneous _
  · by_cases h : J.card = n
    · simp only [graded_boundary, h, reduceIte]
      exact (hlift J).choose_spec.2.2
    · have he0 : e J = 0 := by
        by_contra h0
        exact h (he.card_eq J h0)
      simp [graded_boundary, h, he0]

end w_arith.AbelianHeights_1.curve_open_pair_data
