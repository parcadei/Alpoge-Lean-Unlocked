import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open Module IntermediateFieldIndependence_2 Polynomial
open scoped Classical

namespace PolynomialFinset_1

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def place_linear_form [IsCurveFunctionField k K] (hL : polynomial_descent_condition_1) (X : Frame k K) (y : Place_1 k K) : K →ₗ[k] k where
  toFun := X.exists_residue_specialization y
  map_add' f g := (hL k K X y f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, RingHom.id_apply, smul_eq_mul]
    exact (hL k K X y f 1 c).2

theorem residue_set_eq_finite_sum (X : Frame k K) (c : k) (η : K)
    (hfin : {y : Place_1 k K | y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)}.Finite) :
    derivation_residue_set X c η = ∑ y ∈ hfin.toFinset, X.exists_residue_specialization y η :=
  finsum_mem_eq_finite_toFinset_sum (fun y => X.exists_residue_specialization y η) hfin

end PolynomialFinset_1

open PolynomialFinset_1 in
theorem absolute_value_valuation_condition_9 : vanishing_bound_abs_value_extension_condition := by
  intro hC hP hO hT hK k K _ _ _ _ X s b hB
  obtain ⟨-, -, -, hfin, -⟩ := hO k K X s b hB
  have hT' := hT k K X s b hB
  refine ⟨fun u => ?_, fun d a ha η hη => ?_⟩
  · refine ⟨∑ i, u i • ∑ y ∈ (hfin (b i)).toFinset, place_linear_form hC.field_algebra_condition_23 X y, fun η hη => ?_⟩
    rw [(hT' η hη).2.2.2 u]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_set_eq_finite_sum X (b i) η (hfin (b i))]
    rfl
  · obtain ⟨hlift, θ, hθ, -⟩ := hP k K X
    obtain ⟨a', ⟨ha', h_arg_12893⟩, -⟩ := hlift d 0
    have e1 : translated_coordinate_estimate X a η = translated_coordinate_estimate X a' η :=
      (hθ d a ha ⟨η, hη⟩).trans (hθ d a' ha' ⟨η, hη⟩).symm
    rw [e1, hK k K X s b hB d a' ha' h_arg_12893 η hη, (hT' η hη).2.2.2 (fun i => d (b i))]

end w_arith.ValuedFieldExtensions_5.Val
