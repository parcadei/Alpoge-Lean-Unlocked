module
public import P.ChartDenPowMemSpanMinors_M19866

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

theorem polynomial_ideal_result : matrix_polynomial_condition_6 := by
  intro hloc R K _ _ _ g F i
  have := (hloc R K F.injective (F.den i) (F.den_ne_zero i)).1
  have htop : (1 : localization_relation_of_weighted_sum_eq_zero K (F.den i)) ∈
      Ideal.map (algebraMap R (localization_relation_of_weighted_sum_eq_zero K (F.den i))) (Ideal.span (Set.range F.minor)) := by
    have h_loc_8800 : algebraMap R (localization_relation_of_weighted_sum_eq_zero K (F.den i)) ∘ F.minor = (F.polynomial_eq_1 i).minor :=
      funext fun E ↦ (F.local_specialization i E).symm
    rw [Ideal.map_span, ← Set.range_comp, h_loc_8800, (F.polynomial_eq_1 i).ideal_matrix_eq]
    exact Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (F.den i)) _).mp htop
  rw [one_mul] at hm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (F.den i)) hm
  refine ⟨n + m, ?_⟩
  rw [pow_add, hn]
  exact Ideal.mul_mem_left _ _ ha

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
