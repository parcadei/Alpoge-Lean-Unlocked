import P.BoundedLatticeRelations_M43263
import P.ComputableOfSmallIntegerFactorization_M85304
import P.ExistsJointModularModel_M42683
import P.MemPeriodLocusIff_M69945
import P.BaseChangeDegreeDiscriminantBound_M29779
import P.ExistsFinsetCoveringComplexRoots_M60084
import P.DimensionDvdScale_M38581
import P.WittLevelEvaluation_M98207
import P.ValuationCoverOfFiniteData_M85154
import P.ThetaBoundSq_M42647

namespace NumberFieldEmbeddings_1

open Matrix

theorem computable_list_of_matrix_bound (p : computable_factorial_lattice_rank_bound) (q : period_matrix_height_and_relations) : matrix_computability_condition := by
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨H, R, hH, hR, q⟩ := q
  refine ⟨fun n => H (n + P n) + P n, fun n => R (n + P n), by fun_prop, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, N, s, d, a, b⟩ := p n K A σ U t u hK hA good x
  replace b (k) (z) (hz : z ∈ period_subgroup_locus Ω) : (k + P n).factorial • N *ᵥ z ∈ u.ker := by
    obtain ⟨c, e⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (P n) k)
    rw [e, mul_nsmul]
    exact nsmul_mem (b z hz) c
  obtain ⟨⟨L, _, i, y, κ, e, deg, ht⟩, presentation_polynomials⟩ := q (n + P n) K A σ U t u Ω N
    ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩ (hA.trans le_self_add)
    (fun w E c => good w E (le_self_add.trans_lt c)) x s d (fun z o => (a z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (b n _ ⟨m, rfl⟩)
  exact ⟨Ω, N, s, d, a, b _, ⟨L, ‹_›, i, y, κ, e, deg.trans le_self_add, ht.trans (Nat.cast_le.2 le_self_add)⟩, presentation_polynomials⟩

theorem matrix_computability_1 : computable_matrix_condition := fun h =>
  have ⟨_, _, hM, hC, h, level⟩ := exists_polynomial_growth_multiple h
  have p := computable_of_small_integer_factorization (computable_matrix_of_level_bound (number_field_matrix_of_computable matrix_computability_condition_1) hM hC h level)
    witt_level_evaluation valuation_cover_of_finite_data
  ⟨computable_list_of_matrix_bound p (number_field_bound_of_computable_growth number_field_computability_1 hM hC h),
    computable_finset_of_differential_condition p (differential_condition_of_level_bound number_field_computability_1 hM hC h level)⟩

end NumberFieldEmbeddings_1
