import P.IsIntegralOfPrimeLocalTests_M51818
import P.AffineRelationSystem_M78748

open Matrix

namespace ProjectiveVarieties_1.K

theorem local_condition_5 : Local_1 := by
  intro L ι σ Λ _ _ _ _ _ v nonarchimedean_sum_le_one_mul
  refine ⟨fun k S h => ⟨fun u => ⟨(iSup_congr fun I => congrArg v (coordinate_degree_condition.exists_dual_tangent_expansion k S I)).trans (coordinate_degree_condition.sup_chart_eq_and_ad_mem nonarchimedean_sum_le_one_mul u.1 u.2 fun J : σ → ι => (S.submatrix J id).det), coordinate_degree_condition.inverse_preserves_integral_unimodularity nonarchimedean_sum_le_one_mul u.1 u.2,
    fun m x => coordinate_degree_condition.sup_chart_eq_and_ad_mem nonarchimedean_sum_le_one_mul u.1 u.2 x⟩, ?_, fun l => ?_, fun f z => ?_⟩, fun F κ n g b m => ?_⟩
  · refine Eq.trans (iSup_congr fun I => ?_) (Real.iSup_mul_of_nonneg (v.nonneg h.det) fun I : σ → ι => v (S.submatrix I id).det).symm
    rw [← map_mul, ← det_mul]
    rfl
  · obtain ⟨I, e⟩ := coordinate_degree_condition.row_100 l
    exact (v.pos e).trans_le (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) I)
  · exact (Real.iSup_le (coordinate_degree_condition.only z) (v.nonneg _)).antisymm (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) f)
  · obtain ⟨c, ⟨o, k, e, shifted_commutator_sandwich_eq_zero, mul_106⟩, z⟩ := coordinate_degree_condition.exi_200 (F := F) (κ := κ) nonarchimedean_sum_le_one_mul n Finset.univ (fun i _ _ _ => Finset.mem_univ i) g (fun i j => ⟨m i j, b i j⟩)
      fun _ j u => (u (Finset.mem_univ j)).elim
    exact ⟨k, c, e, mul_106, fun i j => (shifted_commutator_sandwich_eq_zero i j).2, fun i j => (o i j).2, fun i j => ⟨(shifted_commutator_sandwich_eq_zero i j).1, (o i j).1, z i j⟩⟩

end ProjectiveVarieties_1.K
