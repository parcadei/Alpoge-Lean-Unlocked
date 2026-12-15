import P.ValuationFieldAssumptionHolds_M88854

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem matrix_place_estimate : height_comparison_condition_2 := by
  intro _ scaled_det_eq_of_mem_span matrix_transform_bound_mono_1 k K _ _ _ _ X s b hb z w r f hf
  have lin (J : ℕ × ℕ × ℕ) (blo_104 : (J.1 : k) ∉ Set.range b) (f : Fin r → K) (hf : Dua_100 X w f) (a : Fin r → k) :
      exists_eq_of_mixed_moments X z J (∑ i, a i • f i) = ∑ i, a i * exists_eq_of_mixed_moments X z J (f i) := by
    obtain ⟨μ, hμ⟩ := scaled_det_eq_of_mem_span k K X s b hb z J w blo_104
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Dua_100.pow_mul_mem_of_span_mul_le hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (Dua_100.pow_mul_mem_of_span_mul_le hf i), smul_eq_mul]
  refine ⟨fun hz => ?_, fun J blo_104 hd => ⟨?_, fun f' hf' h => hd ?_, fun φ hφ ψ hψ h => ?_⟩⟩
  · let C : Set (Fin r → k) := {c | ∃ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b ∧ c = fun i => exists_eq_of_mixed_moments X z J (f i)}
    have top : Submodule.span k C = ⊤ := by
      by_contra h
      obtain ⟨l, analytic_at_of_local_condition, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
      have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
        (matrix_transform_bound_mono_1 k K X s b hb z w hz _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Dua_100.pow_mul_mem_of_span_mul_le hf i))
          fun J blo_104 => by
            have := hl (Submodule.subset_span ⟨J, blo_104, rfl⟩)
            rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
            rw [lin J blo_104 f hf]
            exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
      exact analytic_at_of_local_condition (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
    have ex := Submodule.exists_fun_fin_finrank_span_eq k C
    rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
    obtain ⟨g, g1, -, g2⟩ := ex
    choose J blo_104 hg using g1
    refine ⟨J, blo_104, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
    convert g2 using 1
    exact funext fun j => (hg j).symm
  · refine ⟨_, Dua_100.mul hf (c := (Matrix.of fun i j => exists_eq_of_mixed_moments X z (J j) (f i))⁻¹) ?_, fun i j => ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hd
    · rw [lin _ (blo_104 j) f hf, ← Matrix.one_apply, ← Matrix.nonsing_inv_mul _ hd.isUnit]
      rfl
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (hf'.2 ▸ Dua_100.pow_mul_mem_of_span_mul_le hf i)
    have : (Matrix.of fun i j => exists_eq_of_mixed_moments X z (J j) (f i)) = Matrix.of g * Matrix.of fun i j => exists_eq_of_mixed_moments X z (J j) (f' i) := by
      ext i j
      rw [Matrix.of_apply, ← hg, lin _ (blo_104 j) f' hf']
      rfl
    rw [this, Matrix.det_mul, h, mul_zero]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hφ)
    obtain ⟨a', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hψ)
    have : a - a' = 0 := Matrix.eq_zero_of_vecMul_eq_zero hd (by
      rw [Matrix.sub_vecMul, sub_eq_zero]
      exact funext fun j => (lin _ (blo_104 j) f hf a).symm.trans ((h j).trans (lin _ (blo_104 j) f hf a')))
    rw [sub_eq_zero.mp this]

end w_arith.ValuedFieldExtensions_5.Data_1
