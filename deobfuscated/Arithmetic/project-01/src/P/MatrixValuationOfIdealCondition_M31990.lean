import P.UniformHypersurfaceHypotheses_M11232
import P.ExistsValuationAdaptedCoordinates_M69013

namespace ProjectiveVarieties_1.K
open Matrix IntermediateField Set UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
open DynamicalSetting_1 (base_field)

theorem ExtensionMatrix.mono {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {Z Z' : Set K} (h : Z ⊆ Z') {p m : ℕ}
    {τ : Fin p → K} {π : (Fin m → Fin p) → K} (f : valuation_subring_expansion_condition k O Z τ π) : valuation_subring_expansion_condition k O Z' τ π := by
  obtain ⟨q, z, t, a, b⟩ := f
  exact ⟨q, z, t, fun i => ⟨(a i).1, h (a i).2⟩, b⟩

theorem matrix_valuation_of_ideal_condition : UniformHypersurfaceHypotheses → valuation_bound_condition → subfield_valuation_condition_2 → exists_index_bounded_multiplicities → dedekind_ideal_condition_13 → absolute_value_restriction_property → valuation_compatibility_condition_13 := by
  intro o bilinear_operation_bound tb permuted_coordinate_valuation_gap valuation_det_le_of_span lc K _ _ p m c A _ τ π fg h_arg_6148 ind h_loc_21154 fr
  obtain ⟨E, τ, π, q, y, rfl, rfl, bas, top, ty, filtered_coefficient_height_estimate⟩ :=
    ExtensionMatrix.exists_valuation_adapted_coordinates τ π ind (lc base_field K p m τ π fg ind fun O hO => ExtensionMatrix.mono (subset_univ _) (fr O hO))
  obtain ⟨r, hr⟩ := ExtensionMatrix.exists_nat_eq_trdeg fg E
  have hp : Algebra.trdeg base_field E = p := by rw [← bas.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have h_loc_2479 : extension_valuation_condition base_field E := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))
  obtain ⟨D, F⟩ := (o.exists_homogeneous_of_bounded_polynomial base_field E h_loc_2479 (Fin p) τ bas).1.exists
  choose ℬ finite_closure_of_mul_sub_mul chart_coordinate_criterion norm_sq_mul_pow_le_sum_of_squares using fun ν => valuation_det_le_of_span base_field E K fg p r hp hr q τ D y (A ν) F (h_arg_6148 ν)
  obtain ⟨μ, mem_of_iterate_smul_relation, tm, exists_integral_tuple_nonvanishing⟩ := permuted_coordinate_valuation_gap base_field E K fg p r hp hr m q τ π y (⋃ ν, ℬ ν) bas top ty filtered_coefficient_height_estimate (finite_iUnion finite_closure_of_mul_sub_mul)
    (fun O hO => by obtain ⟨ν, h⟩ := mem_iUnion.1 hO; exact (chart_coordinate_criterion ν O h).2)
    (fun O hO => ExtensionMatrix.mono (fun z hz h => by obtain ⟨ν, h⟩ := mem_iUnion.1 h; exact hz ⟨ν, (chart_coordinate_criterion ν O h).1⟩) (fr O hO))
  have alg := bas.isAlgebraic_field
  obtain ⟨M, M0, g, symmetric_shear_conjugation, hg⟩ := bilinear_operation_bound base_field E p q τ D y μ F mem_of_iterate_smul_relation p τ alg
    (tb base_field E p q τ D y μ F mem_of_iterate_smul_relation p m τ π ExtensionMatrix.top_self_finitely_generated alg (fun e => h_loc_21154 (by rw [e]; funext I; exact map_zero _)) tm) p τ
  have one : ∀ i, SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer (algebraMap E K ∘ τ) i = algebraMap E K (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer τ i) ∧ SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer τ i ∈ insert 1 (range τ) ∧ SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer τ i ≠ 0 :=
    fun i => Fin.cases ⟨(map_one _).symm, Or.inl rfl, one_ne_zero⟩ (fun j => ⟨rfl, Or.inr ⟨j, rfl⟩, bas.1.ne_zero j⟩) i
  refine ⟨M, algebraMap E K g, M0, (map_ne_zero _).2 symmetric_shear_conjugation, fun O hO => ?_, fun ν δ hδ i => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer (algebraMap E K ∘ τ) i)
    have s0 := mul_ne_zero symmetric_shear_conjugation (one i).2.2
    obtain ⟨l, e, h, eva_101, -, hs⟩ := o.uniform_valuation_bound_of_dehomogenization base_field E h_loc_2479 (Fin p) τ D F M M0 _ s0 (hg _ (one i).2.1).2 (O.comap (algebraMap E K))
      fun a => hO a
    have h0 : ∏ c, h c ≠ 0 := fun z => s0 (by rw [hs, z, div_zero, zero_pow M0.ne', mul_zero])
    refine ⟨algebraMap E K ∘ h, of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b), fun b =>
      ⟨(map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 h0 b (Finset.mem_univ b)), fun θ => ?_⟩, fun j => ?_⟩
    · have ch : θ (algebraMap E K (h b)) = ∑ a, θ (algebraMap E K (τ a)) * algebraMap E K (D a (h b)) := value_direct_sum_ge_log_card F.dual E.val θ (h b)
      simp only [Function.comp_apply, of_apply]
      rw [ch, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    · have d : (of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b)).det = algebraMap E K (eval_complexity_bound D h / ∏ c, h c) :=
        ExtensionMatrix.valuation_extension_order (algebraMap E K) (fun a b => D a (h b)) h
      have e1 : algebraMap E K (∏ j, e j) ∈ O := prod_mem (S := O.comap (algebraMap E K)) fun j _ => eva_101 j
      rw [d, map_mul]
      refine (mul_le_mul_right (hi j) _).trans ?_
      rw [← map_mul, (one i).1, ← map_mul, hs, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 e1)
  · rw [(one i).1, ← map_mul]
    exact norm_sq_mul_pow_le_sum_of_squares ν μ M _ δ mem_of_iterate_smul_relation (fun O h => exists_integral_tuple_nonvanishing O (mem_iUnion_of_mem ν h)) (hg _ (one i).2.1).1 hδ
end ProjectiveVarieties_1.K
