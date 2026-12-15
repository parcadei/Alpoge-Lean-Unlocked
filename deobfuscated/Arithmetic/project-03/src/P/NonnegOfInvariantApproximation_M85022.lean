module
public import P.IntermediateNumberFieldCondition_M46962

@[expose] public section

namespace w_arith.scalar_extension_condition_1.symplectic_positivity_condition

open NumberField

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private theorem InfinitePlaceSeminorms.map_zero_1 (N : InfinitePlaceSeminorms K E) (w : InfinitePlace K) :
    N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private theorem InfinitePlaceSeminorms.nonneg_of_invariant_approximation (N : InfinitePlaceSeminorms K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s ((-1 : K) • s)
  rw [N.smul, show s + (-1 : K) • s = 0 by simp, InfinitePlaceSeminorms.map_zero_1] at h
  have hw : w (-1 : K) = 1 := by
    rw [← InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
  rw [hw, one_mul] at h
  linarith

theorem number_field_submodule_tests : exists_place_with_large_norm_of_sub_smul := by
  intro K _ _ E _ _ _ _ N M Q f lam hQ hf hfl stable_subspace_of_commuting_span s hs finite_place_sum_of_projective_image t
  obtain ⟨q, tangent_size_one_of_height_axioms, h_loc_1783, α, hα⟩ := hQ t
  have h_loc_19113 : (q : 𝓞 K) • s - α • f ∈ M := M.sub_mem (M.smul_mem _ hs) (M.smul_mem _ hf)
  have hxK : (q : 𝓞 K) • s - α • f = (q : K) • s - (α : K) • f := by
    rw [← algebraMap_smul K (q : 𝓞 K) s, ← algebraMap_smul K α f, map_natCast]
  have hx0 : (q : 𝓞 K) • s - α • f ≠ 0 := by
    intro h0
    rw [hxK, sub_eq_zero] at h0
    have hq : (q : K) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    refine finite_place_sum_of_projective_image (Submodule.mem_span_singleton.mpr ⟨(q : K)⁻¹ * α, ?_⟩)
    rw [mul_smul, ← h0, smul_smul, inv_mul_cancel₀ hq, one_smul]
  obtain ⟨w, hw⟩ := stable_subspace_of_commuting_span _ h_loc_19113 hx0
  refine ⟨w, ?_⟩
  have hsplit : (q : 𝓞 K) • s - α • f =
      (q : K) • (s - t w • f) + ((q : K) * t w - α) • f := by
    rw [hxK, smul_sub, sub_smul, smul_smul]
    abel
  have h_loc_19535 : (q : ℝ) ≤ Q := by exact_mod_cast h_loc_1783
  have hbound : N.toFun w ((q : 𝓞 K) • s - α • f) ≤
      q * N.toFun w (s - t w • f) + 1 / 4 * lam := by
    rw [hsplit]
    refine (N.add_le _ _ _).trans ?_
    rw [N.smul, N.smul, InfinitePlace.map_natCast]
    gcongr
    · exact InfinitePlaceSeminorms.nonneg_of_invariant_approximation N w f
    · exact hα w
    · exact hfl w
  have hd := InfinitePlaceSeminorms.nonneg_of_invariant_approximation N w (s - t w • f)
  nlinarith

end w_arith.scalar_extension_condition_1.symplectic_positivity_condition
