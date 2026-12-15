import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem valued_span_bound : phased_congruence_of_interpolation := by
  intro hC L Ω F _ _ _ _ _ _ t hB X b S M hM F' _ _ _ j hj
  have hV := hM.toCompatibleValuationReductions
  have sum_109 := fun x f => (hC.intermediate_algebra_condition _ _ _ j x f).1
  have cont_diff_at_smul_fderiv_apply : ∀ (c : Ω) (a : F'), j.σ (c • a) = j.τ c • j.σ a := fun c a => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, j.comm]
  have ge : ∀ (x : Place_1 Ω F') a, (x.eventually_siegel_family_estimate j).finrank_le_sum_local_contributions 0 (j.σ a) ↔ x.finrank_le_sum_local_contributions 0 a := fun x a => by
    rw [Place_1.finrank_le_sum_local_contributions, Place_1.finrank_le_sum_local_contributions, sum_109, map_eq_zero]
  have hO : ∀ β a, a ∈ (M.move j).Pol_101 β ↔ j.σ a ∈ M.Pol_101 β := fun β a => and_congr_left'
    ⟨fun h => (Place_1.place_map_bijective j).2.forall.mpr fun x hx => (ge x a).mpr (h x hx),
      fun h x hx => (ge x a).mp (h _ hx)⟩
  refine ⟨⟨fun i c => (congrArg _ (j.comm c)).trans (hV.ext i _), fun i i' h => hV.inj (Valuation.ext fun f => ?_),
    fun i f f' h h' => (congrArg _ (map_add j.σ f f')).trans (hV.residue_reduction_add i _ _ h h'),
    fun i f f' h h' => (congrArg _ (map_mul j.σ f f')).trans (hV.reduce_prime_pow_mul i _ _ h h'),
    fun i c => (congrArg _ ((j.comm _).trans (congrArg _ (hj c)))).trans (hV.map_algebra_map_eq_algebra_map_residue i c),
    fun i f => hV.ad_mul_vec_eq_zero_map i _, fun i y => j.σ.surjective.exists.mp (hV.exists_at_valuation i y), fun i => ?_⟩,
    fun β a c c' h h' => ?_, fun β => ?_, fun w hw => ?_⟩
  · obtain ⟨g, rfl⟩ := j.σ.surjective f
    exact DFunLike.congr_fun h g
  · change M.v i (j.σ (j.σ.symm _)) ≤ 1 ∧ M.red i (j.σ (j.σ.symm _)) = _
    rw [j.σ.apply_symm_apply]
    exact hV.frame i
  · have := hM.slope β (j.σ a) (j.τ c) (j.τ c') (cont_diff_at_smul_fderiv_apply c a ▸ h) (cont_diff_at_smul_fderiv_apply c' a ▸ h')
    rw [← cont_diff_at_smul_fderiv_apply, ← cont_diff_at_smul_fderiv_apply, ← finsum_comp _ (Place_1.place_map_bijective j)] at this
    simp only [sum_109] at this
    exact this
  · obtain ⟨h1, h2, h3⟩ := hM.par β
    rw [← j.σ.apply_symm_apply (M.par β)] at h1 h2
    refine ⟨(hO β _).mpr h1, h2, fun hβ => ?_⟩
    obtain ⟨c, c0, c1, e⟩ := j.τ.surjective.exists.mp (h3 hβ)
    refine ⟨c, fun h => c0 (by rw [h, map_zero]), c1, j.σ.injective ?_⟩
    rw [j.comm, ← e, map_mul]
    exact congrArg₂ _ (j.σ.apply_symm_apply _) (j.σ.apply_symm_apply _)
  · obtain ⟨β, h⟩ := hM.centre (w.comap j.σ.symm.toRingHom) (j.τ.surjective.forall.mpr fun c => by
      rw [← j.comm]
      exact (congrArg w (j.σ.symm_apply_apply _)).trans (hw c))
    exact ⟨β, fun a ha => (congrArg w (j.σ.symm_apply_apply a)).ge.trans (h _ ((hO β a).mp ha))⟩

end w_arith.IntermediateFieldIndependence_2.Local_1
