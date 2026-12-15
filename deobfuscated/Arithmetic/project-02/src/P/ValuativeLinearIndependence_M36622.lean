import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem valuative_linear_independence : valuation_frame_condition := by
  intro cl Ω F _ _ _ _ X j hx
  have hD : ∀ f, X.D (j.σ f) = j.σ (X.D f) := fun f => by
    let δ : Derivation Ω F F := Derivation.mk'
      { toFun := fun f => j.σ.symm (X.D (j.σ f))
        map_add' := by simp
        map_smul' := fun a f => j.σ.injective (by simp [Algebra.smul_def, j.comm]) } (by simp)
    have := congrArg (fun D : Derivation Ω F F => D f) (cl.field_algebra_condition_10 Ω F X.D δ _ X.hD)
    exact j.σ.symm_apply_eq.1 (by simpa [δ, hx, X.hD] using this)
  refine ⟨hD, fun n q hq => (mem_place_ring_iff cl).2 fun P => ?_, fun n b b' hb q => congrArg sSup (Set.ext fun s => ⟨?_, ?_⟩)⟩
  · obtain ⟨P, rfl⟩ := (Place_1.place_map_bijective j).2 P
    have o := fun f => (cl.intermediate_algebra_condition Ω F F j P f).1
    have map_zeta_ratio_inv_action := P.rec_101 cl.algebraic_extension_condition_3
    rw [cl.field_extension_condition_11 Ω F X _ _ ((o _).trans map_zeta_ratio_inv_action), hD, o, ← cl.field_extension_condition_11 Ω F X _ _ map_zeta_ratio_inv_action]
    exact ((mem_place_ring_iff cl).1 hq P).imp (fun h => by rw [h, map_zero]) fun h => by rwa [o]
  · rintro ⟨w, z, hw, rfl⟩
    refine ⟨w.comap j.σ.symm.toRingHom, j.σ z, fun c => ?_, by simp [hD]⟩
    obtain ⟨c, rfl⟩ := j.τ.surjective c
    simpa [← j.comm, hb] using hw c
  · rintro ⟨w, z, hw, rfl⟩
    obtain ⟨z, rfl⟩ := j.σ.surjective z
    refine ⟨w.comap j.σ.toRingHom, z, fun c => ?_, by simp [hD]⟩
    simpa [j.comm, hb, Valuation.comap_apply] using hw (j.τ c)

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
