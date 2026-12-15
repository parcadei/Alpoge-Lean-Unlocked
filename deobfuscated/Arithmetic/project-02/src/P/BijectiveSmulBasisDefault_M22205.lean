import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



open PiTensorProduct KaehlerDifferential in
theorem bijective_smul_basis_default {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type} [Fintype ι] [Unique ι] (B : Module.Basis ι K V) :
    Function.Bijective fun s : K => s • B default := by
  refine ⟨smul_left_injective K (B.ne_zero default), fun x => ⟨B.repr x default, ?_⟩⟩
  have h := B.sum_repr x
  rw [Fintype.sum_unique] at h
  exact h

theorem ring_of_integers_group_criterion : ring_of_integers_condition := by
  intro g k K _ _ _ _ hK t m ht
  refine ⟨?_, fun d => ?_⟩
  · have hb :
        Function.Bijective (LinearMap.toSpanSingleton K _ (KaehlerDifferential.D k K t)) := by
      convert (g.finite_index_condition_42 k K hK).2.2 t ht using 1
      funext s
      simp [LinearMap.toSpanSingleton_apply]
    let e := LinearEquiv.ofBijective _ hb
    let b : Module.Basis Unit K Ω[K⁄k] := (Module.Basis.singleton Unit K).map e
    let B := _root_.Basis.piTensorProduct fun _ : Fin m => b
    have hB : B default = exists_joint_modular_model k m (KaehlerDifferential.D k K t) := by
      simp [B, b, e, exists_joint_modular_model]
    rw [← hB]
    exact bijective_smul_basis_default B
  · exact MultilinearMap.map_smul_univ _ _ _

end w_arith.SmoothCurve_1
