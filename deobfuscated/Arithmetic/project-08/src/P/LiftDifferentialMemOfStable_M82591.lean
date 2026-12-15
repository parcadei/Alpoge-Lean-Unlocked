import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace valued_field_submodule

theorem lift_differential_mem_of_stable {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (P : ValuationSubring K) (hF : ∀ c : F, algebraMap F K c ∈ P) (hδ : ∀ f ∈ P, δ f ∈ P)
    {ω : Ω[K⁄F]} (hω : ω ∈ formsOn_1 F (P : Set K)) : δ.liftKaehlerDifferential ω ∈ P := by
  unfold formsOn_1 at hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem hc (hδ u hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul K a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hF a) hx

end valued_field_submodule

theorem valued_field_submodule : field_sum_condition := by
  intro h_loc_16952 h_arg_11050 M Γ s z hs
  simp only [joint_arithmetic_bounds, Submodule.mem_iInf]
  intro Q hQ
  obtain ⟨A, hA⟩ := h_loc_16952 M Γ Q hQ
  obtain ⟨c, hc, h_loc_24499, -⟩ := hA.exists_chart_for_parameter_fiber
  have h_mem_256 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (h_loc_24499 hx)
  obtain ⟨-, h_loc_14058, -⟩ := M.atlas.exists_chart_for_parameter_fiber c hc
  obtain ⟨δ, -, -, h_le_4311, -, h_loc_10644⟩ := h_arg_11050 M Γ ⟨c.2, h_mem_256 h_loc_14058⟩ c hc h_mem_256 rfl
  obtain ⟨f', hf', hDz⟩ := h_loc_10644 z
  have hsA : s.1 * f'.1 ∈ A := by
    obtain ⟨a, ha, h_le_6884⟩ := hA.normal (s.1 * f'.1) (fun P hP h_loc_6647 => by
      simp only [joint_arithmetic_bounds, Submodule.mem_iInf] at hs
      have h1 := valued_field_submodule.lift_differential_mem_of_stable δ P hP (h_le_4311 P hP (fun x hx => h_loc_6647 (h_loc_24499 hx)))
        (hs P hP)
      rwa [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, ← hf',
        smul_eq_mul] at h1)
    exact hA.exists_forall_of_finite_prefix _ (mul_mem s.2 f'.2) a ha h_le_6884
  rw [hDz, smul_smul, ← map_mul]
  apply Submodule.subset_span
  refine ⟨Γ.ρ (s * f'), ?_, Γ.ρ ⟨c.2, h_mem_256 h_loc_14058⟩, ?_, rfl⟩
  · rw [← hA.image]; exact ⟨s * f', hsA, rfl⟩
  · rw [← hA.image]; exact ⟨_, h_loc_24499 h_loc_14058, rfl⟩

end w_arith.SmoothCurve_1
