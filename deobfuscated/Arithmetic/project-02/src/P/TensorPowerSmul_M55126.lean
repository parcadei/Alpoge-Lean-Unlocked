import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace field_finset_property

theorem tensor_power_smul {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) (a : K)
    (ω : Ω[K⁄F]) : exists_joint_modular_model F m (a • ω) = a ^ m • exists_joint_modular_model F m ω := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, exists_joint_modular_model] using h

theorem modular_model_succ_zero {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    exists_joint_modular_model F (m + 1) (0 : Ω[K⁄F]) = 0 :=
  (PiTensorProduct.tprod K (s := fun _ : Fin (m + 1) => Ω[K⁄F])).map_coord_zero 0 rfl

end field_finset_property

theorem field_finset_property : iterated_growth_condition := by
  intro _ F K _ _ _ _ _ v m M N τ s H _ hW W wed_100
  obtain ⟨⟨u, d, g⟩, hc, hf⟩ := hW W wed_100
  obtain ⟨hD, hd, -, -, -⟩ := hc
  simp only at hD hd hf
  refine ⟨(N : K) * (s * (u / d) ^ m), hf.2.1, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, field_finset_property.modular_model_succ_zero]
  · rw [hD, smul_smul, field_finset_property.tensor_power_smul, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
