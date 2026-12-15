import P.ModelLiftingPrinciples_M55303

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry witt_homogeneous_certificate SchemeFamilyOverRationals IntermediateField

theorem intermediate_field_geometry_tests : extension_compatibility_condition_1 := by
  intro b Φ P K L _ _ _ t q e m
  have m' : combine_projector_height_bounds t ∈ P.V := by
    have h : combine_projector_height_bounds (q ≫ Φ.π) ∈ P.V := P.le m
    rw [e] at h
    exact (congrArg t (Subsingleton.elim (α := PrimeSpectrum K) _ _)).subst h
  obtain ⟨⟨t', ht⟩, k⟩ := ((b.homogeneous_scheme_condition Φ.T P.V K).1 t).imp (· m') (·.1 L (algebraMap K L))
  obtain ⟨⟨ρ, hρ⟩, k'⟩ := ((b.homogeneous_scheme_condition Φ.X P.U L).1 q).imp (· m) (·.2 _ Φ.π P.V P.le)
  obtain ⟨⟨φ, h1, h2⟩, v, -⟩ := b.dedekind_integrality Φ.X L q
  have V : ∀ a, has_rational_function_value q (P.ι a) (ρ a) := fun a => (v P.U P.mem a _ m).2 (((hρ a).1 _).2 rfl)
  refine ⟨t', ρ, fun g => ((ht g).1 _).2 rfl, V, RingHom.ext fun g => ((hρ _).1 _).1 ((k' g _ m).2 ?_),
    le_antisymm (adjoin.mono _ _ _ ?_) (adjoin_le_iff.2 ?_)⟩
  · rw [e]
    exact k g _ (((ht g).1 _).2 rfl)
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, V a⟩
  · rintro w ⟨f, hf⟩
    obtain ⟨r, rfl⟩ := (h1 _ _).1 hf
    obtain ⟨_, ⟨_, s, rfl⟩, s0, s1, _, a, e'⟩ := ((b.sections' ℚ Φ.X (Φ.π ≫ Φ.b) P.U P.mem).2.2 P.affine).1 _ m f r
    obtain ⟨derivation_residue_set, eval_sum_smul_basis⟩ := (h1 _ _).1 (V s)
    obtain ⟨bounded_relation_complexity_of_section_coordinate, complex_linear_part_basis⟩ := (h1 _ _).1 (V a)
    have n : ρ s ≠ 0 := eval_sum_smul_basis ▸ (h2 _).2 ⟨s0, derivation_residue_set, s1⟩
    have : ρ a = ρ s * φ ⟨f, r⟩ := by
      rw [← eval_sum_smul_basis, ← complex_linear_part_basis, ← map_mul]
      exact congrArg φ (Subtype.ext e')
    rw [← mul_div_cancel_left₀ (φ ⟨f, r⟩) n, ← this]
    exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨s, rfl⟩)

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
