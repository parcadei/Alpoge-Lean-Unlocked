import P.ExplicitInequalities_M86570
import P.ExistsGeometricBoundOfGenerators_M19575
import P.LocalizedIndicatorWeightSubEq_M09232

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_prime_ideal_condition_2

open ComplexArithmetic.K Eff_100 Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {m g : ℕ}

private def smooth_frame_of_ratio_cover (c : AffineRatioCover A.X (Fin m)) : is_dependent_over_set.SmoothCoordinateFrame A.X (Fin m) :=
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem ratio_cover_representation_unique {c : AffineRatioCover A.X (Fin m)} {P Q : WittCoordinateLift A σ} {x : Fin m → ℂ}
    (h : c.represents_in_ratio_cover P.derivation_compatibility_of_realizations x) (k : c.represents_in_ratio_cover Q.derivation_compatibility_of_realizations x) : P = Q :=
  WittCoordinateLift.ext (congrArg (·.left) (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ext (smooth_frame_of_ratio_cover c) (P := P.hom) (Q := Q.hom) h k))

open Filter Topology in
private theorem complex_line_in_discrete_subgroup_zero {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : DiscreteTopology Λ) {v : Fin g → ℂ}
    (hm : ∀ s : ℂ, s • v ∈ Λ) : v = 0 := by
  have o : IsOpen {s : ℂ | s • v = 0} := by
    have := (discreteTopology_iff_isOpen_singleton_zero.1 hΛ).preimage
      (f := fun s : ℂ => (⟨s • v, hm s⟩ : Λ)) (by fun_prop)
    convert this using 1
    ext s
    simp [Subtype.ext_iff]
  obtain ⟨s, hs, s0⟩ : ∃ s : ℂ, s • v = 0 ∧ s ≠ 0 :=
    have hn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • v = 0 := nhdsWithin_le_nhds (o.mem_nhds (by simp))
    (hn.and self_mem_nhdsWithin).exists
  exact (smul_eq_zero.1 hs).resolve_left s0

theorem tensor_law_of_ratio_cover {u : (Fin g → ℂ) →+ WittCoordinateLift A σ} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}
    (c : AffineRatioCover A.X (Fin m)) (hΛ : DualLieFrames.T.PeriodPairCorrespondence u.ker) (aeval_mem_span_of_quotient_span : DualLieFrames.T.ThetaTransformationLaw u.ker H ϑ)
    (co : ∀ z, c.represents_in_ratio_cover (u z).derivation_compatibility_of_realizations (ϑ z)) : H.PosDef := by
  have h₀ : ϑ ≠ 0 := fun e => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [e]; rfl)
  obtain ⟨zero_free_polydisc_iff_ring_bifiltration, -, hk⟩ := aeval_mem_span_of_quotient_span.localized_indicator_weight_sub_eq hΛ h₀
  have hu : ∀ v, H *ᵥ v = 0 → u v = 0 := fun v wed_100 => by
    have e : ϑ v = ϑ 0 := by simpa using hk v wed_100 0
    have k : c.represents_in_ratio_cover (u v).derivation_compatibility_of_realizations (ϑ 0) := by rw [← e]; exact co v
    rw [← map_zero u]
    exact ratio_cover_representation_unique k (co 0)
  have wed_100 : ∀ v, H *ᵥ v = 0 → v = 0 := fun v wed_100 =>
    complex_line_in_discrete_subgroup_zero hΛ.1 fun s => hu _ (by rw [mulVec_smul, wed_100, smul_zero])
  exact posDef_iff_dotProduct_mulVec.2 ⟨zero_free_polydisc_iff_ring_bifiltration.isHermitian, fun v v0 =>
    (zero_free_polydisc_iff_ring_bifiltration.dotProduct_mulVec_nonneg v).lt_of_ne' fun e => v0 (wed_100 v (zero_free_polydisc_iff_ring_bifiltration.dotProduct_mulVec_zero_iff.1 e))⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_prime_ideal_condition_2
