import P.SeparatedBasisData_M52151
import P.SubIsRelativeDerivationIff_M83381
import P.ExistsSurjectiveChartIsomorphism_M01198

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1 CategoryTheory AlgebraicGeometry
open scoped Polynomial AlgebraicGeometry

namespace height_one_prime_extension_condition_1

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {m g k : ℕ} {c : AffineRatioCover A.X (Fin m)}
  {u : (Fin g → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))} {Z : PeriodCoverData c u k}

theorem torsion_action_fixed {X : ComplexTorusAction g k (Eff_100.bou_100 (e '' K))} (hX : Z.RelativeSlopeMeasure X) {σ : Eff_100.bou_100 (e '' K)}
    {s : compatible_group_actions K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : TranslatedThresholdFamily A, n • P = 0 → s • P = P)
    (y : auxiliary_index_type (Fin g) ⧸ X.lattice) (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have tor : n • Z.cover (chain_of_injective_reindexing b) = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← reindex_nsmul_1, ← (hX.periods _)]
    exact ComplexTorusAction.mem_period_lattice_iff.2 ⟨_, (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy), rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, WittCoordinateLift.map A e rfl P = Z.cover (chain_of_injective_reindexing b) :=
    PairedCoreHypotheses.exists_lift_of_torsion (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (PairedCoreHypotheses.field_condition_of_nat_condition is_dependent_over_set.encard_ge_of_short_vector) rfl n₀ tor
  have fixed : s • P = P := h P (PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) e rfl
    ((map_nsmul (WittCoordinateLift.map A e rfl) n P).trans ((congrArg (n • ·) hP).trans (tor.trans (map_zero (WittCoordinateLift.map A e rfl)).symm))))
  refine (hX.action σ b b).2 ?_
  change (Z.cover (chain_of_injective_reindexing b)).derivation_compatibility_of_realizations = specMap_1 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover (chain_of_injective_reindexing b)).derivation_compatibility_of_realizations
  rw [← hP]
  conv_lhs => rw [← fixed]
  change specMap_1 e ≫ specMap_1 (s.1 : Alg_100 →+* Alg_100) ≫ P.derivation_compatibility_of_realizations = specMap_1 (σ.1 : ℂ →+* ℂ) ≫ specMap_1 e ≫ P.derivation_compatibility_of_realizations
  symm
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specMap_1 · ≫ P.derivation_compatibility_of_realizations) (RingHom.ext hs)

end height_one_prime_extension_condition_1

theorem arithmetic_geometry_property_1 : height_one_prime_extension_condition_1 := by
  intro K _ A e m c U t u hu k Z X hX
  refine ⟨fun n n₀ => (PairedCoreHypotheses.indexed_polynomial_row.exists_finite_fixing_set_of_finite (PairedCoreHypotheses.indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E γ σ good frob hs n y hn hy => ?_⟩
  · obtain ⟨s, hs⟩ := DualLieFrames.T.exists_compatible_action_of_fixes e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact height_one_prime_extension_condition_1.torsion_action_fixed hX hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · have n₀ : n ≠ 0 := by
      rintro rfl
      exact hn (dvd_zero _)
    exact height_one_prime_extension_condition_1.torsion_action_fixed hX hs n₀ (fun P hP => good γ ⟨E, frob⟩ n P (fun d => hn ((sub_is_relative_derivation_iff E n).1 d)) hP) y hy

end NumberFieldEmbeddings_1.RelativeForm_1
