import P.ExplicitInequalities_M86570
import P.ResidueMatrixBound_M69575
import P.ExistsGeometricBoundOfGenerators_M19575
import P.ContDiffClmApplyOfContDiff_M80173

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_prime_ideal_condition_2

open ComplexArithmetic.K Eff_100 Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {m g : ℕ} {U : A.X.left.Opens}

theorem period_pair_of_uniformization {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ WittCoordinateLift A σ} (hu : AbelianUniformizationCondition t u) :
    DualLieFrames.T.PeriodPairCorrespondence u.ker :=
  PairedCoreHypotheses.submodule_topology_property K (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) U t σ u ⟨hu.1, hu.2, hu.3, hu.4⟩

theorem exists_prime_kernel_factor {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ WittCoordinateLift A σ} (c : AffineRatioCover A.X (Fin m))
    (hu : AbelianUniformizationCondition t u) (hΛ : DualLieFrames.T.PeriodPairCorrespondence u.ker) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ), DualLieFrames.T.ThetaTransformationLaw u.ker H ϑ ∧
      ∀ z, c.represents_in_ratio_cover (u z).derivation_compatibility_of_realizations (ϑ z) := by
  classical
  have valuation_degree_bound_aux : ∀ z j, ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ c.domain j → ev (u z).derivation_compatibility_of_realizations (c.domain j) (c.ratio j j) = 1 := by
    intro z j h
    rw [c.tangent_minor_self_eq_one j]
    simp [ev, h]
  let R : Set (Fin g → ℂ) → ((Fin g → ℂ) → Fin m → ℂ) → Prop := fun W q => ∃ j,
    W = {z | ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ c.domain j} ∧ q = fun z i => ev (u z).derivation_compatibility_of_realizations (c.domain j) (c.ratio j i)
  let co : is_dependent_over_set.SmoothCoordinateFrame A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have h_exists_61 : ∀ x, ∃ j, ⊤ ≤ (u x).derivation_compatibility_of_realizations ⁻¹ᵁ c.domain j := fun x => by
    obtain ⟨y, j, hj, -⟩ := co.exists_etale_solution (u x).derivation_compatibility_of_realizations
    exact ⟨j, hj⟩
  have matrix_reduction_of_auxiliary_bounds : DualLieFrames.T.LocalProjectiveCoordinates u.ker R := by
    refine ⟨fun x => ?_, fun W q k => ?_, fun W q W' q' k k' => ?_, fun l hl W q k => ?_⟩
    · obtain ⟨j, hj⟩ := h_exists_61 x
      exact ⟨_, _, hj, j, rfl, rfl⟩
    · obtain ⟨j, rfl, rfl⟩ := k
      refine ⟨(hu.integral_of_derivation_valuation_bounds _ (c.ratio j j)).1, differentiableOn_pi.2 fun i => (hu.integral_of_derivation_valuation_bounds _ (c.ratio j i)).2,
        fun z hz => Filter.Eventually.frequently ?_⟩
      filter_upwards [(hu.integral_of_derivation_valuation_bounds _ (c.ratio j j)).1.mem_nhds hz] with y hy e
      have := congrFun e j
      rw [valuation_degree_bound_aux y j hy] at this
      exact one_ne_zero this
    · obtain ⟨j, rfl, rfl⟩ := k
      obtain ⟨j', rfl, rfl⟩ := k'
      refine ⟨fun z => ev (u z).derivation_compatibility_of_realizations (c.domain j') (c.ratio j' j),
        (hu.integral_of_derivation_valuation_bounds _ (c.ratio j' j)).2.mono Set.inter_subset_right, fun z hz => funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      exact c.ratio_mul ℂ (u z).derivation_compatibility_of_realizations j j' i hz.1 hz.2
    · obtain ⟨j, rfl, rfl⟩ := k
      have e : ∀ z, u (z + l) = u z := fun z => by
        rw [map_add, (AddMonoidHom.mem_ker).1 hl, add_zero]
      exact ⟨j, by ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e], by funext z; simp only [e]⟩
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, theta_pos_1⟩ := matrix_reduction_of_auxiliary_bounds.exists_aeval_compatible_specialization hΛ
  refine ⟨H, ϑ, aeval_mem_span_of_quotient_span, fun z => ?_⟩
  obtain ⟨j, hj⟩ := h_exists_61 z
  obtain ⟨d, d0, hd⟩ := theta_pos_1 _ _ ⟨j, rfl, rfl⟩ z hj
  have e : ϑ z j = d := by
    rw [hd, Pi.smul_apply, smul_eq_mul, valuation_degree_bound_aux z j hj, mul_one]
  refine ⟨j, hj, e ▸ d0.isUnit, fun i => ?_⟩
  rw [e, hd, Pi.smul_apply, smul_eq_mul]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_prime_ideal_condition_2
