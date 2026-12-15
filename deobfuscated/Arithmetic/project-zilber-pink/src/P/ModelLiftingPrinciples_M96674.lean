module
public import P.DegreeNonnegOfRankZero_M60457
import P.TendstoDistLift_M87716
import P.ExistsFixedTripotentOfIdempotent_M43079
import P.EventuallyOneLeScale_M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone PrimeMetricCones
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

section ScaledFiltrationCompatibility
variable (u : ℕ → ℕ)

private abbrev model_lifting_principles_1 (i : ℕ) : ScaleStepHypotheses S.A := exp_bound_of_based_comparison S.A (u i)

variable {S u}

private def uniform_derivation_property (q : ∀ i, prime_index_space S.A (u i)) (n : S.TorusCoordinateRealization) : Prop := ∀ i ℓ, (q i).exists_geometric_bound_of_generators ℓ = n i ℓ.1

private theorem torus_gap_eq_scaled_dist_sq {q q' : ∀ i, prime_index_space S.A (u i)} {n n' : S.TorusCoordinateRealization} (h : uniform_derivation_property q n) (h' : uniform_derivation_property q' n')
    (i : ℕ) : S.torus_coordinate_gap u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [torus_coordinate_gap, mul_pow, sq_abs, prime_index_space.frame_dist_sq_eq_integral, ← Finset.sum_coe_sort, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, h' i ℓ, exists_integral_eigenvalue_bound]; ring

private theorem residual_independence_factorization {q : ∀ i, prime_index_space S.A (u i)} {n : S.TorusCoordinateRealization} (h : uniform_derivation_property q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      prime_index_space.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [prime_index_space.b, ← Finset.sum_coe_sort, div_mul_eq_div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, exists_integral_eigenvalue_bound]; ring

private theorem uniform_derivation : uniform_derivation_property (S := S) (u := u) (fun _ => .exists_valuation_adapted_coordinates) fun _ _ => ProjectiveKobayashiChain.o := fun _ _ => rfl

private theorem exists_residue_approximation (q : ∀ i, prime_index_space S.A (u i)) :
    ∃ n : S.TorusCoordinateRealization, uniform_derivation_property q n ∧ ∀ i ℓ, (S.A.pl ℓ).compact_chart_density_gluing (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ ultrametric_theta_torsion_criterion (u i) then (q i).exists_geometric_bound_of_generators ⟨ℓ, h⟩ else ProjectiveKobayashiChain.o,
    fun i ℓ => by simp [ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [prime_index_space.chart_gluing_eq_zero (q i) ⟨ℓ, h⟩, (S.A.pl ℓ).map_origin_eq_zero]

private theorem torus_sequence_of_chart_vanishing {q : FermionicVacuumRelations S (S.model_lifting_principles_1 u)} {n : S.TorusCoordinateRealization} (h : uniform_derivation_property q.val n)
    (compact_chart_density_gluing : ∀ i ℓ, (S.A.pl ℓ).compact_chart_density_gluing (n i ℓ) = 0) : S.torus_sequence_condition u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨compact_chart_density_gluing, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [torus_gap_eq_scaled_dist_sq h uniform_derivation]
  exact pow_le_pow_left₀ (by positivity) hi 2

private def torus_sequence_condition.pre {n : S.TorusCoordinateRealization} (h : S.torus_sequence_condition u n) : FermionicVacuumRelations S (S.model_lifting_principles_1 u) where
  val i := prime_index_space.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1
  bdd := by
    obtain ⟨C, hC⟩ := h.2
    refine ⟨√C, hC.mono fun i hi => ?_⟩
    rw [torus_gap_eq_scaled_dist_sq (q := fun i => prime_index_space.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1) (fun _ _ => rfl)
      uniform_derivation] at hi
    exact (le_abs_self _).trans (Real.abs_le_sqrt hi)

open Classical in
private def torus_two_point_test (n : S.TorusCoordinateRealization) : TwoPointTestFunction S (S.model_lifting_principles_1 u) :=
  if h : S.torus_sequence_condition u n then pointed_metric_ultralimit.mk h.pre else pointed_metric_ultralimit.mk FermionicVacuumRelations.exists_valuation_adapted_coordinates

private theorem diagonal_eq_ultralimit {q : FermionicVacuumRelations S (S.model_lifting_principles_1 u)} {n : S.TorusCoordinateRealization} (h : uniform_derivation_property q.val n) (hn : S.torus_sequence_condition u n) :
    torus_two_point_test n = pointed_metric_ultralimit.mk q := by
  simp only [torus_two_point_test, hn, ↓reduceDIte]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => prime_index_space.ext fun ℓ => (h i ℓ).symm)

private theorem metric_limit_realization (H : ∀ᶠ i in (R.U : Filter ℕ), (S.model_lifting_principles_1 u i).EquivariantRadialContraction) :
    MetricLimitRealization u (hadamard_action H) torus_two_point_test where
  surj p := by
    obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
    obtain ⟨n, hq, compact_chart_density_gluing⟩ := exists_residue_approximation q.val
    exact ⟨n, torus_sequence_of_chart_vanishing hq compact_chart_density_gluing, diagonal_eq_ultralimit hq (torus_sequence_of_chart_vanishing hq compact_chart_density_gluing)⟩
  dist_eq_sqrt_sum_sq n n' hn hn' := by
    rw [diagonal_eq_ultralimit (q := hn.pre) (fun _ _ => rfl) hn, diagonal_eq_ultralimit (q := hn'.pre) (fun _ _ => rfl) hn']
    exact ((pointed_metric_ultralimit.tendsto_dist_lift hn.pre hn'.pre).pow 2).congr fun i =>
      (torus_gap_eq_scaled_dist_sq (q := hn.pre.val) (q' := hn'.pre.val) (fun _ _ => rfl) (fun _ _ => rfl) i).symm
  invariant_siegel_family_comparison_2 g n hn := by
    have hc : uniform_derivation_property (hn.pre.aeval_preserves_congruence g).val fun i ℓ => g i • n i ℓ := fun _ _ => rfl
    have hg := torus_sequence_of_chart_vanishing hc fun i ℓ => (S.A.density_smul ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hg, ?_⟩
    change g • torus_two_point_test n = torus_two_point_test _
    rw [diagonal_eq_ultralimit (q := hn.pre) (fun _ _ => rfl) hn, diagonal_eq_ultralimit hc hg]
    exact ultralimit_mk_action g _
  submodule_limit_compatibility x y hy := by
    obtain ⟨-, hb, hx⟩ := hy
    have hc : uniform_derivation_property (vacuum_relations_of_parameter H ⟨y, hb⟩).val
        fun i ℓ => (S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := torus_sequence_of_chart_vanishing hc fun i ℓ => ((S.A.pl ℓ).filtration_projection_properties _ 0).2.1
    refine ⟨hn, ?_⟩
    change encode_integral_pair H x.1 = _
    rw [hx, diagonal_eq_ultralimit hc hn]
    exact ultralimit_map_mk_1 H _
  tendsto_of_limit_model x y n hy hn := by
    obtain ⟨-, hb, hx⟩ := hy
    change Tendsto _ _ (𝓝 (two_point_test_value x.1 (torus_two_point_test n)))
    rw [hx, diagonal_eq_ultralimit (q := hn.pre) (fun _ _ => rfl) hn]
    exact (tendsto_rescaled_pairing H ⟨y, hb⟩ hn.pre).congr fun i =>
      (residual_independence_factorization (q := hn.pre.val) (fun _ _ => rfl) (y i) i).symm

end ScaledFiltrationCompatibility

theorem radial_contraction_and_limit_realization (u : ℕ → ℕ) :
    ∃ v : S.HadamardAction, ∃ pt : S.TorusCoordinateRealization → v.B, (PadicComplexValuation.fin u).AffineRelationSystem R → v.EquivariantRadialContraction ∧ MetricLimitRealization u v pt := by
  by_cases ok : (PadicComplexValuation.fin u).AffineRelationSystem R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.model_lifting_principles_1 u i).EquivariantRadialContraction :=
      ok.1.mono fun i hi => equivariant_radial_contraction_of_two_le S.A hi
    exact ⟨hadamard_action H, torus_two_point_test, fun _ => ⟨equivariant_radial_contraction H, metric_limit_realization H⟩⟩
  · exact ⟨hadamard_action (T := fun _ => exp_bound_of_based_comparison S.A 2) (.of_forall fun _ => equivariant_radial_contraction_of_two_le S.A le_rfl),
      fun _ => pointed_metric_ultralimit.mk FermionicVacuumRelations.exists_valuation_adapted_coordinates, fun h => absurd h ok⟩
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
