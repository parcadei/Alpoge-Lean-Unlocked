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

private theorem uniform_derivation_property.torus_gap_eq_scaled_dist_sq {q q' : ∀ i, prime_index_space S.A (u i)} {n n' : S.TorusCoordinateRealization} (h : uniform_derivation_property q n) (h' : uniform_derivation_property q' n')
    (i : ℕ) : S.torus_coordinate_gap u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [RealScaleEstimates.abs_inv_mul_eq_div, div_pow, prime_index_space.frame_dist_sq_eq_integral, torus_coordinate_gap, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', exists_integral_eigenvalue_bound]
  ring

private theorem uniform_derivation_property.residual_independence_factorization {q : ∀ i, prime_index_space S.A (u i)} {n : S.TorusCoordinateRealization} (h : uniform_derivation_property q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      prime_index_space.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [prime_index_space.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, exists_integral_eigenvalue_bound]
  ring

private theorem uniform_derivation : uniform_derivation_property (S := S) (u := u) (fun _ => .exists_valuation_adapted_coordinates) fun _ _ => ProjectiveKobayashiChain.o := fun _ _ => rfl

private theorem uniform_derivation_property.torus_sequence_of_vanishing {q : FermionicVacuumRelations S (S.model_lifting_principles_1 u)} {n : S.TorusCoordinateRealization} (h : uniform_derivation_property q.val n)
    (compact_chart_density_gluing : ∀ i ℓ, (S.A.pl ℓ).compact_chart_density_gluing (n i ℓ) = 0) : S.torus_sequence_condition u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨compact_chart_density_gluing, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.torus_gap_eq_scaled_dist_sq uniform_derivation]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem torus_sequence_condition.exists_uniform_derivation {n : S.TorusCoordinateRealization} (h : S.torus_sequence_condition u n) : ∃ q : FermionicVacuumRelations S (S.model_lifting_principles_1 u), uniform_derivation_property q.val n := by
  obtain ⟨compact_chart_density_gluing, C, hC⟩ := h
  have coords : uniform_derivation_property (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => compact_chart_density_gluing i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.torus_gap_eq_scaled_dist_sq uniform_derivation] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def torus_two_point_test (n : S.TorusCoordinateRealization) : TwoPointTestFunction S (S.model_lifting_principles_1 u) :=
  if h : S.torus_sequence_condition u n then pointed_metric_ultralimit.mk h.exists_uniform_derivation.choose else pointed_metric_ultralimit.mk FermionicVacuumRelations.exists_valuation_adapted_coordinates

private theorem uniform_derivation_property.diagonal_eq_ultralimit {q : FermionicVacuumRelations S (S.model_lifting_principles_1 u)} {n : S.TorusCoordinateRealization} (h : uniform_derivation_property q.val n) (hn : S.torus_sequence_condition u n) :
    torus_two_point_test n = pointed_metric_ultralimit.mk q := by
  rw [torus_two_point_test, dite_eq_left hn]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => prime_index_space.ext fun ℓ => (hn.exists_uniform_derivation.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem exists_residue_approximation (q : ∀ i, prime_index_space S.A (u i)) :
    ∃ n : S.TorusCoordinateRealization, uniform_derivation_property q n ∧ ∀ i ℓ, (S.A.pl ℓ).compact_chart_density_gluing (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ ultrametric_theta_torsion_criterion (u i) then (q i).exists_geometric_bound_of_generators ⟨ℓ, h⟩ else ProjectiveKobayashiChain.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).chart_gluing_eq_zero ⟨ℓ, h⟩, (S.A.pl ℓ).map_origin_eq_zero]

private theorem metric_limit_realization (H : ∀ᶠ i in (R.U : Filter ℕ), (S.model_lifting_principles_1 u i).EquivariantRadialContraction) :
    MetricLimitRealization u (hadamard_action H) torus_two_point_test where
  surj p := by
    obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
    obtain ⟨n, h, compact_chart_density_gluing⟩ := exists_residue_approximation q.val
    exact ⟨n, h.torus_sequence_of_vanishing compact_chart_density_gluing, h.diagonal_eq_ultralimit (h.torus_sequence_of_vanishing compact_chart_density_gluing)⟩
  dist_eq_sqrt_sum_sq n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.exists_uniform_derivation
    obtain ⟨q', h'⟩ := hn'.exists_uniform_derivation
    rw [h.diagonal_eq_ultralimit hn, h'.diagonal_eq_ultralimit hn']
    exact ((pointed_metric_ultralimit.tendsto_dist_lift q q').pow 2).congr fun i => (h.torus_gap_eq_scaled_dist_sq h' i).symm
  invariant_siegel_family_comparison_2 g n hn := by
    obtain ⟨q, h⟩ := hn.exists_uniform_derivation
    have h' : uniform_derivation_property (q.aeval_preserves_congruence g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.torus_sequence_of_vanishing fun i ℓ => (S.A.density_smul ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.diagonal_eq_ultralimit hn, h'.diagonal_eq_ultralimit hn']
    exact ultralimit_mk_action g q
  submodule_limit_compatibility x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : uniform_derivation_property (vacuum_relations_of_parameter H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).exists_fixed_tripotent_of_idempotent (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.torus_sequence_of_vanishing fun i ℓ => ((S.A.pl ℓ).filtration_projection_properties _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.diagonal_eq_ultralimit hn]
    exact (congrArg (encode_integral_pair H) e).trans (ultralimit_map_mk_1 H ⟨y, b⟩)
  tendsto_of_limit_model x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.exists_uniform_derivation
    rw [h.diagonal_eq_ultralimit hn]
    change Tendsto _ _ (𝓝 (two_point_test_value x.1 (pointed_metric_ultralimit.mk q)))
    rw [e]
    exact (tendsto_rescaled_pairing H ⟨y, b⟩ q).congr fun i => (h.residual_independence_factorization (y i) i).symm
end ScaledFiltrationCompatibility

theorem radial_contraction_and_limit_realization (u : ℕ → ℕ) :
    ∃ v : S.HadamardAction, ∃ pt : S.TorusCoordinateRealization → v.B, (PadicComplexValuation.fin u).AffineRelationSystem R → v.EquivariantRadialContraction ∧ MetricLimitRealization u v pt := by
  by_cases h : (PadicComplexValuation.fin u).AffineRelationSystem R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.model_lifting_principles_1 u i).EquivariantRadialContraction := h.1.mono fun i hi => equivariant_radial_contraction_of_two_le S.A hi
    exact ⟨hadamard_action H, torus_two_point_test, fun _ => ⟨equivariant_radial_contraction H, metric_limit_realization H⟩⟩
  · let : Had_100 PUnit := { exists_midpoint := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarieties_1 PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, modular_matrix_entry := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
