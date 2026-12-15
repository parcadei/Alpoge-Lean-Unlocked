module
public import P.FiniteSetWithZeroAndFinset_M32238
public import P.DistLeOfApproxMinimizers_M35738

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace coprime_power_twist_height_bound
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (ν : A.LocalDivisorSpaces) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : configuration_permutation_subgroup prime_measure_index) : A.LocalDivisorSpaces :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.density_smul ℓ g _).1.trans (ν.compact_chart_density_gluing ℓ)⟩
def weighted_sum_on_count_fibre (s : Finset (Fin B)) : A.LocalDivisorSpaces := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.compact_chart_density_gluing⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ

theorem log_prime_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem log_bound_add_nonneg (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (log_prime_nonneg ℓ)

theorem size_invariant_under_permutation (g : configuration_permutation_subgroup prime_measure_index) (i : Fin B) : size (move ν g) c i = size ν c i := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  show dist (g • ν.n ℓ) ProjectiveKobayashiChain.o * _ = _
  conv_lhs => rw [← (A.density_smul ℓ g (ν.n ℓ)).2]
  rw [_root_.dist_smul]

theorem filtered_generator_evaluation : weighted_sum_on_count_fibre ν c .univ = ν := by
  cases ν
  simp [weighted_sum_on_count_fibre]

theorem local_divisor_weight_invariant (g : configuration_permutation_subgroup prime_measure_index) (hy : A.type_a_weight_parity_condition y) : d.local_divisor_weight (move ν g) (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = d.local_divisor_weight ν y := by
  simp only [SubspaceDegree.local_divisor_weight, move, d.degree_invariant_of_weight_parity g hy, (A.action_equivariant_and_weight_invariant _ g y y _).2]

theorem local_divisor_invariant {g : configuration_permutation_subgroup prime_measure_index} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.type_a_weight_parity_condition y) :
    d.local_divisor_weight ν (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = d.local_divisor_weight ν y := by
  simp only [SubspaceDegree.local_divisor_weight, d.degree_invariant_of_weight_parity g hy]
  refine congrArg (d.D y - ·) (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  conv_lhs => rw [← h ℓ hℓ]
  rw [(A.action_equivariant_and_weight_invariant ℓ g y y _).2]

theorem scale_radius_preserved (g : configuration_permutation_subgroup prime_measure_index) {δ R : ℝ} (h : scale_radius_condition_1 y δ R) : scale_radius_condition_1 (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [A.toNormalizedMeasureAction.action_step, A.toNormalizedMeasureAction.action_step, h1 a]
  · rw [A.toNormalizedMeasureAction.action_step, h2]
    exact int_102.Hom.app_top _
  · rw [A.toNormalizedMeasureAction.action_step, h3 a ha]
    exact int_102.Hom.app_bot _

theorem action_preserves_valuation_ideal (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) : (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = A.toNormalizedMeasureAction.aeval_preserves_congruence g y.exists_maximal_ideal_of_valuation := by
  show (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).represents_ultralimit_scalar_action (-(A.toNormalizedMeasureAction.aeval_preserves_congruence g y).mul_volume_ball_le_lintegral_of_circle_average) = _
  rw [A.toNormalizedMeasureAction.projection_coloring_invariant, ← A.toNormalizedMeasureAction.permutation_scalar_action]
  rfl

theorem norm_action_invariant (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) : isi_100 (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := by
  rw [action_preserves_valuation_ideal]
  show dist _ 0 = dist _ 0
  conv_lhs => rw [← A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement g]
  exact (A.toNormalizedMeasureAction.isometry_configuration_permutation g).dist_eq _ _

theorem local_difference_le_dist_mul (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation * dist (ν.n ℓ) ProjectiveKobayashiChain.o := by
  have h := ((A.pl ℓ).filtration_projection_properties y z).2.2.2.2 (ν.n ℓ) ProjectiveKobayashiChain.o (ν.compact_chart_density_gluing ℓ) (A.pl ℓ).map_origin_eq_zero
  rw [(A.pl ℓ).base_value_eq_zero, (A.pl ℓ).base_value_eq_zero, sub_self, sub_zero] at h
  exact le_of_abs_le h

theorem neg_local_divisor_weight_le (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.type_a_weight_parity_condition y) :
    -d.local_divisor_weight (weighted_sum_on_count_fibre ν c s) y ≤ B * a * isi_100 y.exists_maximal_ideal_of_valuation := by
  have tot : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_sum fun i _ => (ha i : size ν c i ≤ a)).trans (by simp)
  have theta_addition_condition_of_plane_curve : ∀ ℓ ∈ (weighted_sum_on_count_fibre ν c s).supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      isi_100 y.exists_maximal_ideal_of_valuation * (dist (ν.n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ) := fun ℓ _ => by
    nlinarith [le_of_abs_le ((A.pl ℓ).abs_coordinate_le_mul_dist y (ν.n ℓ)), log_prime_nonneg ℓ]
  have sub : ∑ ℓ ∈ (weighted_sum_on_count_fibre ν c s).supp, dist (ν.n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ ≤ B * a :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ℓ _ _ => mul_nonneg dist_nonneg (log_prime_nonneg ℓ)).trans tot
  have := Finset.sum_le_sum theta_addition_condition_of_plane_curve
  rw [← Finset.mul_sum] at this
  simp only [SubspaceDegree.local_divisor_weight, weighted_sum_on_count_fibre] at *
  nlinarith [d.degree_nonneg_of_rank_zero hy, matrix_norm_nonneg y.exists_maximal_ideal_of_valuation]

theorem fiber_weight_eq_filtered_prime_sum (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c .univ) Λ y - exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  simp only [exists_bounded_degree_map, SubspaceDegree.local_divisor_weight, weighted_sum_on_count_fibre, Finset.mem_univ, Finset.filter_true_of_mem fun _ _ => trivial,
    Finset.mem_erase, and_true]
  rw [← Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)]
  ring

theorem weighted_fibre_sum_difference (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c .univ) Λ y - exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c (Finset.univ.erase i)) Λ y) -
      (exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c .univ) Λ z - exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation := by
  rw [fiber_weight_eq_filtered_prime_sum, fiber_weight_eq_filtered_prime_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ℓ ∈ ν.supp with c ℓ = i, dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation * (dist (ν.n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ) :=
        Finset.sum_le_sum fun ℓ _ => by
          have := mul_le_mul_of_nonneg_left (local_difference_le_dist_mul ν ℓ y z) (log_prime_nonneg ℓ)
          linarith
    _ = size ν c i * dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation := by rw [size, ← Finset.mul_sum, mul_comm]
    _ ≤ a * dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation := mul_le_mul_of_nonneg_right (ha i) dist_nonneg

theorem trace_span_antitone {I J : Finset prime_measure_index} (h : I ⊆ J) : trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound J) ≤ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n.1, h n.2⟩

theorem trace_span_bi_union_action {I : Fin B → Finset prime_measure_index} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : configuration_permutation_subgroup prime_measure_index} (hg : g ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (s.biUnion I))) (hy : A.type_a_weight_parity_condition y) :
    exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c s) Λ (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c s) Λ y := by
  have fix : ∀ ℓ ∈ (weighted_sum_on_count_fibre ν c s).supp, g • (weighted_sum_on_count_fibre ν c s).n ℓ = (weighted_sum_on_count_fibre ν c s).n ℓ := fun ℓ hℓ => by
    obtain ⟨hℓ, hs⟩ := Finset.mem_filter.1 hℓ
    exact fixed ℓ hℓ g (trace_span_antitone (Finset.subset_biUnion_of_mem I hs) hg)
  simp only [exists_bounded_degree_map, local_divisor_invariant d _ fix hy, norm_action_invariant]

theorem exists_lipschitz_remainder [NeZero B] {I : Fin B → Finset prime_measure_index} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.measure_bound_condition C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ FiniteSetWithZeroAndFinset A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.local_divisor_weight ν z ≤ Λ / 2 * isi_100 z.exists_maximal_ideal_of_valuation ^ 2 + ε + B * a * t := by
  have ha0 : 0 ≤ a := (log_bound_add_nonneg ν c 0).trans (ha 0)
  have up : ∀ s, ∀ y ∈ FiniteSetWithZeroAndFinset A δ (r * δ), exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c s) Λ y ≤ B * a * isi_100 y.exists_maximal_ideal_of_valuation := fun s y
      hy => by
    have := neg_local_divisor_weight_le d ν c ha s hy.1
    simp only [exists_bounded_degree_map]
    nlinarith [matrix_norm_nonneg y.exists_maximal_ideal_of_valuation]
  obtain ⟨y, hy, hmax, q, hq, hdist⟩ := configuration_smul_mem (X := A.M.F)
    ⟨0, fun g => (A.toNormalizedMeasureAction.smul_eq_left_mul_matrix g 0).trans (A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement g)⟩ hI ⟨z, hz⟩
    (π := Mri_100.exists_maximal_ideal_of_valuation) (fun g y hy => by
      rw [A.toNormalizedMeasureAction.smul_eq_left_mul_matrix]
      exact ⟨hy.1.aeval_preserves_congruence g, scale_radius_preserved g hy.2⟩)
    (fun g y => by rw [A.toNormalizedMeasureAction.smul_eq_left_mul_matrix, A.toNormalizedMeasureAction.smul_eq_left_mul_matrix, action_preserves_valuation_ideal]) hΛ hε ha0
    (Ψ := fun s => exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c s) Λ)
    (fun s => ⟨⟨B * a * (r * δ), by
        rintro _ ⟨y, hy, rfl⟩
        exact (up s y hy).trans (mul_le_mul_of_nonneg_left
          (norm_le_of_filtration (pairing_singleton_eq_integral A) (hδ.le.trans hr) hy.2) (by positivity))⟩,
      fun y hy w hw => by
        obtain ⟨u, hu, hle⟩ := exists_finite_ball_approximation d (weighted_sum_on_count_fibre ν c s) hC hδ hΛ.le hr hy hw
        exact ⟨u, hu, by linarith⟩⟩)
    (fun s g hg y hy => by rw [A.toNormalizedMeasureAction.smul_eq_left_mul_matrix]; exact trace_span_bi_union_action d ν c fixed Λ s hg hy.1)
    (fun i y _ w _ => weighted_fibre_sum_difference d ν c ha Λ i y w)
  have q0 : q.exists_maximal_ideal_of_valuation = 0 := A.fixed_point_component_zero q fun g => (A.toNormalizedMeasureAction.smul_eq_left_mul_matrix g q).symm.trans (hq g)
  have h_loc_16677 : isi_100 y.exists_maximal_ideal_of_valuation ≤ dist y.exists_maximal_ideal_of_valuation q := by
    have := Mri_100.dist_normalize_le_of_zero (pairing_singleton_eq_integral A) y.exists_maximal_ideal_of_valuation q
    rwa [Mri_100.valuation_projection_idem (pairing_singleton_eq_integral A), q0] at this
  refine ⟨isi_100 y.exists_maximal_ideal_of_valuation, ?_, ?_⟩
  · rw [← Fintype.card_fin B]
    exact (pow_le_pow_left₀ (matrix_norm_nonneg _) h_loc_16677 2).trans hdist
  · have h1 := hmax z hz
    have h2 := up .univ y hy
    simp only [exists_bounded_degree_map, filtered_generator_evaluation] at h1 h2
    nlinarith [matrix_norm_nonneg y.exists_maximal_ideal_of_valuation]

end coprime_power_twist_height_bound
end Ari_102
