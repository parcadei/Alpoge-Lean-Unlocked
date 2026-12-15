module
public import P.ProjectionZeroImp_M71341
public import P.ExistsWeightedFiberApproximation_M92514
public import P.DistLeOfObservableFamilyClose_M80661
public import P.GeneratedSublatticeMono_M24248
public import P.FinsetSumCharacterCongr_M50030
public import P.BoundedProjectionMono_M31825
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.LieRepresentationOfAdjointGeneration_M09290
import P.FinsetSumCharacterCongr_M81169
import P.MatrixBoundsOfEntrywiseApprox_M79006
import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem equivariant_family_restriction (hI : masked_coefficient_condition_1 w.toMaskedCoefficientBounds) {Γ h_arg_513 : Type} [Fintype Γ] [Fintype h_arg_513] (Θ : PadicComplexValuation L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (PadicComplexValuation L))
    (four_to_nine_index : (characteristic_locus → Γ) → w.W.M.F) (h_loc_23063 : Eqv four_to_nine_index) (h_ne_zero_772 : ∀ X, siegel_uniformization_1 X → mem_polar_cone_1 (four_to_nine_index X))
    {R D ε' ζ δ : ℝ}
    (hy₀ : ∀ X, siegel_uniformization_1 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (four_to_nine_index X) ≤ ε' ∧ isi_100 (exi_148 y₀) ≤ δ)
    (hζ : ∀ X, siegel_uniformization_1 X → isi_100 (four_to_nine_index X) ≤ ζ)
    (t : PadicComplexValuation L → (characteristic_locus → Γ × h_arg_513) → w.W.M.F) (ht : ∀ p, EquivariantFiltrationAssignment (t p))
    (htp : ∀ p E, siegel_uniformization_1 E → satisfies_masked_bounds w.toMaskedCoefficientBounds (t p E))
    (r : (p : PadicComplexValuation L) → (characteristic_locus → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, siegel_uniformization_1 G → mem_polar_cone_1 (r p G)) (γ ϱ : PadicComplexValuation L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ p), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      γ p ≤ (w.exists_alg_closed_valuation_extension p).b (four_to_nine_index X) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p (exi_114 X Rx) ⊞₂ r p G)))
    (h_loc_1054 : ∀ p ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ p), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      isi_100 (t p (exi_114 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ isi_100 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (sequence_index_bound : Fin N → characteristic_locus → Γ) (h_loc_7291 : Fin N → characteristic_locus → h_arg_513)
    (hU : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω))
    (I : Fin N → Finset prime_measure_index) (hIn : ∀ i, DependsOn (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (I i : Set prime_measure_index))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.LocalDivisorSpaces)
    (h_loc_21403 : ∀ p ∈ Ps, ν.n p = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i)))) :
    ∃ (y : Fin N → w.W.M.F) (x : PadicComplexValuation L → w.W.M.F), (∀ p ∈ Ps, 0 ≤ ϱ p) ∧
      (∀ i, w.IsRat (y i) R D) ∧ (∀ i, isi_100 (exi_148 (y i)) ≤ δ) ∧
      dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ε' + N * δ ∧
      isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ζ ∧ (∀ p, mem_polar_cone_1 (x p)) ∧
      (∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.exists_alg_closed_valuation_extension p).b (y i) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (x p))) ∧
      (∀ p ∈ Ps, isi_100 (x p) ≤ 3 * N * ϱ p) ∧
      (∀ p ∈ Ps, dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (x p)) (ν.n p) ≤ ϱ p) := by
  haveI : w.W.IsDense := w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  obtain ⟨h_loc_24473, h_finite_46⟩ := (joint_iff_marginals_and_independence (E := fun i => exi_114 (sequence_index_bound i) (h_loc_7291 i))).mp hU
  obtain ⟨y, hyR, h_loc_14963, hyp, hyb, hyo⟩ := exists_rational_uniform_approximation w four_to_nine_index h_loc_23063 h_ne_zero_772 hy₀ hN sequence_index_bound h_loc_7291 hU I hIn hId
  classical
  choose G J h_loc_12285 h_loc_17460 h_mem_1094 using fun p => finsupp_dual_coordinate_relation (Θ p) (Finset.univ.biUnion I)
  have h_loc_21509 : ∀ p, DependsOn (G p) (J p : Set prime_measure_index) := fun p => FiniteMeasureModels.depends_on_of_finite_support (h_mem_1094 p)
  have h_loc_20356 : DependsOn (fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω)) ((Finset.univ.biUnion I : Finset prime_measure_index) : Set prime_measure_index) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have h_ne_zero_631 : ∀ p, Indep (G p) fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω) := fun p =>
    indep_of_disjoint_supports (h_loc_21509 p) h_loc_20356 (h_loc_12285 p).symm
  have lift_compatibility_1 : ∀ p i, siegel_uniformization_1 (exi_114 (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (G p)) := fun p i =>
    uniform_pair_iff.mpr ⟨h_loc_24473 i, h_loc_17460 p, ((h_ne_zero_631 p).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have h_loc_18401 : ∀ p ∈ Ps, 0 ≤ ϱ p := by
    intro p hp
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (matrix_norm_nonneg _) (h_loc_1054 p hp (sequence_index_bound i0) (h_loc_7291 i0) (G p) (lift_compatibility_1 p i0)).2
  have hZT : ∀ α, observable_relation (exi_114 (sequence_index_bound α) (h_loc_7291 α)) (fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω)) := fun α ω ω' h => congrFun h α
  have hle_120 : ∀ p, Indep (fun ω α => exi_114 (sequence_index_bound α) (h_loc_7291 α) ω) (G p) := fun p => (h_ne_zero_631 p).symm
  let K : Fin N → Set w.W.M.F := fun α => {u | bou_100 (exi_114 (sequence_index_bound α) (h_loc_7291 α)) u ∧ mem_polar_cone_1 u}
  have hK : ∀ α, BoxCone (K α) := fun α =>
    ⟨⟨ProjectiveKobayashiChain.bounded_parameter_set_at_zero _, PrimeAverages.zero_mem_polar_cone⟩, fun c u hu => ⟨ModularMeasure_3.bounded_and_zero_smul hu.1 c,
      w.toMaskedCoefficientBounds.polar_cone_smul_add.2.2 c u hu.2⟩, fun u hu v wed_100 => ⟨ModularMeasure_3.exists_uniform_witt_bound_1 hu.1 wed_100.1,
      w.toMaskedCoefficientBounds.polar_cone_smul_add.2.1 u v hu.2 wed_100.2⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, mem_polar_cone_1 u ∧ bou_100 (exi_114 (sequence_index_bound α) (h_loc_7291 α)) u := fun α u hu => ⟨hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.W.M.F) ∈ K α := fun α => (hK α).zero
  have backward_orbit_weight_2 : ∀ p α, t p (exi_114 (sequence_index_bound α) (h_loc_7291 α)) ∈ K α := fun p α =>
    ⟨(ht p).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_24473 α), (ht p).preserved_under_nonneg_shift _ (h_loc_24473 α)⟩
  have h_le_7069 : ∀ α, four_to_nine_index (sequence_index_bound α) ∈ K α := fun α =>
    ⟨(h_loc_23063.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.mp (h_loc_24473 α)).1).mono (fun ω ω' h => congrArg Prod.fst h),
      h_ne_zero_772 _ (uniform_pair_iff.mp (h_loc_24473 α)).1⟩
  have h_mem_599 : prime_power_fiber_scaling_finset_sum (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.W.M.F)) = 0 := PrimeIndexedMeasures.finset_sum_character_zero fun _ _ => rfl
  have h_le_6827 : ∀ p, bou_100 (G p) (r p (G p)) := fun p => (hr p).exists_base_coordinates_of_galois_stable_line (h_loc_17460 p)
  have h_loc_8684 : ∀ p, mem_polar_cone_1 (r p (G p)) := fun p => hr0 p (G p) (h_loc_17460 p)
  have h_loc_20958 : ∀ p, bou_100 (G p) (0 : w.W.M.F) := fun p => (box_cone_and_is_closed_of_bounded_parameters _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have prime_measure_eq_1 : 0 ≤ ζ := le_trans (matrix_norm_nonneg _) (hζ _ (uniform_pair_iff.mp (h_loc_24473 i0)).1)
  have hb : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ζ := by
    have h := (independent_box_cone_estimate h_finite_46 (ResidueSums.indep_const_of_loc (Loc.wei_100 h_finite_46.1)) hK hKN (x := fun i => four_to_nine_index (sequence_index_bound i))
      (x' := fun _ => 0) h_le_7069 h0K (y := 0) (y' := 0) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _)).2.1
    simp only [h_mem_599, box_zero_eq_top, dist_self] at h
    have hs : ∑ i, dist (four_to_nine_index (sequence_index_bound i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (matrix_norm_nonneg _) (hζ _ (uniform_pair_iff.mp (h_loc_24473 i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun p => (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) ⊞₂ r p (G p), h_loc_18401, hyR, hyp, hyb,
    hb, ?_, ?_, ?_, ?_⟩
  · intro p
    exact w.toMaskedCoefficientBounds.polar_cone_smul_add.2.1 _ _ (independent_box_cone_estimate h_finite_46 (hle_120 p) hK hKN (x := fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i)))
      (x' := fun _ => 0) (backward_orbit_weight_2 p) h0K (h_le_6827 p) (h_loc_20958 p)).1 (h_loc_8684 p)
  · intro p hp i
    have h_lt_458 : (y i).mul_volume_ball_le_lintegral_of_circle_average = 0 := (hyR i).mean
    have h_loc_4603 : (four_to_nine_index (sequence_index_bound i)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (h_ne_zero_772 _ (uniform_pair_iff.mp (h_loc_24473 i)).1).mul_volume_ball_le_lintegral_of_circle_average
    have h_loc_20126 : (t p (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r p (G p)).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      (w.toMaskedCoefficientBounds.polar_cone_smul_add.2.1 _ _ (backward_orbit_weight_2 p i).2 (h_loc_8684 p)).mul_volume_ball_le_lintegral_of_circle_average
    have hlip := coordinate_dist_bound (w.exists_alg_closed_valuation_extension p) h_lt_458 h_loc_4603 (((w.exists_alg_closed_valuation_extension p).filtration_projection_properties
      (t p (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r p (G p)) 0).2.1)
    rw [(w.exists_alg_closed_valuation_extension p).dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero h_loc_20126] at hlip
    have hn := (h_loc_1054 p hp (sequence_index_bound i) (h_loc_7291 i) (G p) (lift_compatibility_1 p i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_loc_14963 i)
    have hm : dist (y i) (four_to_nine_index (sequence_index_bound i)) * isi_100 (t p (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r p (G p)) ≤ ε' * ϱ p :=
      mul_le_mul (h_loc_14963 i) hn (matrix_norm_nonneg _) hε
    have hg := hγ p hp (sequence_index_bound i) (h_loc_7291 i) (G p) (lift_compatibility_1 p i)
    have h1 : γ p - ε' * ϱ p ≤ (w.exists_alg_closed_valuation_extension p).b (y i) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r p (G p))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, bou_100 (fin_110 (I j)) (t p (exi_114 (sequence_index_bound j) (h_loc_7291 j))) := fun j =>
      (backward_orbit_weight_2 p j).1.mono (FiniteSetMeasure.trace_bound_observable_of_projection (hIn j))
    have hρ : bou_100 (fin_110 (J p)) (r p (G p)) := (h_le_6827 p).mono (FiniteSetMeasure.trace_bound_observable_of_projection (h_loc_21509 p))
    have hJI : ∀ j, Disjoint (J p) (I j) := fun j =>
      ((h_loc_12285 p).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact polar_cone_projection_bound hI p h_lt_458 (fun j => t p (exi_114 (sequence_index_bound j) (h_loc_7291 j))) I (fun j => htp p _ (h_loc_24473 j)) huf
      (fun j => (backward_orbit_weight_2 p j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (backward_orbit_weight_2 p j).2 (backward_orbit_weight_2 p j).1) (J p) (r p (G p))
      hρ (h_loc_8684 p) Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro p hp
    have hsum := (independent_box_cone_estimate h_finite_46 (hle_120 p) hK hKN (x := fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) (x' := fun _ => 0)
      (backward_orbit_weight_2 p) h0K (h_le_6827 p) (h_loc_20958 p)).2.1
    simp only [h_mem_599, box_zero_eq_top] at hsum
    have bounded_field_representation_one : ∀ i, dist (t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) 0 ^ 2 ≤ ϱ p ^ 2 := by
      intro i
      have hi : Indep (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (G p) := (h_ne_zero_631 p).symm.mono (hZT i) (fun ω ω' h => h)
      have h_le_4111 : mem_polar_cone_1 (0 : w.W.M.F) := PrimeAverages.zero_mem_polar_cone
      have h2 := (polar_cone_of_indep (x := t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) (x' := 0)
        (y := r p (G p)) (y' := 0) hi (hKN i _ (backward_orbit_weight_2 p i)).1 h_le_4111 (by rw [box_zero_eq_top]; exact (hKN i _ (backward_orbit_weight_2 p i)).1)
        (backward_orbit_weight_2 p i).1 (box_cone_and_is_closed_of_bounded_parameters _).1.zero (h_le_6827 p) (h_loc_20958 p)).1
      simp only [box_zero_eq_top] at h2
      have hn := (h_loc_1054 p hp (sequence_index_bound i) (h_loc_7291 i) (G p) (lift_compatibility_1 p i)).1
      have hn2 : dist (t p (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
        pow_le_pow_left₀ (matrix_norm_nonneg _) hn 2
      nlinarith [sq_nonneg (dist (r p (G p)) 0)]
    have rea_104 : dist (r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
      pow_le_pow_left₀ (matrix_norm_nonneg _) (h_loc_1054 p hp (sequence_index_bound i0) (h_loc_7291 i0) (G p) (lift_compatibility_1 p i0)).2 2
    have hs : ∑ i, dist (t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) 0 ^ 2 ≤ N * ϱ p ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => bounded_field_representation_one i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : isi_100 ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) ⊞₂ r p (G p)) ^ 2 ≤
        (3 * N * ϱ p) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) ⊞₂ r p (G p)) 0 ^ 2 =
          ∑ i, dist (t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) 0 ^ 2 + dist (r p (G p)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ p ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ p) ^ 2 = 9 * (N ^ 2 * ϱ p ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := h_loc_18401 p hp; positivity) |>.2
  · intro p hp
    have h_le_5949 := (independent_box_cone_estimate h_finite_46 (hle_120 p) hK hKN (x := fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) (x' := fun _ => 0)
      (backward_orbit_weight_2 p) h0K (h_le_6827 p) (h_loc_20958 p)).1
    have h_mem_1883 : bou_100 (fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω)) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t p (exi_114 (sequence_index_bound i) (h_loc_7291 i))) :=
      (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun i _ => (backward_orbit_weight_2 p i).1.mono (hZT i)
    have hc := (indep_dist_and_assoc (hle_120 p) h_le_5949 h_mem_1883 (h_le_6827 p) (h_loc_20958 p)).1
    rw [box_zero_eq_top] at hc
    rw [h_loc_21403 p hp]
    refine le_trans ((w.exists_alg_closed_valuation_extension p).filtration_projection_properties _ _).1 ?_
    rw [normalize_eq_self_of_zero (w.toMaskedCoefficientBounds.polar_cone_smul_add.2.1 _ _ h_le_5949 (h_loc_8684 p)).mul_volume_ball_le_lintegral_of_circle_average, normalize_eq_self_of_zero h_le_5949.mul_volume_ball_le_lintegral_of_circle_average, hc]
    exact (h_loc_1054 p hp (sequence_index_bound i0) (h_loc_7291 i0) (G p) (lift_compatibility_1 p i0)).2

end com_125.Field.Quantitative_1
