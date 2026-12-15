module

public import P.ProjectionZeroImp_M08508
public import P.ExistsWeightedFiberApproximation_M11466
public import P.DistLeOfObservableFamilyClose_M80661
public import P.ProjectionColoringZeroOfComponents_M05730
public import P.FinsetSumCharacterCongr_M50030
public import P.BoundedProjectionMono_M86157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable (w : FlatUltrafilterModel)

theorem equivariant_family_restriction (hI : masked_coefficient_condition_1 w.A) {Γ h_arg_513 : Type} [Fintype Γ] [Fintype h_arg_513] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (four_to_nine_index : (characteristic_locus → Γ) → w.A.M.F) (h_loc_23063 : Eqv four_to_nine_index) (h_ne_zero_772 : ∀ X, siegel_uniformization_1 X → (four_to_nine_index X).mul_volume_ball_le_lintegral_of_circle_average = 0)
    {R D ε' ζ : ℝ}
    (hy₀ : ∀ X, siegel_uniformization_1 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (four_to_nine_index X) ≤ ε') (hζ : ∀ X, siegel_uniformization_1 X → isi_100 (four_to_nine_index X) ≤ ζ)
    (t : Nat.Primes → (characteristic_locus → Γ × h_arg_513) → w.A.M.F) (ht : ∀ P, EquivariantFiltrationAssignment (t P))
    (htp : ∀ P E, siegel_uniformization_1 E → satisfies_masked_bounds w.A (t P E))
    (r : (P : Nat.Primes) → (characteristic_locus → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, siegel_uniformization_1 G → (r P G).mul_volume_ball_le_lintegral_of_circle_average = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ P), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      γ P ≤ (w.A.pl P).b (four_to_nine_index X) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (t P (exi_114 X Rx) ⊞₂ r P G)))
    (h_loc_1054 : ∀ P ∈ Ps, ∀ (X : characteristic_locus → Γ) (Rx : characteristic_locus → h_arg_513) (G : characteristic_locus → Θ P), siegel_uniformization_1 (exi_114 (exi_114 X Rx) G) →
      isi_100 (t P (exi_114 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ isi_100 (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (sequence_index_bound : Fin N → characteristic_locus → Γ) (h_loc_7291 : Fin N → characteristic_locus → h_arg_513)
    (hU : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω))
    (I : Fin N → Finset prime_measure_index) (hIn : ∀ i, DependsOn (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (I i : Set prime_measure_index))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A)
    (h_loc_21403 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i)))) :
    ∃ (y : Fin N → w.A.M.F) (x : Nat.Primes → w.A.M.F), (∀ P ∈ Ps, 0 ≤ ϱ P) ∧
      (∀ i, IsRat w.d (y i) R D) ∧
      dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ε' ∧
      isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ζ ∧ (∀ P, (x P).mul_volume_ball_le_lintegral_of_circle_average = 0) ∧
      (∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (x P))) ∧
      (∀ P ∈ Ps, isi_100 (x P) ≤ 3 * N * ϱ P) ∧
      (∀ P ∈ Ps, dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (x P)) (ν.n P) ≤ ϱ P) := by
  obtain ⟨h_loc_24473, h_finite_46⟩ := (joint_iff_marginals_and_independence (E := fun i => exi_114 (sequence_index_bound i) (h_loc_7291 i))).mp hU
  obtain ⟨y, hyR, h_loc_14963, hyb, hyo⟩ := exists_rational_uniform_approximation w four_to_nine_index h_loc_23063 h_ne_zero_772 hy₀ hN sequence_index_bound h_loc_7291 hU I hIn hId
  classical
  choose G J h_loc_12285 h_loc_17460 h_mem_1094 using fun P => finsupp_dual_coordinate_relation (Θ P) (Finset.univ.biUnion I)
  have h_loc_21509 : ∀ P, DependsOn (G P) (J P : Set prime_measure_index) := fun P => FiniteMeasureModels.depends_on_of_finite_support (h_mem_1094 P)
  have h_loc_20356 : DependsOn (fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω)) ((Finset.univ.biUnion I : Finset prime_measure_index) : Set prime_measure_index) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have h_ne_zero_631 : ∀ P, Indep (G P) fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω) := fun P =>
    indep_of_disjoint_supports (h_loc_21509 P) h_loc_20356 (h_loc_12285 P).symm
  have lift_compatibility_1 : ∀ P i, siegel_uniformization_1 (exi_114 (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (G P)) := fun P i =>
    uniform_pair_iff.mpr ⟨h_loc_24473 i, h_loc_17460 P, ((h_ne_zero_631 P).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have h_loc_18401 : ∀ P ∈ Ps, 0 ≤ ϱ P := by
    intro P hP
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (matrix_norm_nonneg _) (h_loc_1054 P hP (sequence_index_bound i0) (h_loc_7291 i0) (G P) (lift_compatibility_1 P i0)).2
  have hZT : ∀ α, observable_relation (exi_114 (sequence_index_bound α) (h_loc_7291 α)) (fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω)) := fun α ω ω' h => congrFun h α
  have hle_120 : ∀ P, Indep (fun ω α => exi_114 (sequence_index_bound α) (h_loc_7291 α) ω) (G P) := fun P => (h_ne_zero_631 P).symm
  let K : Fin N → Set w.A.M.F := fun α => {u | bou_100 (exi_114 (sequence_index_bound α) (h_loc_7291 α)) u ∧ u.mul_volume_ball_le_lintegral_of_circle_average = 0}
  have hK : ∀ α, BoxCone (K α) := fun α =>
    ⟨⟨(box_cone_and_is_closed_of_bounded_parameters _).1.zero, Mri_100.projection_eq_zero_of_galois⟩, fun c u hu => ⟨(box_cone_and_is_closed_of_bounded_parameters _).1.smul c u hu.1, by
      rw [Mri_100.residue_weight_eq_succ, hu.2, mul_zero]⟩, fun u hu v wed_100 => ⟨(box_cone_and_is_closed_of_bounded_parameters _).1.box u hu.1 v wed_100.1, by
      rw [Mri_100.filtration_sum_projection, hu.2, wed_100.2, add_zero]⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, mem_polar_cone_1 u ∧ bou_100 (exi_114 (sequence_index_bound α) (h_loc_7291 α)) u := fun α u hu => ⟨mem_polar_cone_of_action_eq_zero hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.A.M.F) ∈ K α := fun α => (hK α).zero
  have backward_orbit_weight_2 : ∀ P α, t P (exi_114 (sequence_index_bound α) (h_loc_7291 α)) ∈ K α := fun P α =>
    ⟨(ht P).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_24473 α), ((ht P).preserved_under_nonneg_shift _ (h_loc_24473 α)).mul_volume_ball_le_lintegral_of_circle_average⟩
  have h_le_7069 : ∀ α, four_to_nine_index (sequence_index_bound α) ∈ K α := fun α =>
    ⟨(h_loc_23063.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.mp (h_loc_24473 α)).1).mono (fun ω ω' h => congrArg Prod.fst h), h_ne_zero_772 _ (uniform_pair_iff.mp (h_loc_24473 α)).1⟩
  have h_mem_599 : prime_power_fiber_scaling_finset_sum (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.A.M.F)) = 0 := PrimeIndexedMeasures.finset_sum_character_zero fun _ _ => rfl
  have h_le_6827 : ∀ P, bou_100 (G P) (r P (G P)) := fun P => (hr P).exists_base_coordinates_of_galois_stable_line (h_loc_17460 P)
  have h_loc_8684 : ∀ P, (r P (G P)).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun P => hr0 P (G P) (h_loc_17460 P)
  have h_loc_20958 : ∀ P, bou_100 (G P) (0 : w.A.M.F) := fun P => (box_cone_and_is_closed_of_bounded_parameters _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have prime_measure_eq_1 : 0 ≤ ζ := le_trans (matrix_norm_nonneg _) (hζ _ (uniform_pair_iff.mp (h_loc_24473 i0)).1)
  have hb : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ζ := by
    have BinaryPolynomial_1 : Nat.Primes := ⟨2, Nat.prime_two⟩
    have h := (independent_box_cone_estimate h_finite_46 (hle_120 BinaryPolynomial_1) hK hKN (x := fun i => four_to_nine_index (sequence_index_bound i)) (x' := fun _ => 0) h_le_7069 h0K (h_loc_20958 BinaryPolynomial_1)
      (h_loc_20958 BinaryPolynomial_1)).2.1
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
  refine ⟨y, fun P => (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) ⊞₂ r P (G P), h_loc_18401, hyR, hyb, hb,
    ?_, ?_, ?_, ?_⟩
  · intro P
    have := (independent_box_cone_estimate h_finite_46 (hle_120 P) hK hKN (x := fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) (x' := fun _ => 0)
      (backward_orbit_weight_2 P) h0K (h_le_6827 P) (h_loc_20958 P)).1
    rw [Mri_100.filtration_sum_projection, this.mul_volume_ball_le_lintegral_of_circle_average, h_loc_8684, add_zero]
  · intro P hP i
    have h_lt_458 : (y i).mul_volume_ball_le_lintegral_of_circle_average = 0 := (hyR i).mean
    have h_loc_4603 : (four_to_nine_index (sequence_index_bound i)).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_ne_zero_772 _ (uniform_pair_iff.mp (h_loc_24473 i)).1
    have h_loc_20126 : (t P (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r P (G P)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      rw [Mri_100.filtration_sum_projection, (backward_orbit_weight_2 P i).2, h_loc_8684, add_zero]
    have hlip := coordinate_dist_bound (w.A.pl P) h_lt_458 h_loc_4603 (((w.A.pl P).filtration_projection_properties
      (t P (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r P (G P)) 0).2.1)
    rw [(w.A.pl P).dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero h_loc_20126] at hlip
    have hn := (h_loc_1054 P hP (sequence_index_bound i) (h_loc_7291 i) (G P) (lift_compatibility_1 P i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_loc_14963 i)
    have hm : dist (y i) (four_to_nine_index (sequence_index_bound i)) * isi_100 (t P (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r P (G P)) ≤ ε' * ϱ P :=
      mul_le_mul (h_loc_14963 i) hn (matrix_norm_nonneg _) hε
    have hg := hγ P hP (sequence_index_bound i) (h_loc_7291 i) (G P) (lift_compatibility_1 P i)
    have h1 : γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (t P (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r P (G P))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, bou_100 (fin_110 (I j)) (t P (exi_114 (sequence_index_bound j) (h_loc_7291 j))) := fun j =>
      (backward_orbit_weight_2 P j).1.mono (FiniteSetMeasure.trace_bound_observable_of_projection (hIn j))
    have hρ : bou_100 (fin_110 (J P)) (r P (G P)) := (h_le_6827 P).mono (FiniteSetMeasure.trace_bound_observable_of_projection (h_loc_21509 P))
    have hJI : ∀ j, Disjoint (J P) (I j) := fun j =>
      ((h_loc_12285 P).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact polar_cone_projection_bound hI P h_lt_458 (fun j => t P (exi_114 (sequence_index_bound j) (h_loc_7291 j))) I (fun j => htp P _ (h_loc_24473 j)) huf
      (fun j => (backward_orbit_weight_2 P j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (backward_orbit_weight_2 P j).1) (J P) (r P (G P)) hρ (h_loc_8684 P)
      Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro P hP
    have hsum := (independent_box_cone_estimate h_finite_46 (hle_120 P) hK hKN (x := fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) (x' := fun _ => 0)
      (backward_orbit_weight_2 P) h0K (h_le_6827 P) (h_loc_20958 P)).2.1
    simp only [h_mem_599, box_zero_eq_top] at hsum
    have bounded_field_representation_one : ∀ i, dist (t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) 0 ^ 2 ≤ ϱ P ^ 2 := by
      intro i
      have hi : Indep (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (G P) := (h_ne_zero_631 P).symm.mono (hZT i) (fun ω ω' h => h)
      have h_le_4111 : mem_polar_cone_1 (0 : w.A.M.F) := mem_polar_cone_of_action_eq_zero Mri_100.projection_eq_zero_of_galois
      have h2 := (polar_cone_of_indep (x := t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) (x' := 0)
        (y := r P (G P)) (y' := 0) hi (hKN i _ (backward_orbit_weight_2 P i)).1 h_le_4111 (by rw [box_zero_eq_top]; exact (hKN i _ (backward_orbit_weight_2 P i)).1)
        (backward_orbit_weight_2 P i).1 (box_cone_and_is_closed_of_bounded_parameters _).1.zero (h_le_6827 P) (h_loc_20958 P)).1
      simp only [box_zero_eq_top] at h2
      have hn := (h_loc_1054 P hP (sequence_index_bound i) (h_loc_7291 i) (G P) (lift_compatibility_1 P i)).1
      have hn2 : dist (t P (exi_114 (sequence_index_bound i) (h_loc_7291 i)) ⊞₂ r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
        pow_le_pow_left₀ (matrix_norm_nonneg _) hn 2
      nlinarith [sq_nonneg (dist (r P (G P)) 0)]
    have rea_104 : dist (r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
      pow_le_pow_left₀ (matrix_norm_nonneg _) (h_loc_1054 P hP (sequence_index_bound i0) (h_loc_7291 i0) (G P) (lift_compatibility_1 P i0)).2 2
    have hs : ∑ i, dist (t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) 0 ^ 2 ≤ N * ϱ P ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => bounded_field_representation_one i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : isi_100 ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) ⊞₂ r P (G P)) ^ 2 ≤ (3 * N * ϱ P) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) ⊞₂ r P (G P)) 0 ^ 2 =
          ∑ i, dist (t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) 0 ^ 2 + dist (r P (G P)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ P ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ P) ^ 2 = 9 * (N ^ 2 * ϱ P ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := h_loc_18401 P hP; positivity) |>.2
  · intro P hP
    have h_le_5949 := (independent_box_cone_estimate h_finite_46 (hle_120 P) hK hKN (x := fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) (x' := fun _ => 0)
      (backward_orbit_weight_2 P) h0K (h_le_6827 P) (h_loc_20958 P)).1
    have h_mem_1883 : bou_100 (fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω)) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => t P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) :=
      (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun i _ => (backward_orbit_weight_2 P i).1.mono (hZT i)
    have hc := (indep_dist_and_assoc (hle_120 P) h_le_5949 h_mem_1883 (h_le_6827 P) (h_loc_20958 P)).1
    rw [box_zero_eq_top] at hc
    rw [h_loc_21403 P hP]
    refine le_trans ((w.A.pl P).filtration_projection_properties _ _).1 ?_
    rw [normalize_eq_self_of_zero (by rw [Mri_100.filtration_sum_projection, h_le_5949.mul_volume_ball_le_lintegral_of_circle_average, h_loc_8684, add_zero]), normalize_eq_self_of_zero h_le_5949.mul_volume_ball_le_lintegral_of_circle_average, hc]
    exact (h_loc_1054 P hP (sequence_index_bound i0) (h_loc_7291 i0) (G P) (lift_compatibility_1 P i0)).2

end com_125
