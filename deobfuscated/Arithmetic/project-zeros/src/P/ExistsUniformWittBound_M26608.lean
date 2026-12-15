module
public import P.CombineCoordinateFamilies_M58192
public import P.UniformizationOfEncodingBounds_M69489
public import P.BinarySumComm_M19347
public import P.MatrixFamilyPairingComm_M50574
public import P.CoordinateFamilyEstimate_M45391
public import P.ExistsBoundedIndexSpanningFamily_M22129
public import P.ResidueMapPreservesInvariants_M93060
public import P.PairingActionInvariant_M21962
public import P.FrameReciprocalIdentity_M84813
public import P.FinsuppDualCoordinateRelation_M44097
public import P.ExistsUniformDifferentialPointBound_M77904
public import P.ExistsUniformAffineRelationBound_M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15
namespace ResidueRepresentatives

theorem mixed_radix_val_lt {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) (a : ZMod k) (b : ZMod M) :
    a.val + k * b.val < N := by
  have h1 := ZMod.val_lt a
  have h2 := ZMod.val_lt b
  rw [← hN]
  calc a.val + k * b.val < k + k * b.val := by omega
    _ = k * (b.val + 1) := by ring
    _ ≤ k * M := Nat.mul_le_mul_left _ h2

theorem mixed_radix_injective {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) {x x' : ZMod k} {y y' : ZMod M}
    (h : (((x.val + k * y.val : ℕ)) : ZMod N) = (((x'.val + k * y'.val : ℕ)) : ZMod N)) : x = x' ∧ y = y' := by
  have e := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (mixed_radix_val_lt hN x y), ZMod.val_cast_of_lt (mixed_radix_val_lt hN x' y')] at e
  have hx := ZMod.val_lt x
  have hx' := ZMod.val_lt x'
  have hB : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hxv : x.val = x'.val := by
    have e2 := congrArg (· % k) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at e2
    exact e2
  have hyv : y.val = y'.val := by
    have e2 := congrArg (· / k) e
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', zero_add] at e2
    exact e2
  exact ⟨ZMod.val_injective _ hxv, ZMod.val_injective _ hyv⟩

theorem slice_coordinate_family_bound (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {h_loc_24982 : ι → ℕ} [∀ i, NeZero (h_loc_24982 i)] (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)) (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r))
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hD : ∀ i, E.P ^ r ∣ h_loc_24982 i) (hG : G.det = 1)
    (h : siegel_uniformization_1 (fun ω => ((fun i => D i ω), (fun i => H i ω)))) : E.coordinate_extension_condition (witt_matrix_coordinates E G r D H) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  let ρ : (∀ i, mem_of_coordinate_extension E.w.D (h_loc_24982 i)) →+ (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom (hD i) (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_add _ _ }
  let ConvexEquivariantParametrization : (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) →+ (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) :=
    { toFun := fun v i j => ∑ l, G i l • v l j
      map_zero' := by funext i j; simp
      map_add' := by intro a b; funext i j; simp [smul_add, Finset.sum_add_distrib] }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  have h_measurable_43 : Function.Surjective ConvexEquivariantParametrization := by
    intro w
    refine ⟨fun l j => ∑ k, G.adjugate l k • w k j, ?_⟩
    funext i j
    have bounded_field_representation_one : ∀ k, (∑ l, G i l * G.adjugate l k) = (1 : Matrix ι ι ℤ) i k := fun k => by
      rw [← Matrix.mul_apply, Matrix.mul_adjugate, hG, one_smul]
    show ∑ l, G i l • ∑ k, G.adjugate l k • w k j = w i j
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, bounded_field_representation_one, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  let f := (ConvexEquivariantParametrization.comp ρ).prodMap (AddMonoidHom.id (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨u, hu⟩ := h_measurable_43 y
    obtain ⟨d, hd⟩ := hρ u
    exact ⟨(d, v), by simp [f, hd, hu]⟩
  have h1 := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp h (Ari_102.PrimeLocalAnalysis.prime_condition_of_surjective f hf)
  let φ : (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)) → (ι → mem_of_coordinate_extension E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have h_loc_2392 : Function.Injective φ := by
    intro p p' hp
    have hh := fun i j => mixed_radix_injective (ArithmeticVolume_5.prime_pow_mul_slice_count E hr) (congrFun (congrFun hp i) j)
    exact Prod.ext (funext fun i => funext fun j => (hh i j).1) (funext fun i => funext fun j => (hh i j).2)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨h_loc_2392, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow, ArithmeticVolume_5.prime_pow_mul_slice_count E hr]
  have h2 := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp h1 (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.ofBijective φ hφ))
  show siegel_uniformization_1 (fun o i => witt_matrix_coordinates E G r D H i o)
  convert h2 using 1
  funext ω i j
  have hres : E.matrix_prime_power_coordinates G r D i ω j = ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (D l ω j) := by
    simp only [BlowupSequenceOpenCover.matrix_prime_power_coordinates, Finset.sum_apply, Pi.smul_apply, ArithmeticVolume_5.frame_reciprocal_identity, ZMod.castHom_apply,
      ZMod.cast_eq_val, Int.cast_natCast]
  simp only [witt_matrix_coordinates, hres]
  rfl

theorem matrix_slice_estimate (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {h_loc_24982 : ι → ℕ}
    [∀ i, NeZero (h_loc_24982 i)] (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)) (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ h_loc_24982 i) (i : ι) : E.exists_residue_specialization r (witt_matrix_coordinates E G r D H i) = E.matrix_prime_power_coordinates G r D i := by
  have h := coordinate_family_estimate_1 E G r D D H hr hD hD i
  have e : lift_coordinate_family E G (witt_matrix_coordinates E G r D H) (fun l => combine_coordinate_families (D l) (D l)) = witt_matrix_coordinates E G r D H := by
    funext i' ω j
    simp [lift_coordinate_family, combine_coordinate_families]
  rwa [e] at h

theorem mixed_modulus_matrix_estimate (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (κ : ℕ) (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' h_loc_24982 : ι → ℕ} (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i))
    (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)) (hcard : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hW : ∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.matrix_prime_power_coordinates G r X i ω) ≤ E.sc.τ / 16)
    (hD : ∀ i, thi_100 (fun ω => E.exists_residue_specialization r (D i) ω ≠ E.exists_residue_specialization r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) (i : ι) :
    thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.matrix_prime_power_coordinates G r D i ω) ≤ E.sc.τ / 8 := by
  have h_diff : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
  have hτ : 0 ≤ E.sc.τ := by
    have := (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.frame_weight_nonneg _).trans (hW i)
    linarith
  have hsub : thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.matrix_prime_power_coordinates G r D i ω) ≤
      thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.matrix_prime_power_coordinates G r X i ω) +
        thi_100 (fun ω => ∃ j ∈ (Finset.univ : Finset ι), E.exists_residue_specialization r (D j) ω ≠ E.exists_residue_specialization r (X j) ω) := by
    refine Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover fun ω hB hC hA => hA ?_
    have hB' : E.exists_residue_specialization r (W i) ω = E.matrix_prime_power_coordinates G r X i ω := not_not.mp hB
    rw [hB']
    unfold BlowupSequenceOpenCover.matrix_prime_power_coordinates
    refine Finset.sum_congr rfl fun j _ => ?_
    by_contra eva_108
    exact hC ⟨j, Finset.mem_univ j, fun h => eva_108 (by rw [h])⟩
  have hsum := com_125.measure_finset_union_le_sum (Finset.univ : Finset ι)
    (fun j ω => E.exists_residue_specialization r (D j) ω ≠ E.exists_residue_specialization r (X j) ω)
  have hbound : ∑ j ∈ (Finset.univ : Finset ι), thi_100 (fun ω => E.exists_residue_specialization r (D j) ω ≠ E.exists_residue_specialization r (X j) ω) ≤
      (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => hD j
    simpa using this
  have hκ : (0 : ℝ) < E.Z ^ κ := pow_pos h_diff _
  have hc : (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [hW i]

theorem product_pairing_distance_bound {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x x' y y' : X) :
    matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form x' y' + dist x x' * isi_100 y + isi_100 x' * dist y y' := by
  have h1 := Ari_102.MetricCone.ContinuousWeights.pairing_mixed_sub_le x x' y 0
  have h2 := Ari_102.MetricCone.ContinuousWeights.pairing_mixed_sub_le y y' x' 0
  simp only [Ari_102.MetricCone.ContinuousWeights.bilinear_form_zero_right] at h1 h2
  rw [Ari_102.MetricCone.ContinuousWeights.matrix_family_pairing_comm y x', Ari_102.MetricCone.ContinuousWeights.matrix_family_pairing_comm y' x'] at h2
  have e1 : dist y 0 = isi_100 y := rfl
  have e2 : dist x' 0 = isi_100 x' := rfl
  rw [e1] at h1
  rw [e2, mul_comm] at h2
  linarith

theorem coordinate_extension_uniformization_1 (E : BlowupSequenceOpenCover L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (h : E.coordinate_extension_condition X) (i : ν) : siegel_uniformization_1 (X i) :=
  Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp h (f := fun x : (∀ j, mem_of_coordinate_extension E.w.D (q j)) => x i)
    (Ari_102.PrimeLocalAnalysis.prime_condition_of_surjective (Pi.evalAddMonoidHom (fun j => mem_of_coordinate_extension E.w.D (q j)) i) (Function.surjective_eval i))

theorem exists_uniform_coordinate_comparison : ∃ c₀ : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c₀ →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (G : Matrix ι ι ℤ) (s : galois_weight_type L) (c : ι → galois_weight_type L)
    (h_loc_24982 : ι → ℕ) [∀ i, NeZero (h_loc_24982 i)] (D D' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i))
    (H H' : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (∀ i, E.EncodingSizeBounds m s (h_loc_24982 i)) → (∀ i, E.EncodingSizeBounds m (c i) E.top) →
    G.det = 1 → r ≤ ⌈E.Z ^ 5⌉₊ → (∀ i, E.P ^ r ∣ h_loc_24982 i) →
    siegel_uniformization_1 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
    siegel_uniformization_1 (fun ω => ((fun i => D' i ω), (fun i => H' i ω))) →
    matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) h_loc_24982 D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r D H))) =
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) h_loc_24982 D')) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r D' H'))) := by
  refine ⟨0, fun E _ ι _ _ m r G s c h_loc_24982 _ D D' H H' hFs hFc dif_105 hr height_ratio_le hU hU' => ?_⟩
  obtain ⟨g, hg⟩ := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.conj hU hU'
  have hD' : D' = fun i => prime_power_lift_condition_reindex g (D i) := by
    funext i ω
    exact (congrArg (fun p => p.1 i) (congrFun hg ω)).symm
  have h_le_7456 : H' = fun i => prime_power_lift_condition_reindex g (H i) := by
    funext i ω
    exact (congrArg (fun p => p.2 i) (congrFun hg ω)).symm
  subst hD' h_le_7456
  have h_loc_5792 : E.coordinate_extension_condition D := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.exists_level_three_translate hU
  have h_loc_11438 : E.coordinate_extension_condition (witt_matrix_coordinates E G r D H) := slice_coordinate_family_bound E G r D H hr height_ratio_le dif_105 hU
  have inertia_action_of_finite_order : ∀ {a : galois_weight_type L} {q : ℕ}, E.EncodingSizeBounds m a q → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := fun h =>
    ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩
  have hs : ∀ i, E.ℛ.pow_100 s (h_loc_24982 i) (prime_power_lift_condition_reindex g (D i)) = g • E.ℛ.pow_100 s (h_loc_24982 i) (D i) := fun i =>
    ((E.ℛ.eqv (inertia_action_of_finite_order (hFs i)) (hFs i).2.2.2.2) g (D i) (coordinate_extension_uniformization_1 E D h_loc_5792 i)).symm
  have hc : ∀ i, E.ℛ.pow_100 (c i) E.top (prime_power_lift_condition_reindex g (witt_matrix_coordinates E G r D H i)) = g • E.ℛ.pow_100 (c i) E.top (witt_matrix_coordinates E G r D H i) :=
    fun i => ((E.ℛ.eqv (inertia_action_of_finite_order (hFc i)) (hFc i).2.2.2.2) g (witt_matrix_coordinates E G r D H i)
      (coordinate_extension_uniformization_1 E (witt_matrix_coordinates E G r D H) h_loc_11438 i)).symm
  have hl : witt_matrix_coordinates E G r (fun i => prime_power_lift_condition_reindex g (D i)) (fun i => prime_power_lift_condition_reindex g (H i)) = fun i => prime_power_lift_condition_reindex g (witt_matrix_coordinates E G r D H i) := rfl
  have e1 : E.residue_family_element (fun _ => s) h_loc_24982 (fun i => prime_power_lift_condition_reindex g (D i)) = g • E.residue_family_element (fun _ => s) h_loc_24982 D := by
    unfold BlowupSequenceOpenCover.residue_family_element
    rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character_1]
    exact congrArg _ (funext hs)
  have e2 : E.residue_family_element c (fun _ => E.top) (fun i => prime_power_lift_condition_reindex g (witt_matrix_coordinates E G r D H i)) =
      g • E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r D H) := by
    unfold BlowupSequenceOpenCover.residue_family_element
    rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character_1]
    exact congrArg _ (funext hc)
  rw [hl, e1, e2, ExtendedRiemannHypothesis_1.EquivariantResidueModel.compatible_valuation_smul E.S, ExtendedRiemannHypothesis_1.EquivariantResidueModel.compatible_valuation_smul E.S, Ari_102.PrimeLocalAnalysis.bilinear_form_smul_invariant_1]

theorem exists_coordinate_family_bound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) →
      E.coordinate_extension_condition X → isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, h⟩ := exists_uniform_index_card_bound (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard hF hX => ?_⟩
  rw [(E.S.res.residue_map_preserves_invariants _).2]
  exact h E hE m a q X hcard hF (coordinate_extension_uniformization_1 E X hX)

theorem exists_uniform_witt_bound_2 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q h_loc_24982 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (h_loc_24982 i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (D₀ : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)) (H₀ : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      (∀ i, E.P ^ r ∣ h_loc_24982 i) → E.coordinate_extension_condition X → siegel_uniformization_1 (fun ω => ((fun i => D₀ i ω), (fun i => H₀ i ω))) →
      ∃ (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)) (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
        siegel_uniformization_1 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        ∀ i, thi_100 (fun ω => E.exists_residue_specialization r (D i) ω ≠ E.exists_residue_specialization r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  intro κ
  obtain ⟨c₁, hF⟩ := finsupp_dual_coordinate_relation (L := L) κ
  obtain ⟨c₂, hS⟩ := exists_uniform_differential_point_bound (L := L)
  refine ⟨max c₁ c₂, fun E hE ι _ _ r q h_loc_24982 _ _ X D₀ H₀ hcard hr hq height_ratio_le hX _ => ?_⟩
  obtain ⟨weighted_pair_height, -, -, h_arg_7529, h_loc_19329, -⟩ := hF E (hE.mono (le_max_left _ _)) r q q X X hcard hr hq hX hX
  have module_condition_of_valuation_and_aut := hS E (hE.mono (le_max_right _ _)) 0 r (by rw [Nat.cast_zero]; linarith [E.number_field_measure_eq]) hr
  have has_deriv_at_linear_mul_difference : E.P ^ r ∣ witt_root_index E 2 := module_condition_of_valuation_and_aut.2.2.2.1
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hB : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hM : ∀ i, NeZero (h_loc_24982 i / E.P ^ r) := fun i =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (height_ratio_le i)) hB).ne'⟩
  have hN : ∀ i, E.P ^ r * (h_loc_24982 i / E.P ^ r) = h_loc_24982 i := fun i => Nat.mul_div_cancel' (height_ratio_le i)
  obtain ⟨W, hW, h_loc_10636⟩ := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.exists_independent_uniformization (fun i => weighted_pair_height i)
    (fun i => (coordinate_extension_uniformization_1 E weighted_pair_height h_arg_7529 i).1)
    ((∀ i, mem_of_coordinate_extension E.w.D (h_loc_24982 i / E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)))
  have hP : siegel_uniformization_1 (exi_114 (fun o i => weighted_pair_height i o) W) := Ari_102.PrimeLocalAnalysis.uniform_pair_iff.mpr ⟨h_arg_7529, hW, h_loc_10636⟩
  let ρ : (ι → mem_of_coordinate_extension E.w.D (witt_root_index E 2)) →+ (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r))).map_add _ _ }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  let f := ρ.prodMap (AddMonoidHom.id ((∀ i, mem_of_coordinate_extension E.w.D (h_loc_24982 i / E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨d, hd⟩ := hρ y
    exact ⟨(d, v), by simp [f, hd]⟩
  have h1 := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp hP (Ari_102.PrimeLocalAnalysis.prime_condition_of_surjective f hf)
  let φ : (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × ((∀ i, mem_of_coordinate_extension E.w.D (h_loc_24982 i / E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))) →
      (∀ i, mem_of_coordinate_extension E.w.D (h_loc_24982 i)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r)) :=
    fun p => (fun i j => (((p.1 i j).val + E.P ^ r * (p.2.1 i j).val : ℕ) : ZMod (h_loc_24982 i)), p.2.2)
  have h_loc_2392 : Function.Injective φ := by
    rintro ⟨a, v, h⟩ ⟨a', v', h'⟩ hp
    have hh := fun i j => mixed_radix_injective (hN i) (congrFun (congrFun (congrArg Prod.fst hp) i) j)
    have h2' : h = h' := congrArg Prod.snd hp
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => funext fun j => (hh i j).1, funext fun i => funext fun j => (hh i j).2, h2'⟩
  have key : (∏ i, h_loc_24982 i ^ Fintype.card E.w.D) =
      ((E.P ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι * ∏ i, (h_loc_24982 i / E.P ^ r) ^ Fintype.card E.w.D := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hN i]
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨h_loc_2392, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [key]
    ring
  have h2 := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp h1 (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.ofBijective φ hφ))
  refine ⟨fun i ω => (φ (f ((fun i => weighted_pair_height i ω), W ω))).1 i, fun i ω => (W ω).2 i, h2, fun i => ?_⟩
  have hres : ∀ ω, E.exists_residue_specialization r (fun ω => (φ (f ((fun i => weighted_pair_height i ω), W ω))).1 i) ω = E.exists_residue_specialization r (weighted_pair_height i) ω := by
    intro ω
    funext j
    rw [ArithmeticVolume_5.frame_reciprocal_identity, ArithmeticVolume_5.frame_reciprocal_identity]
    have hlt := mixed_radix_val_lt (hN i) (ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r)) (weighted_pair_height i ω j)) ((W ω).1 i j)
    show ((((((ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r)) (weighted_pair_height i ω j)).val + E.P ^ r * ((W ω).1 i j).val : ℕ) :
      ZMod (h_loc_24982 i)).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  calc thi_100 (fun ω => E.exists_residue_specialization r (fun ω => (φ (f ((fun i => weighted_pair_height i ω), W ω))).1 i) ω ≠ E.exists_residue_specialization r (X i) ω)
      = thi_100 (fun ω => E.exists_residue_specialization r (weighted_pair_height i) ω ≠ E.exists_residue_specialization r (X i) ω) := by
        congr 1
        funext ω
        rw [hres ω]
    _ ≤ _ := h_loc_19329 i

theorem relative_differential_point_data_of_bounds (E : BlowupSequenceOpenCover L) {m r q : ℕ} (h : E.RelativeDifferentialPointData m r q) : E.RelativeDifferentialPointData m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_468 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q h_le_468) h3
    · exact h3.le
  refine ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

end ResidueRepresentatives
end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
