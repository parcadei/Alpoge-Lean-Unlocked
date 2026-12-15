module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.SiegelUniformizationFstOfProd_M67785
public import P.UniformizationOfBijectiveAction_M14048
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SiegelUniformizationFstOfProd_M63204
public import P.ScaleBoundSmul_M63372
public import P.InvariantSiegelFamilyExt_M89178
public import P.CardCarryPairsLe_M59787

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

set_option maxHeartbeats 800000 in
theorem exists_uniform_ball_exponent : ∃ C : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {κ m k N MonotoneOrbitBounds N₁ : ℕ} [NeZero N]
    [NeZero MonotoneOrbitBounds] [NeZero N₁] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)} {ϖ : ℝ≥0} {R R₀ i₀ kl linear_approximation_filter : ℕ}
    {δ δ' o e S τ : ℝ}, prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → k < m → 0 < ϖ → 100 / (ϖ : ℝ) ≤ o → S ≤ sc.T ^ (1 / 1000 : ℝ) →
    Function.Injective (domain_weight_vector 𝓔 N) → Function.Injective (domain_weight_vector h_arg_8394 MonotoneOrbitBounds) → h_arg_8394.Nonempty →
    (∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) (R / ϖ) o) →
    (∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k v) id (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)))) (R / ϖ) o) →
    (∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds))) (R / ϖ) o) → 0 ≤ δ' → 0 ≤ δ → 0 ≤ e →
    (∀ v, Le (transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))
      (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k v) id (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds))) δ') →
    FiniteIndexData.dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) S (100 * m) e → 0 ≤ τ → τ ≤ 1 → ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * MonotoneOrbitBounds →
    FiniteIndexData.wit_102 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) 1) (R₀ / ϖ) o →
    FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R) (FiniteIndexData.square_corner_bounds_map (5 * k : ℝ≥0) id (lattice_span_locus_mono h_arg_8394 MonotoneOrbitBounds ϖ R)) o →
    ∀ ζ : ∀ α : NormalizedWeightCoordinates κ k, ResidueCellEstimate w sc N₁ (normalized_ball_weight g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
    Le (twist_equivariant_map (𝓔 := h_arg_8394) (N₁ := N₁)) (lattice_span_locus_mono (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R)
      (Inv_100.smul (5 * k : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) δ →
    Le (marked_fiber_weight (k := k) 𝓔 N (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0)) (Inv_100.smul ((4 * m + k : ℕ) : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)))
      (C * (δ + δ' + e + (m + 1) * o) + 100 * m * int_to_lex_product τ S) := by
  refine ⟨1000, ?_⟩
  intro w sc g κ m k N MonotoneOrbitBounds N₁ _ _ _ 𝓔 h_arg_8394 ϖ R R₀ i₀ kl linear_approximation_filter δ δ' o e S τ hT global_bound_of_local_estimates_1 hϖ h_le_3248 hS hinj h_arg_6130 eva_108 h_arg_9297 h_arg_1507
    h_arg_3336 prime_measure_eq_3 hδ he hle hM h_le_4907 hτ1 hτ hF h_loc_25078 ζ hζ hsup
  have h_irred : (0 : ℝ) < ϖ := by exact_mod_cast hϖ
  have ho : 0 < o := lt_of_lt_of_le (by positivity) h_le_3248
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hL : ∀ i : Fin 3, Le (transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds)
      (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N)))
      (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k (marked_fiber_triple i)) id
        (invariant_family_of_fiber (w := w) k (marked_fiber_triple i) (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)))) (4 * δ') := by
    intro i
    refine FiniteIndexData.family_le_mono (FiniteIndexData.le_smul (hle _) _) ?_
    have hc : ((bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [bounded_weighted_family_estimate, marked_fiber_triple] <;> norm_num
    exact mul_le_mul_of_nonneg_right hc prime_measure_eq_3
  have h1 : Le (transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds) (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R)
      (siegel_family_average ϖ R fun v => FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k v) id (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ)) :=
    FiniteIndexData.le_smul (FiniteIndexData.indexed_action_comparison zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) hϖ hL (fun i => h_arg_9297 _) (fun i => h_arg_1507 _)) 3
  set ρ : Fin 3 → ℕ := ![0, 3 * (m - k), 3 * (m - k)] with hρ
  set z : Fin 3 → Inv_100 w (EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) := fun i =>
    Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) k (marked_fiber_triple i) (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)) with hz
  have h_lt_201 : ∀ i, Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k (marked_fiber_triple i)) id
      (invariant_family_of_fiber (w := w) k (marked_fiber_triple i) (domain_weight_vector h_arg_8394 MonotoneOrbitBounds))) = FiniteIndexData.square_corner_bounds_map (ρ i : ℝ≥0) id (z i) := by
    intro i
    rw [FiniteMeasureSpaces_1.corner_map_smul]
    congr 1
    fin_cases i <;> simp [hρ, bounded_weighted_family_estimate, marked_fiber_weight_2, marked_fiber_triple]
  have hN1 := ExtendedRiemannHypothesis_1.complex_period_condition.witt_complexity_family_bound zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) hϖ ρ z (fun i => h_arg_3336 _)
    (fun i => by rw [← h_lt_201 i]; exact h_arg_1507 _) hF
  have hsum : (∑ v, ρ v) = 6 * (m - k) := by
    simp [hρ, Fin.sum_univ_three]
    ring
  set s : ℝ := ∑ v, (ρ v : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have h_lt_1280 : s ≤ 6 * m := by
    have : s = ((∑ v, ρ v : ℕ) : ℝ) := by rw [hs]; push_cast; rfl
    rw [this, hsum]
    exact_mod_cast Nat.mul_le_mul_left 6 (Nat.sub_le m k)
  have hme_108 : (siegel_family_average ϖ R fun v => FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k v) id (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds))) =
      Inv_100.smul 3 (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun i => FiniteIndexData.square_corner_bounds_map (ρ i : ℝ≥0) id (z i)) := by
    show Inv_100.smul 3 (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i))
      (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k (marked_fiber_triple i)) id (invariant_family_of_fiber (w := w) k (marked_fiber_triple i) (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)))) = _
    simp only [h_lt_201]
  have h_loc_2998 : SurjectiveParabolicLieEndomorphism (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R = Inv_100.smul 3 (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R z) := rfl
  have h_loc_16179 : (3 : ℝ≥0) * (((∑ v, ρ v : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) = ((6 * (m - k) : ℕ) : ℝ≥0) := by
    rw [hsum]
    apply NNReal.eq
    push_cast
    ring
  have h2 : FiniteIndexData.SquareCornerBounds (siegel_family_average ϖ R fun v => FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k v) id (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)))
      (FiniteIndexData.square_corner_bounds_map ((6 * (m - k) : ℕ) : ℝ≥0) id (SurjectiveParabolicLieEndomorphism (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R))
      ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ)) := by
    have := FiniteIndexData.SquareCornerBounds.smul 3 hN1
    rw [FiniteMeasureSpaces_1.corner_map_smul, h_loc_16179, ← hme_108, ← h_loc_2998] at this
    exact this
  have hd : ∃ d, m = k + d := ⟨m - k, by omega⟩
  obtain ⟨d, h_le_3771⟩ := hd
  have uniform_intermediate_valuation_condition_1 : m - k = d := by omega
  have h3 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.square_corner_bounds_map ((6 * (m - k) : ℕ) : ℝ≥0) id (SurjectiveParabolicLieEndomorphism (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R))
      (FiniteIndexData.square_corner_bounds_map ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) id (lattice_span_locus_mono (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R)) o := by
    have := FiniteIndexData.SquareCornerBounds.square_corner_bounds_map ((6 * (m - k) : ℕ) : ℝ≥0) id h_loc_25078
    rw [FiniteMeasureSpaces_1.corner_bounds_map_add] at this
    have hc : (5 * k : ℝ≥0) + ((6 * (m - k) : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0) := by
      rw [uniform_intermediate_valuation_condition_1, h_le_3771]
      push_cast
      ring
    rw [hc] at this
    exact this
  have h_loc_10326 : (0 : ℝ≥0) < 5 * m := by
    have : (0 : ℝ≥0) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) global_bound_of_local_estimates_1
    positivity
  have h_loc_11894 := FiniteMeasureSpaces_1.corner_map_shift_bound (5 * m : ℝ≥0) ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) h_loc_10326 le_self_add
    (lattice_span_locus_mono (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R)
  rw [add_tsub_cancel_left] at h_loc_11894
  have h_loc_19040 := FiniteMeasureSpaces_1.valuation_sub_mul_lt_of_close
    (FiniteIndexData.SquareCornerBounds.global_bound_of_projective_image (5 * m : ℝ≥0) (FiniteMeasureSpaces_1.valuation_sub_mul_lt_of_close h2 h3)) h_loc_11894
  have h4 : Le (transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
      (FiniteIndexData.square_corner_bounds_map ((m - k : ℕ) : ℝ≥0) id (lattice_span_locus_mono (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ) +
        2 * ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ) + o + 0)) :=
    FiniteIndexData.le_of_square_corner_bounds (FiniteIndexData.projective_image_relation h1 (5 * m : ℝ≥0)) h_loc_19040
  have hp : Le (twist_equivariant_map (𝓔 := h_arg_8394) (N₁ := N₁)) (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0) : Inv_100 w (EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds))
      (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0) : Inv_100 w (NormalizedWeightCoordinates κ k → ZMod N₁)) 0 := by
    have := FiniteIndexData.injective_action_transport hsup.1 ((m - k : ℕ) : ℝ≥0) (id : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds → EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds)
      (id : (NormalizedWeightCoordinates κ k → ZMod N₁) → (NormalizedWeightCoordinates κ k → ZMod N₁)) (fun d a => twist_equivariant_map a d) (fun d => (hsup.1 d).1)
      (fun a d => rfl) (w := w)
    rw [← FiniteMeasureSpaces_1.corner_map_base_value, ← FiniteMeasureSpaces_1.corner_map_base_value] at this
    exact this
  have h5 : Le (twist_equivariant_map (𝓔 := h_arg_8394) (N₁ := N₁)) (FiniteIndexData.square_corner_bounds_map ((m - k : ℕ) : ℝ≥0) id (lattice_span_locus_mono (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R))
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0))
        (Inv_100.smul ((4 * m + k : ℕ) : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100))) (0 + δ) := by
    have := FiniteIndexData.le_add_right_1 (FiniteIndexData.lintegral_le_of_exceptional_set hp hsup)
      (Inv_100.smul ((4 * (m - k) : ℕ) : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
    rw [FiniteMeasureSpaces_1.add_smul_add_smul,
      ← FiniteMeasureSpaces_1.square_corner_map_id ((m - k : ℕ) : ℝ≥0) (lattice_span_locus_mono (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R)] at this
    have hc : (5 * k : ℝ≥0) + ((4 * (m - k) : ℕ) : ℝ≥0) = ((4 * m + k : ℕ) : ℝ≥0) := by
      rw [uniform_intermediate_valuation_condition_1, h_le_3771]
      push_cast
      ring
    rw [hc] at this
    exact this
  have h_loc_7464 : ∀ D : NormalizedWeightCoordinates κ k → ZMod N₁, Function.Bijective fun a : EquivariantDomainMap 𝓔 N => marked_fiber_weight (k := k) 𝓔 N a D := by
    intro D
    refine ⟨fun a b h => ?_, fun y => ⟨(y.1, fun α => y.2 α -
      (lift_weight_function k (fun β => ((D β).val : ℤ)) α : ZMod N)), ?_⟩⟩
    · have h_loc_21736 := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      simp only [marked_fiber_weight] at h_loc_21736 h2'
      exact Prod.ext h_loc_21736 (funext fun α => add_right_cancel (congrFun h2' α))
    · simp [marked_fiber_weight]
  haveI : Nonempty (EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) := ⟨(⟨eva_108.choose, eva_108.choose_spec⟩, 0)⟩
  have hw := ModularMeasure.card_filtered_pairs_bound (N := N) (N₁ := N₁) 𝓔 h_arg_8394 hτ
  have hchain := FiniteIndexData.shift_box_relation_comp h4 h5 h_loc_7464 h_le_4907 hτ1 (by convert hw) hM
  refine FiniteIndexData.family_le_mono hchain ?_
  have valuation_aeval_eq_one_map : 100 * (1 + s) / (ϖ : ℝ) = (1 + s) * (100 / ϖ) := by ring
  have evr_100 : (1 + s) * (100 / (ϖ : ℝ)) ≤ (1 + s) * o := mul_le_mul_of_nonneg_left h_le_3248 (by linarith)
  have blm_100 : s * o ≤ 6 * m * o := mul_le_mul_of_nonneg_right h_lt_1280 ho.le
  rw [valuation_aeval_eq_one_map]
  simp only [NNReal.coe_ofNat, Nat.cast_ofNat]
  nlinarith [evr_100, blm_100, h_le_3248, ho, hs0, hδ, prime_measure_eq_3, he]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
