module
public import P.PrimeWeightScaleBound_M99648
public import P.UniformizationOfEncodingBounds_M64431
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.PreservedUnderNonnegShift_M89056
import P.TendstoOfFlatValuationTransfer_M30314
import P.ExistsUniformTraceBound_M17797
import P.PrimePowerLiftConditionReindex_M74183
import P.FinitePolynomialSystemEstimate_M26091
import P.BoundedParameterSetOfLoc_M68071
import P.PairingSingletonEqIntegral_M94734
import P.DiscreteScaleBounds_M85479
import P.IntegralBoundLeOne_M09622
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

attribute [-instance] number_field_zeta_condition.instNeZeroNatHPowValPrime_p

private theorem uniform_single_coordinate {Γ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : siegel_uniformization_1 fun o (_ : Unit) => E o := by
  have h' := FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

private theorem constant_family_bound {m : ℕ} [NeZero m] {τ : ℝ} {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : modular_event_bound τ E V) :
    prime_power_residue_condition_1 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨uniform_single_coordinate h.1, fun _ => h.2⟩

private theorem FlatUltrafilterModel.cone_unit_eq (w : FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n)) : w.homogeneous_mem_span_of_degree_gt P n (fun _ : Unit => a) E = w.con_100 P n a (E ()) := by
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt prime_power_fiber_scaling_finset_sum
  simp [Finset.univ_unique, box_zero_eq_top]

private theorem modular_event_bound_reindex {m : ℕ} [NeZero m] {τ : ℝ} {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (hV : Loc V) (g : residue_coordinate_space)
    (h : modular_event_bound τ E (prime_power_lift_condition_reindex g V)) : modular_event_bound τ (prime_power_lift_condition_reindex g⁻¹ E) V := by
  refine ⟨h.1.prime_power_lift_condition_reindex g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ derivation_residue_set m (prime_power_lift_condition_reindex g V) o := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, blo_104⟩ := hV.prime_power_lift_condition_reindex g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : prime_power_lift_condition_reindex g V o = prime_power_lift_condition_reindex g V o' :=
      blo_104 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [derivation_residue_set, h1, h2]
  have e : (fun o => prime_power_lift_condition_reindex g⁻¹ E o ≠ derivation_residue_set m V o) = prime_power_lift_condition_reindex g⁻¹ (fun o => E o ≠ derivation_residue_set m (prime_power_lift_condition_reindex g V) o) := by
    conv_lhs => rw [← FiniteMeasureModels.reindex_inv_cancel g⁻¹ V, inv_inv]
    rfl
  rw [e, frame_matrix_reindex_eq g⁻¹ hA]
  exact h.2

private theorem FlatUltrafilterModel.residue_representation_reindex (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, nonnegative_function_family_bound n a) {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {x : w.A.M.F}
    {e τ ε : ℝ} (h : w.IndexedClassPresentation ω n a X x e τ ε) (g : residue_coordinate_space) : w.IndexedClassPresentation ω n a (prime_power_lift_condition_reindex g X) (g • x) e τ ε := by
  have hV : Loc (exists_uniform_adjoint_residual_bound X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      unfold exists_uniform_adjoint_residual_bound
      rw [h']⟩
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
  have hle_121 : modular_event_bound τ (prime_power_lift_condition_reindex g⁻¹ E) (exists_uniform_adjoint_residual_bound X) := modular_event_bound_reindex hV g hE
  have hU : siegel_uniformization_1 fun o (_ : Unit) => prime_power_lift_condition_reindex g⁻¹ E o := uniform_single_coordinate hle_121.1
  have hm := w.residue_reindex_bound_1 P h7 (fun _ : Unit => ha P hP) g hU
  rw [w.cone_unit_eq, w.cone_unit_eq] at hm
  simp only [FiniteMeasureModels.reindex_inv_cancel] at hm
  rw [map_to_residue_field_smul, ← hm, _root_.dist_smul]
  exact hQ _ hle_121

private theorem unit_cone_eq (w : FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : characteristic_locus → ZMod ((P : ℕ) ^ n)) : w.homogeneous_mem_span_of_degree_gt P n (fun _ : Unit => a) (fun _ => E) = w.con_100 P n a E := by
  simp [FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, prime_power_fiber_scaling_finset_sum, box_zero_eq_top]

private theorem lex_product_mono {τ₁ τ₂ h₁ h₂ : ℝ} (h_loc_6163 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hh₀ : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    int_to_lex_product τ₁ h₁ ≤ int_to_lex_product τ₂ h₂ := by
  unfold int_to_lex_product
  apply Real.sqrt_le_sqrt
  have h1 : τ₁ ^ ((3 : ℝ) / 4) ≤ τ₂ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_loc_6163 hτ (by norm_num)
  have h2 : τ₁ * h₁ ≤ τ₂ * h₂ := mul_le_mul hτ hh hh₀ (h_loc_6163.trans hτ)
  linarith

private theorem norm_le_of_rational (w : FlatUltrafilterModel) {y : w.A.M.F} {R B : ℝ} (hy : IsRat w.d y R B) : isi_100 y ≤ R :=
  AverageEstimates.height_le_of_filtration w.A.mass (SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hy) hy.range

theorem FlatUltrafilterModel.BaseChangeCompatibility.exit {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : EncodingSizeBounds ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) (fun _ : Unit => q) B e) :
    Nonempty (w.EquivariantApproximation ω q n a (S ^ 3 + 1) (B + S ^ 30) (Real.sqrt (e + 1 / S) + 1 / S) (local_component_lifting S)
      (Real.sqrt (e + 1 / S) + 1 / S)) := by
  classical
  have hS : 100 ≤ S := hreg.1
  have h_loc_22808 : S ^ 50 ≤ G := hreg.2.1
  by_cases h_le_5730 : ∃ X₀ : characteristic_locus → ZMod q, siegel_uniformization_1 X₀
  swap
  · have h_loc_11052 : ∀ X₀ : characteristic_locus → ZMod q, ¬ siegel_uniformization_1 X₀ := fun X₀ hX => h_le_5730 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (h_loc_11052 E), fun X hX => absurd hX (h_loc_11052 X),
      fun X hX => absurd hX (h_loc_11052 X), fun X hX => absurd hX (h_loc_11052 X), fun X hX => absurd hX (h_loc_11052 X)⟩⟩
  obtain ⟨X₀, h_le_5730⟩ := h_le_5730
  have hS0 : (0 : ℝ) < S := by linarith
  have hne_106 : 0 ≤ G := le_trans (by positivity) h_loc_22808
  have hU₀ : siegel_uniformization_1 fun o (_ : Unit) => X₀ o := uniform_single_coordinate h_le_5730
  have hat := h (fun _ => X₀) hU₀
  have ht : SublatticeShiftAndTailConditions ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) fun _ => exists_uniform_adjoint_residual_bound X₀ :=
    uniformization_of_encoding_bounds (by linarith) ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, eq_zero_of_rat_mul_integral, pairing_sub_left, hfd⟩ := hat.prime_weight_scale_bound hreg ht (by linarith) (by linarith)
  set Z₀ : characteristic_locus → Unit → ℤ := fun o _ => exists_uniform_adjoint_residual_bound X₀ o with h_le_8020
  set z := filtration_level_condition_bounded_filtration_map Z₀ y with hz
  have h_loc_18088 : bou_100 Z₀ z := by
    exact SiegelGeneratorStep.bounded_filtration_map_mem Z₀ y
  have h_loc_24996 : observable_relation Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [h_le_8020, exists_uniform_adjoint_residual_bound, ho]
  have hfix : bou_100 X₀ z := h_loc_18088.mono h_loc_24996
  have h_lt_573 : dist y z ≤ 1 / S := hyz
  set s := Real.sqrt (e + 1 / S) with hs
  have uniform_points_of_dehomogenization : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 uniform_points_of_dehomogenization
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt uniform_points_of_dehomogenization.le
  have uniform_intermediate_valuation_condition_1 : ω.hol_101 s fun P => f P ≤ s := by
    unfold indexed_polynomial_family_parameter_condition.hol_101
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (eq_zero_of_rat_mul_integral P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have h_loc_15201 : w.IndexedClassPresentation ω n a X₀ z (s + 1 / S) (local_component_lifting S) (s + 1 / S) := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω uniform_intermediate_valuation_condition_1 (by linarith [one_div_pos.2 hS0]) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (constant_family_bound hE)
    rw [w.cone_unit_eq] at hd
    calc dist (w.A.map_105 P z) (w.con_100 P n a E)
        ≤ dist (w.A.map_105 P z) (w.A.map_105 P y) + dist (w.A.map_105 P y) (w.con_100 P n a E) := dist_triangle _ _ _
      _ ≤ dist z y + f P := add_le_add (dist_map_to_residue_field_le P z y) hd
      _ ≤ 1 / S + s := by rw [dist_comm]; linarith
      _ = s + 1 / S := add_comm _ _
  have exi_115 := equivariant_extension_spec h_le_5730 hfix
  refine ⟨⟨transport_along_observable X₀ z, exi_115.1, fun X hX => ?_, fun X hX => exi_115.1.exists_base_coordinates_of_galois_stable_line hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := siegel_uniformization_1.conj h_le_5730 hX
    rw [residue_reindex_eq_smul hfix g, (smul_preserves_invariants g z).2]
    exact SiegelGeneratorStep.projection_zero_bounded_map Z₀ hy.mean
  · obtain ⟨g, rfl⟩ := siegel_uniformization_1.conj h_le_5730 hX
    rw [residue_reindex_eq_smul hfix g]
    refine ⟨g • y, IsRat.g w.exists_bihomogeneous_coordinates hy g, ?_⟩
    rw [_root_.dist_smul]
    linarith [hs0.le]
  · obtain ⟨g, rfl⟩ := siegel_uniformization_1.conj h_le_5730 hX
    rw [residue_reindex_eq_smul hfix g]
    exact w.residue_representation_reindex (fun P hP => (ha.1 P hP).1 ()) h_le_5730 h_loc_15201 g

theorem FlatUltrafilterModel.EquivariantApproximation.prime_measure_scale_estimate_2 {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : nonnegative_function_family_bound n a) {ϱ : ℝ≥0} (h_loc_1054 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (h_loc_11213 : ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X → ∀ P ∈ ω.S, ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n), modular_event_bound τ E (exists_uniform_adjoint_residual_bound X))
    (h : Nonempty (w.EquivariantApproximation ω q n a R B e τ ε)) :
    Nonempty (w.EquivariantApproximation ω q n a R B (e + 4 * ϱ * int_to_lex_product (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have h_loc_8506 : 0 ≤ 4 * (ϱ : ℝ) * int_to_lex_product (2 * τ') S := by
    unfold int_to_lex_product
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix,
    fun X hX => FlatUltrafilterModel.WeightedFiberEstimate.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold FlatUltrafilterModel.IndexedClassPresentation at hN ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hN le_rfl ?_
  intro P hP hQ E' hle_121
  obtain ⟨E, hE⟩ := h_loc_11213 X hX P hP
  have d1 := hQ E hE
  have hpr := modular_event_bound.approximation_disagreement_bound hE hle_121
  have hp0 : 0 ≤ τ := (FiniteMeasureModels.frame_weight_nonneg _).trans hE.2
  have exh_100 : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := FlatUltrafilterModel.weighted_residue_comparison w P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast h_loc_1054 m μ) (uniform_single_coordinate hE.1) (uniform_single_coordinate hle_121.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [unit_cone_eq, unit_cone_eq] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : int_to_lex_product (τ + τ') (n * Real.log P) ≤ int_to_lex_product (2 * τ') S :=
    lex_product_mono (by linarith) (by linarith) exh_100 (hn P hP)
  have h_loc_18401 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.A.map_105 P (ζ.Y X)) (w.con_100 P n a E')
      ≤ dist (w.A.map_105 P (ζ.Y X)) (w.con_100 P n a E) + dist (w.con_100 P n a E) (w.con_100 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * int_to_lex_product (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * int_to_lex_product (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * int_to_lex_product (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end com_125
