module

public import P.SumLeBilinearFormFinsetSum_M68287
public import P.MeasurableSetBoundedAdjointIndices_M85189
public import P.PairingResidueWeights_M05742
public import P.BoundedOfThetaBoxSumClosure_M56884
public import P.MeasurableSetBoundedAdjointIndices_M27585
public import P.BoundedParameterListSum_M62930
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.FinitePolynomialSystemEstimate_M26091
public import P.PrimePowerLiftConditionReindex_M74183
public import P.LieRepresentationOfAdjointGeneration_M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

private theorem nonnegative_family_bound_add {a b : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (hb : com_125.nonnegative_function_family_bound n b) :
    com_125.nonnegative_function_family_bound n (a + b) := by
  obtain ⟨ham, ⟨Dua_101, h_le_6021⟩, parabolic_automorphism_of_scale, hza⟩ := ha
  obtain ⟨dedekind_bound_of_eliminant, ⟨block_fractional_action, h_loc_7283⟩, hmb, hzb⟩ := hb
  refine ⟨fun m => (ham m).add (dedekind_bound_of_eliminant m), ⟨Dua_101 + block_fractional_action, fun m μ => add_le_add (h_le_6021 m μ) (h_loc_7283 m μ)⟩,
    fun m μ => add_le_add (parabolic_automorphism_of_scale m μ) (hmb m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hza m hm, hzb m hm, add_zero]

private theorem sign_order_zero_1 : sign_order_condition_1 n (0 : SignOrderData r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem sign_order_list_sum {κ : Type} (l : List κ) (m : κ → SignOrderData r) (hm : ∀ k, sign_order_condition_1 n (m k)) :
    sign_order_condition_1 n (l.map m).sum := by
  induction l with
  | nil => exact sign_order_zero_1
  | cons k l ih => exact fun i => nonnegative_family_bound_add (hm k i) (ih i)

private theorem optional_residue_weight_zero {Z' : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hZ' : siegel_uniformization_1 Z') (v : marked_geometric_fiber) :
    optional_residue_weight S n (0 : SignOrderData r) Z' v = 0 := by
  have h0 : (0 : SignOrderData r) = (0 : ℝ≥0) • (0 : SignOrderData r) := (_root_.zero_smul ℝ≥0 (0 : SignOrderData r)).symm
  rw [h0, optional_residue_weight_smul S sign_order_zero_1 0 hZ' v, MetricCone.nnreal_zero_smul]

private theorem residue_weight_list_sum {Z' : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hZ' : siegel_uniformization_1 Z') {κ : Type}
    (l : List κ) (m : κ → SignOrderData r) (hm : ∀ k, sign_order_condition_1 n (m k)) (hc : ∀ k i, m k i = m k 0) (v : marked_geometric_fiber)
    (u : κ → marked_geometric_fiber) :
    optional_residue_weight S n (l.map m).sum Z' v = (l.map fun k => optional_residue_weight S n (m k) Z' (u k)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simpa using optional_residue_weight_zero S hZ' v
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [optional_residue_weight_add_1 S (hm k) (sign_order_list_sum l m hm) hZ' v, ih, residue_weight_eq_of_constant_order S (hm k) (hc k) hZ' v,
      residue_weight_eq_of_constant_order S (hm k) (hc k) hZ' (u k)]

private theorem box_sum_closure_mono {Z' : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} {I J : Set ℝ} (hIJ : I ⊆ J)
    {x : W.M.F} (hx : BoxSumClosure (theta_interval_set S n Z' I) x) : BoxSumClosure (theta_interval_set S n Z' J) x := by
  induction hx with
  | pt h =>
    obtain ⟨t, v, ht, hI, rfl⟩ := h
    exact BoxSumClosure.pt ⟨t, v, ht, fun i j μ hμ => hI i j μ fun h => hμ (hIJ h), rfl⟩
  | box _ _ ihx ihy => exact BoxSumClosure.box ihx ihy

private theorem box_sum_closure_foldr {Z' : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hZ' : siegel_uniformization_1 Z') {I : Set ℝ}
    (l : List W.M.F) (hl : ∀ x ∈ l, BoxSumClosure (theta_interval_set S n Z' I) x) :
    BoxSumClosure (theta_interval_set S n Z' I) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact BoxSumClosure.pt ⟨0, none, sign_order_zero_1, fun _ _ _ _ => rfl, (optional_residue_weight_zero S hZ' none).symm⟩
  | cons x l ih =>
    exact BoxSumClosure.box (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem bounded_parameter_foldr {Γ : Type} {Z' : characteristic_locus → Γ} (l : List W.M.F) (hl : ∀ x ∈ l, bou_100 Z' x) :
    bou_100 Z' (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z'
  | cons x l ih =>
    exact ModularMeasures.exists_uniform_witt_bound_1 (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem bounded_adjoint_indices_disjoint (a : ℝ) (B : Set ℝ) {e e' : ℕ} (eva_108 : e ≠ e') :
    Disjoint (bou_104 a B e) (bou_104 a B e') := by
  rw [Set.disjoint_left]
  intro μ h h'
  have h1 : |a - e * μ| < μ / 3 := h.2
  have h2 : |a - e' * μ| < μ / 3 := h'.2
  obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
  obtain ⟨h_loc_3173, h_le_4404⟩ := abs_lt.mp h2
  have hμ : 0 < μ := by linarith
  rcases Nat.lt_or_gt_of_ne eva_108 with hl | hl
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith

theorem prime_measure_transform_comparison (hW : com_125.pri_102) (hn : 1 ≤ n) (L : Non_100 p n) {B : Set ℝ} (hB : profile_set_condition L B)
    {transform_compatible : SignOrderData r} (h_loc_6215 : sign_order_condition_1 n transform_compatible) (h_loc_10337 : ∀ i j μ, μ ∉ real_parameter_region L.a → transform_compatible i j μ = transform_compatible 0 j μ)
    {Z₁ : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (h_arg_13283 : siegel_uniformization_1 fun ω => (Z ω, Z₁ ω)) (s : marked_geometric_fiber) (u : ℕ → marked_geometric_fiber) :
    fiber_measure_vector S L B Z s u ⊞₂ optional_residue_weight S n transform_compatible Z₁ s =
      ((optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s ⊞₂ optional_residue_weight S n (restrict_sign_order (real_parameter_region L.a) transform_compatible) Z₁ s) ⊞₂
          prime_power_fiber_scaling_finset_sum (sca_112 L.a L.lo) (fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e) ⊞₂
            optional_residue_weight S n (restrict_sign_order (bou_104 L.a B e) transform_compatible) Z₁ (u e))) ⊞₂
        (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s ⊞₂ optional_residue_weight S n (restrict_sign_order (scale_set_transform L.a L.lo B) transform_compatible) Z₁ s) := by
  classical
  have weight_le : MeasurableSet B := hB.1
  have h_loc_16244 : siegel_uniformization_1 Z₁ := h_arg_13283.snd
  have int_109 : siegel_uniformization_1 Z := h_arg_13283.exists_level_three_translate
  have hI : Indep Z₁ Z := (siegel_uniformization_1.alg_100 h_arg_13283).symm
  set E := sca_112 L.a L.lo with hE
  have h_loc_6669 : MeasurableSet (⋃ e ∈ E, bou_104 L.a B e) :=
    Finset.measurableSet_biUnion _ fun e _ => measurable_set_bounded_adjoint_indices weight_le e
  have h_loc_10250 : MeasurableSet (real_parameter_region L.a) := measurable_parameter_region _
  have h_le_8075 : MeasurableSet (scale_set_transform L.a L.lo B) := measurable_set_scale_transform weight_le
  have h_le_936 : Disjoint (real_parameter_region L.a) (⋃ e ∈ E, bou_104 L.a B e) := by
    rw [Set.disjoint_left]
    intro μ h1 h2
    simp only [Set.mem_iUnion] at h2
    obtain ⟨e, _, he⟩ := h2
    exact he.1.2 h1
  have h_loc_13404 : sign_order_condition_1 n (restrict_sign_order (real_parameter_region L.a) transform_compatible) := sign_order_restrict h_loc_10250 h_loc_6215
  have hMU : sign_order_condition_1 n (restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible) := sign_order_restrict h_loc_6669 h_loc_6215
  have h_le_2281 : ∀ e, sign_order_condition_1 n (restrict_sign_order (bou_104 L.a B e) transform_compatible) := fun e => sign_order_restrict (measurable_set_bounded_adjoint_indices weight_le e) h_loc_6215
  have hMr : sign_order_condition_1 n (restrict_sign_order (scale_set_transform L.a L.lo B) transform_compatible) := sign_order_restrict h_le_8075 h_loc_6215
  have h_mem_1155 : sign_order_condition_1 n (restrict_sign_order (real_parameter_region L.a) transform_compatible + restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible) :=
    fun i => nonnegative_family_bound_add (h_loc_13404 i) (hMU i)
  have h_loc_8231 : ∀ e (i : Fin (r + 1)), restrict_sign_order (bou_104 L.a B e) transform_compatible i = restrict_sign_order (bou_104 L.a B e) transform_compatible 0 := by
    intro e i
    funext j μ
    simp only [restrict_sign_order]
    by_cases h : μ ∈ bou_104 L.a B e
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact h_loc_10337 i j μ h.1.2
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have shear_error_le_max : transform_compatible = restrict_sign_order (real_parameter_region L.a) transform_compatible + restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible + restrict_sign_order (scale_set_transform L.a L.lo B) transform_compatible := by
    funext i j μ
    simp only [Pi.add_apply, restrict_sign_order]
    show transform_compatible i j μ = (real_parameter_region L.a).indicator (transform_compatible i j) μ + (⋃ e ∈ E, bou_104 L.a B e).indicator (transform_compatible i j) μ +
      (real_parameter_region L.a ∪ ⋃ e ∈ E, bou_104 L.a B e)ᶜ.indicator (transform_compatible i j) μ
    by_cases h1 : μ ∈ real_parameter_region L.a
    · have h2 : μ ∉ ⋃ e ∈ E, bou_104 L.a B e := fun h => Set.disjoint_left.mp h_le_936 h1 h
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (show μ ∉ (real_parameter_region L.a ∪ ⋃ e ∈ E, bou_104 L.a B e)ᶜ from fun h => h (Or.inl h1)),
        add_zero, add_zero]
    · by_cases h2 : μ ∈ ⋃ e ∈ E, bou_104 L.a B e
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (show μ ∉ (real_parameter_region L.a ∪ ⋃ e ∈ E, bou_104 L.a B e)ᶜ from fun h => h (Or.inr h2)),
          zero_add, add_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem (show μ ∈ (real_parameter_region L.a ∪ ⋃ e ∈ E, bou_104 L.a B e)ᶜ from fun h => h.elim h1 h2),
          zero_add, zero_add]
  have h_le_3252 : restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible = (E.toList.map fun e => restrict_sign_order (bou_104 L.a B e) transform_compatible).sum := by
    funext i j μ
    rw [Finset.sum_map_toList]
    simp only [Finset.sum_apply, restrict_sign_order]
    exact Finset.indicator_biUnion_apply E (fun e => bou_104 L.a B e)
      (fun e _ e' _ eva_108 => bounded_adjoint_indices_disjoint L.a B eva_108) μ
  have hM : optional_residue_weight S n transform_compatible Z₁ s = (optional_residue_weight S n (restrict_sign_order (real_parameter_region L.a) transform_compatible) Z₁ s ⊞₂
      optional_residue_weight S n (restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible) Z₁ s) ⊞₂ optional_residue_weight S n (restrict_sign_order (scale_set_transform L.a L.lo B) transform_compatible) Z₁ s := by
    calc optional_residue_weight S n transform_compatible Z₁ s
        = optional_residue_weight S n (restrict_sign_order (real_parameter_region L.a) transform_compatible + restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible + restrict_sign_order (scale_set_transform L.a L.lo B) transform_compatible) Z₁ s :=
          congrArg (fun t : SignOrderData r => optional_residue_weight S n t Z₁ s) shear_error_le_max
      _ = _ := by rw [optional_residue_weight_add_1 S h_mem_1155 hMr h_loc_16244 s, optional_residue_weight_add_1 S h_loc_13404 hMU h_loc_16244 s]
  have h_mem_2038 : optional_residue_weight S n (restrict_sign_order (real_parameter_region L.a) transform_compatible) Z₁ s ⊞₂ optional_residue_weight S n (restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible) Z₁ s =
      optional_residue_weight S n (restrict_sign_order (real_parameter_region L.a) transform_compatible + restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible) Z₁ s :=
    (optional_residue_weight_add_1 S h_loc_13404 hMU h_loc_16244 s).symm
  have h_le_297 : optional_residue_weight S n (restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible) Z₁ s =
      prime_power_fiber_scaling_finset_sum E (fun e => optional_residue_weight S n (restrict_sign_order (bou_104 L.a B e) transform_compatible) Z₁ (u e)) := by
    rw [h_le_3252, residue_weight_list_sum S h_loc_16244 _ _ h_le_2281 h_loc_8231 s u]
    rfl
  have h_loc_577 : bou_100 Z (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s) := bounded_optional_residue_weight S (ContinuousIntegrals_1.sign_order_of_nonnegative_profile L) int_109 s
  have hFc : bou_100 Z (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s) := bounded_optional_residue_weight S (ContinuousIntegrals_1.sign_order_of_measurable L weight_le) int_109 s
  have hFE : bou_100 Z (prime_power_fiber_scaling_finset_sum E fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) := by
    refine bounded_parameter_foldr _ fun x hx => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact bounded_optional_residue_weight S (ContinuousIntegrals_1.sign_order_of_measurable_set L weight_le e) int_109 (u e)
  have hlo_162 := residue_weight_mem_polar_cone S h_loc_13404 h_loc_16244 s
  have h_loc_17169 := residue_weight_mem_polar_cone S hMU h_loc_16244 s
  have log_size_le := residue_weight_mem_polar_cone S hMr h_loc_16244 s
  have h_mem_1927 : mem_polar_cone_1 (optional_residue_weight S n (restrict_sign_order (real_parameter_region L.a) transform_compatible) Z₁ s ⊞₂ optional_residue_weight S n (restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible) Z₁ s) := by
    rw [h_mem_2038]; exact residue_weight_mem_polar_cone S h_mem_1155 h_loc_16244 s
  have h_mem_2418 : mem_polar_cone_1 ((optional_residue_weight S n (restrict_sign_order (real_parameter_region L.a) transform_compatible) Z₁ s ⊞₂ optional_residue_weight S n (restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible) Z₁ s) ⊞₂
      optional_residue_weight S n (restrict_sign_order (scale_set_transform L.a L.lo B) transform_compatible) Z₁ s) := by
    rw [← hM]; exact residue_weight_mem_polar_cone S h_loc_6215 h_loc_16244 s
  have h_loc_10002 := bounded_optional_residue_weight S h_loc_13404 h_loc_16244 s
  have h_le_5808 := bounded_optional_residue_weight S hMU h_loc_16244 s
  have h_loc_24704 := bounded_optional_residue_weight S hMr h_loc_16244 s
  have h_loc_14307 := (polar_cone_of_indep hI h_mem_1927 log_size_le h_mem_2418 (ModularMeasures.exists_uniform_witt_bound_1 h_loc_10002 h_le_5808) h_loc_24704 (ModularMeasures.exists_uniform_witt_bound_1 h_loc_577 hFE) hFc).2.2
  have h_lt_1185 := (polar_cone_of_indep hI hlo_162 h_loc_17169 h_mem_1927 h_loc_10002 h_le_5808 h_loc_577 hFE).2.2
  have h_loc_18256 := measure_disjoint_coordinate_cells S hW hn h_arg_13283 E (fun e => bou_104 L.a B e) (fun e => measurable_set_bounded_adjoint_indices weight_le e)
    (fun e _ e' _ eva_108 => bounded_adjoint_indices_disjoint L.a B eva_108) (fun e => sign_order_data_of_real_set r L.a L.c L.Gen_100 B e)
    (fun e => restrict_sign_order (bou_104 L.a B e) transform_compatible) (fun e => ContinuousIntegrals_1.sign_order_of_measurable_set L weight_le e) h_le_2281
    (fun e i j μ h => Set.indicator_of_notMem h _) (fun e i j μ h => Set.indicator_of_notMem h _) u
  simp only [fiber_measure_vector]
  rw [hM, binary_sum_comm _ (_ ⊞₂ optional_residue_weight S n (restrict_sign_order (scale_set_transform L.a L.lo B) transform_compatible) Z₁ s), ← h_loc_14307, ← h_lt_1185,
    binary_sum_comm (optional_residue_weight S n (restrict_sign_order (real_parameter_region L.a) transform_compatible) Z₁ s), binary_sum_comm (optional_residue_weight S n (restrict_sign_order (scale_set_transform L.a L.lo B) transform_compatible) Z₁ s),
    binary_sum_comm (optional_residue_weight S n (restrict_sign_order (⋃ e ∈ E, bou_104 L.a B e) transform_compatible) Z₁ s), h_le_297, h_loc_18256]

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure
