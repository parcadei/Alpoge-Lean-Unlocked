module
public import P.MeasurableSetBoundedAdjointIndices_M34132
public import P.SumLeBilinearFormFinsetSum_M68287
public import P.MeasurableSetBoundedAdjointIndices_M85189
public import P.UniformizationRowSum_M79874

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ResidueCones

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem fiber_measure_vector_eq_fold (hW : pri_102) (int_109 : siegel_uniformization_1 Z) (L : Non_100 p n) {B : Set ℝ} (hB : MeasurableSet B)
    (u : ℕ → marked_geometric_fiber) (l : List ℕ) (hl : l.Nodup) :
    mem_polar_cone_1 ((l.map fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil =>
    intro q _
    simp
  | cons k l ih =>
    have hnd := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    refine polar_cone_mem_add S hW int_109 (measurable_set_bounded_adjoint_indices _ hB k)
      ⟨_, u k, ContinuousIntegrals_1.sign_order_of_measurable_set L hB k, sign_order_comparison _ _ _ _ k, rfl⟩ ?_ (ih hnd.2)
    refine fold_zero_or_box_sum S _ (fun e => ContinuousIntegrals_1.sign_order_of_measurable_set L hB e) u _ l fun j hj => ?_
    have hjk : j ≠ k := fun h => hnd.1 (h ▸ hj)
    exact sign_order_support_mono (disjoint_bounded_adjoint_indices _ B hjk).subset_compl_right (sign_order_comparison _ _ _ _ j)

theorem fiber_measure_vector_polar_and_bounded (hW : pri_102) (int_109 : siegel_uniformization_1 Z) (L : Non_100 p n) {B : Set ℝ} (hB : MeasurableSet B)
    (s : marked_geometric_fiber) (u : ℕ → marked_geometric_fiber) : mem_polar_cone_1 (fiber_measure_vector S L B Z s u) ∧ bou_100 Z (fiber_measure_vector S L B Z s u) := by
  have h_loc_19709 : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum (sca_112 L.a L.lo) fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) :=
    fiber_measure_vector_eq_fold S hW int_109 L hB u (sca_112 (L.a : ℝ) L.lo).toList (Finset.nodup_toList _)
  have h_loc_15247 : ∀ J : Set ℝ, (∀ e ∈ sca_112 (L.a : ℝ) L.lo, bou_104 L.a B e ⊆ J) →
      (prime_power_fiber_scaling_finset_sum (sca_112 L.a L.lo) fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) = 0 ∨
        BoxSumClosure (theta_interval_set S n Z J) (prime_power_fiber_scaling_finset_sum (sca_112 L.a L.lo) fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) :=
    fun J blo_104 => fold_zero_or_box_sum S _ (fun e => ContinuousIntegrals_1.sign_order_of_measurable_set L hB e) u J (sca_112 (L.a : ℝ) L.lo).toList fun e he =>
      sign_order_support_mono (blo_104 e (Finset.mem_toList.1 he)) (sign_order_comparison _ _ _ _ e)
  have h_le_7125 : ∀ e ∈ sca_112 (L.a : ℝ) L.lo, bou_104 L.a B e ⊆ (scale_set_transform L.a L.lo B)ᶜ := fun e he μ hμ => by
    simp only [scale_set_transform, compl_compl]
    exact Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨e, he, hμ⟩)
  have h_mem_2352 : real_parameter_region (L.a : ℝ) ⊆ (scale_set_transform L.a L.lo B)ᶜ := fun μ hμ => by
    simp only [scale_set_transform, compl_compl]
    exact Set.mem_union_left _ hμ
  have hhi : optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s ∈ theta_interval_set S n Z (real_parameter_region L.a) :=
    ⟨_, s, ContinuousIntegrals_1.sign_order_of_nonnegative_profile L, sign_order_real_region_condition _ _ _, rfl⟩
  have hcst : optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s ∈ theta_interval_set S n Z (scale_set_transform L.a L.lo B) :=
    ⟨_, s, ContinuousIntegrals_1.sign_order_of_measurable L hB, sign_order_scale_transform_condition _ _ _ _ _, rfl⟩
  have h1 := polar_cone_mem_add S hW int_109 (measurable_parameter_region _) hhi
    (h_loc_15247 _ fun e _ μ hμ => hμ.1.2) h_loc_19709
  have hy : BoxSumClosure (theta_interval_set S n Z (scale_set_transform L.a L.lo B)ᶜ) (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s ⊞₂
      prime_power_fiber_scaling_finset_sum (sca_112 L.a L.lo) fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) := by
    have h_loc_22011 := theta_interval_set_mono S h_mem_2352 hhi
    rcases h_loc_15247 _ h_le_7125 with h | h
    · rw [h, box_zero_eq_top]
      exact BoxSumClosure.pt h_loc_22011
    · exact BoxSumClosure.box (BoxSumClosure.pt h_loc_22011) h
  have h2 := polar_cone_mem_add S hW int_109 (measurable_set_scale_transform _ _ hB) hcst (Or.inr hy) h1
  refine ⟨?_, ?_⟩
  · unfold fiber_measure_vector
    rw [binary_sum_comm _ (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s)]
    exact h2
  · exact bounded_parameter_set_add (bounded_of_theta_box_sum_closure S int_109 hy) (bounded_optional_residue_weight S (ContinuousIntegrals_1.sign_order_of_measurable L hB) int_109 s)

theorem optional_residue_weight_reindex {a : SignOrderData r} (ha : sign_order_condition_1 n a) (g : residue_coordinate_space) {E : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 E) (v : marked_geometric_fiber) : g • optional_residue_weight S n a E v = optional_residue_weight S n a (prime_power_lift_condition_reindex g E) v := by
  cases v with
  | none => exact (com_125.Cone.equivariant_of_nonnegative_bounds S (fun i => ha _)).eqv g E hE
  | some w => exact (com_125.Cone.equivariant_of_nonnegative_bounds S ha).eqv g _ (witt_coefficient_submodule_membership.uniformization_int_smul hE _)

theorem equivariant_fiber_measure_vector (L : Non_100 p n) {B : Set ℝ} (hB : MeasurableSet B) (s : marked_geometric_fiber) (u : ℕ → marked_geometric_fiber) :
    Eqv fun Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n) => fiber_measure_vector S L B Z s u := by
  intro g E hE
  show g • fiber_measure_vector S L B E s u = fiber_measure_vector S L B (prime_power_lift_condition_reindex g E) s u
  have hk : ∀ e v, g • optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) E v = optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) (prime_power_lift_condition_reindex g E) v :=
    fun e v => optional_residue_weight_reindex S (ContinuousIntegrals_1.sign_order_of_measurable_set L hB e) g hE v
  simp only [fiber_measure_vector, smul_box_add, smul_finset_sum_character_1, hk, optional_residue_weight_reindex S (ContinuousIntegrals_1.sign_order_of_nonnegative_profile L) g hE,
    optional_residue_weight_reindex S (ContinuousIntegrals_1.sign_order_of_measurable L hB) g hE]

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ResidueCones

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}

theorem fiber_measure_vector_mem_polar_cone (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {B : Set ℝ} (hB : profile_set_condition L B) (s : marked_geometric_fiber) (u : ℕ → marked_geometric_fiber) :
    (∀ Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 Z → mem_polar_cone_1 (fiber_measure_vector S L B Z s u) ∧ bou_100 Z (fiber_measure_vector S L B Z s u)) ∧
      Eqv fun Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n) => fiber_measure_vector S L B Z s u :=
  ⟨fun _ int_109 => ResidueCones.fiber_measure_vector_polar_and_bounded S hW int_109 L hB.1 s u, ResidueCones.equivariant_fiber_measure_vector S L hB.1 s u⟩

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
