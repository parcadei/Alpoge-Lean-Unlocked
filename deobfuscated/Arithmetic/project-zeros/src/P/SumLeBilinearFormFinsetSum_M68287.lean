module
public import P.NonnegativeBoundProfile_M19487
public import P.BoundedOfThetaBoxSumClosure_M56884
public import P.MarkedFiberSectionEstimate_M74170
public import P.MeasurableSetBoundedAdjointIndices_M85189
public import P.IntegrableLocalMeanMul_M52063
public import P.PrimeResidueSumBound_M68884
public import P.NonnegativeFamilyOfDegreeLe_M85237
public import P.PairingResidueWeights_M05742
public import P.PolynomialExpressionBoundMapOfMonomial_M47207
public import P.EventFunctionalMono_M01722

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

def fiber_measure_vector (L : Non_100 p n) (B : Set ℝ) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (s : marked_geometric_fiber) (u : ℕ → marked_geometric_fiber) :
    W.M.F :=
  optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s ⊞₂
    (prime_power_fiber_scaling_finset_sum (sca_112 L.a L.lo) fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) ⊞₂
    optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s

namespace ContinuousMeasure_9

theorem sum_pairings_le_pairing_foldr (z : W.M.F) (l : List W.M.F) :
    (l.map (matrix_family_bilinear_form z)).sum ≤ matrix_family_bilinear_form z (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have h := pairing_box_add_of_opposite z x (l.foldr (· ⊞₂ ·) 0)
    linarith

theorem sum_le_bilinear_form_finset_sum {σ : Type} (z : W.M.F) (s : Finset σ) (u : σ → W.M.F) :
    ∑ i ∈ s, matrix_family_bilinear_form z (u i) ≤ matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) := by
  have h := sum_pairings_le_pairing_foldr z (s.toList.map u)
  rw [List.map_map, Finset.sum_map_toList] at h
  exact h

theorem foldr_eq_zero_or_box_sum_closure {G : Set W.M.F} (l : List W.M.F) (hl : ∀ x ∈ l, x ∈ G) :
    l.foldr (· ⊞₂ ·) 0 = 0 ∨ BoxSumClosure G (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    have hx : x ∈ G := hl x (by simp)
    right
    rcases ih (fun y hy => hl y (by simp [hy])) with h | h
    · simp only [List.foldr_cons]
      rw [h, box_zero_eq_top]
      exact BoxSumClosure.pt hx
    · exact BoxSumClosure.box (BoxSumClosure.pt hx) h

theorem sum_eq_zero_or_mem_box_closure {σ : Type} {G : Set W.M.F} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ G) : prime_power_fiber_scaling_finset_sum s u = 0 ∨ BoxSumClosure G (prime_power_fiber_scaling_finset_sum s u) := by
  refine foldr_eq_zero_or_box_sum_closure (s.toList.map u) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem sign_order_support_mono {I J : Set ℝ} (hIJ : I ⊆ J) {t : SignOrderData r} (ht : sign_order_condition I t) : sign_order_condition J t :=
  fun i j μ hμ => ht i j μ fun h => hμ (hIJ h)

theorem pairwise_disjoint_bounded_adjoint_indices (a : ℝ) (B : Set ℝ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) fun e => bou_104 a B e := by
  intro e _ e' _ eva_108
  show Disjoint (bou_104 a B e) (bou_104 a B e')
  refine Set.disjoint_left.2 fun μ h1 h2 => ?_
  have h_loc_21736 : |a - e * μ| < μ / 3 := h1.2
  have h2' : |a - e' * μ| < μ / 3 := h2.2
  have hμ : 0 < μ := by
    have := abs_nonneg (a - e * μ)
    linarith
  rcases abs_lt.1 h_loc_21736 with ⟨h_le_8729, h1b⟩
  rcases abs_lt.1 h2' with ⟨h_loc_13632, h2b⟩
  rcases Nat.lt_or_gt_of_ne eva_108 with h | h
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith

end ContinuousMeasure_9

theorem measure_bound_of_section (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {B : Set ℝ} (hB : profile_set_condition L B)
    (s : marked_geometric_fiber) :
    ∃ u : ℕ → marked_geometric_fiber, ∀ Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 Z →
      dist (marked_projective_value S L r N ℓ (fun _ => 0) Z s)
        (fiber_measure_vector S L B Z s u ⊞₂ real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 ≤ prime_measure_bound_2 p r n := by
  classical
  have h_loc_2794 := ContinuousIntegrals_1.sign_order_of_nonnegative_profile (r := r) L
  have h_iff_20 := fun e => ContinuousIntegrals_1.sign_order_of_measurable_set (r := r) L hB.1 e
  have hme_102 := ContinuousIntegrals_1.sign_order_of_measurable (r := r) L hB.1
  have ind_103 : ∀ e : ℕ, ∃ v : marked_geometric_fiber, Odd e → ∀ Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 Z →
      isi_100 (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z v) ^ 2 ≤
        matrix_family_bilinear_form (marked_projective_value S L r N ℓ (fun _ => 0) Z s) (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z v) := by
    intro e
    by_cases he : Odd e
    · have hfix : ∀ v ∈ N, bou_100 (fun _ : characteristic_locus => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ g _ => pri_109 g
      obtain ⟨v, wed_100⟩ := marked_fiber_section_estimate S hW hn hp hrp L hN ℓ hℓ hB he s
      exact ⟨v, fun _ Z int_109 => wed_100 Z hfix int_109 (ResidueSums.indep_const_of_loc int_109.1)⟩
    · exact ⟨s, fun h => absurd h he⟩
  choose u hu' using ind_103
  refine ⟨u, fun Z int_109 => ?_⟩
  have hu : ∀ e : ℕ, Odd e → isi_100 (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) ^ 2 ≤
      matrix_family_bilinear_form (marked_projective_value S L r N ℓ (fun _ => 0) Z s) (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) :=
    fun e he => hu' e he Z int_109
  rw [fiber_measure_vector, ContinuousMeasureTheory_1.finite_point_modification_zero_1 N (s.exists_multiple_of_eigenvalue_mem p), box_zero_eq_top]
  have h_loc_23133 : MeasurableSet (real_parameter_region (L.a : ℝ)) := by
    unfold real_parameter_region
    exact measurableSet_le measurable_const measurable_id
  have h_le_2504 : ∀ e : ℕ, MeasurableSet (bou_104 (L.a : ℝ) B e) := fun e =>
    (hB.1.diff h_loc_23133).inter (measurableSet_lt
      ((by fun_prop : Continuous fun μ : ℝ => |(L.a : ℝ) - e * μ|).measurable)
      ((by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable))
  have h_loc_1019 : MeasurableSet (scale_set_transform (L.a : ℝ) L.lo B) :=
    (h_loc_23133.union (Finset.measurableSet_biUnion _ fun e _ => h_le_2504 e)).compl
  have h_loc_459 : sign_order_condition (real_parameter_region (L.a : ℝ)) (sign_order_data_of_two_families r L.a L.b L.c) := by
    intro i j μ hμ
    simp [sign_order_data_of_two_families, Set.indicator, hμ]
  have h_loc_13278 : ∀ e, sign_order_condition (bou_104 (L.a : ℝ) B e) (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) := by
    intro e i j μ hμ
    simp [sign_order_data_of_real_set, Set.indicator, hμ]
  have h_loc_11327 : sign_order_condition (scale_set_transform (L.a : ℝ) L.lo B) (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) := by
    intro i j μ hμ
    simp [sign_order_data_of_bound_families, Set.indicator, hμ]
  have h_loc_1334 : ∀ e, bou_104 (L.a : ℝ) B e ⊆ (real_parameter_region (L.a : ℝ))ᶜ := fun e μ hμ => hμ.1.2
  have h_loc_7333 : real_parameter_region (L.a : ℝ) ⊆ (scale_set_transform (L.a : ℝ) L.lo B)ᶜ := fun μ hμ hr => hr (Or.inl hμ)
  have h_mem_1519 : ∀ e ∈ sca_112 (L.a : ℝ) L.lo, bou_104 (L.a : ℝ) B e ⊆ (scale_set_transform (L.a : ℝ) L.lo B)ᶜ :=
    fun e he μ hμ hr => hr (Or.inr (Set.mem_biUnion he hμ))
  have hsq : ∀ {t : SignOrderData r}, sign_order_condition_1 n t → ∀ v : marked_geometric_fiber, isi_100 (optional_residue_weight S n t Z v) ^ 2 = sign_order_distance p n t t := by
    intro t ht v
    rw [← pairing_self_eq_norm_sq]
    exact pairing_residue_weights S ht ht int_109 v
  have hnorm := ContinuousIntegrals_1.marked_fiber_section_observable S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : characteristic_locus => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => pri_109 g) int_109 (ResidueSums.indep_const_of_loc int_109.1) hB s
  have h0 : isi_100 (real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 = 0 := by
    rw [ContinuousMeasureTheory_1.finite_point_modification_zero_1 N (s.exists_multiple_of_eigenvalue_mem p), prime_local_map_zero]; norm_num
  rw [h0, add_zero] at hnorm
  rw [← hsq h_loc_2794 s, ← hsq hme_102 s,
    Finset.sum_congr rfl fun e _ => (hsq (h_iff_20 e) (u e)).symm] at hnorm
  have h_loc_1985 := ContinuousIntegrals_1.marked_fiber_section_bound S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : characteristic_locus => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => pri_109 g) int_109 (ResidueSums.indep_const_of_loc int_109.1) s
  have h_le_2895 := ContinuousIntegrals_1.marked_fiber_section_comparison S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : characteristic_locus => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => pri_109 g) int_109 (ResidueSums.indep_const_of_loc int_109.1) hB s
  set h := marked_projective_value S L r N ℓ (fun _ => 0) Z s with hh
  set A := optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s with hA
  set X := prime_power_fiber_scaling_finset_sum (sca_112 L.a L.lo) fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e) with hX
  set C := optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s with hC
  have h_loc_6197 : X = 0 ∨ BoxSumClosure (theta_interval_set S n Z (real_parameter_region (L.a : ℝ))ᶜ) X :=
    ContinuousMeasure_9.sum_eq_zero_or_mem_box_closure _ _ fun e _ =>
      ⟨_, u e, h_iff_20 e, ContinuousMeasure_9.sign_order_support_mono (h_loc_1334 e) (h_loc_13278 e), rfl⟩
  have h_le_5470 : matrix_family_bilinear_form A X ≤ 0 := by
    rcases h_loc_6197 with h0 | hw
    · rw [h0, bilinear_form_zero_right]
    · exact theta_complement_closure_bound S hW hn int_109 h_loc_23133 h_loc_2794 h_loc_459 s hw
  have h_loc_12764 : BoxSumClosure (theta_interval_set S n Z (scale_set_transform (L.a : ℝ) L.lo B)ᶜ) (A ⊞₂ X) := by
    have h_mem_204 : A ∈ theta_interval_set S n Z (scale_set_transform (L.a : ℝ) L.lo B)ᶜ :=
      ⟨_, s, h_loc_2794, ContinuousMeasure_9.sign_order_support_mono h_loc_7333 h_loc_459, rfl⟩
    rcases ContinuousMeasure_9.sum_eq_zero_or_mem_box_closure (G := theta_interval_set S n Z (scale_set_transform (L.a : ℝ) L.lo B)ᶜ)
        (sca_112 L.a L.lo) (fun e => optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e))
        (fun e he => ⟨_, u e, h_iff_20 e, ContinuousMeasure_9.sign_order_support_mono (h_mem_1519 e he) (h_loc_13278 e), rfl⟩) with h0 | hw
    · rw [← hX] at h0
      rw [h0, box_zero_eq_top]
      exact BoxSumClosure.pt h_mem_204
    · exact BoxSumClosure.box (BoxSumClosure.pt h_mem_204) hw
  have h_le_3361 : matrix_family_bilinear_form (A ⊞₂ X) C ≤ 0 := by
    rw [matrix_family_pairing_comm]
    exact theta_complement_closure_bound S hW hn int_109 h_loc_1019 hme_102 h_loc_11327 s h_loc_12764
  have h_loc_22134 : isi_100 X ^ 2 = ∑ e ∈ sca_112 L.a L.lo, isi_100 (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) ^ 2 :=
    sign_order_family_bound_2 S hW hn int_109 (sca_112 L.a L.lo) (fun e => bou_104 (L.a : ℝ) B e) h_le_2504
      (ContinuousMeasure_9.pairwise_disjoint_bounded_adjoint_indices _ _ _) (fun e => sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) h_iff_20 h_loc_13278 u
  have h_loc_13634 : isi_100 (A ⊞₂ X ⊞₂ C) ^ 2 ≤ isi_100 A ^ 2 +
      ∑ e ∈ sca_112 L.a L.lo, isi_100 (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) ^ 2 + isi_100 C ^ 2 := by
    rw [norm_add_sq_1 (A ⊞₂ X) C, norm_add_sq_1 A X, h_loc_22134]
    linarith
  have h_le_3962 : ∑ e ∈ sca_112 L.a L.lo, isi_100 (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e)) ^ 2 ≤ matrix_family_bilinear_form h X := by
    refine le_trans (Finset.sum_le_sum fun e he => hu e (Finset.mem_filter.1 he).2) ?_
    exact ContinuousMeasure_9.sum_le_bilinear_form_finset_sum h _ _
  have h_loc_541 : matrix_family_bilinear_form h A + matrix_family_bilinear_form h X + matrix_family_bilinear_form h C ≤ matrix_family_bilinear_form h (A ⊞₂ X ⊞₂ C) := by
    have h1 := pairing_box_add_of_opposite h (A ⊞₂ X) C
    have h2 := pairing_box_add_of_opposite h A X
    linarith
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = isi_100 x ^ 2 + isi_100 x' ^ 2 - 2 * matrix_family_bilinear_form x x' := by
    intro x x'
    unfold matrix_family_bilinear_form
    ring
  rw [hd]
  linarith

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
