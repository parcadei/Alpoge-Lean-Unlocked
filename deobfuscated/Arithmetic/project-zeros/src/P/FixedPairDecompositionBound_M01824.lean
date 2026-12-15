module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.ProjectiveResidueClass_M50558
public import P.FiniteWeightedFiberBound_M01786
public import P.IndexedPresentationEstimate_M11065
public import P.EquivariantFamilyEstimate_M50305
public import P.UniformizationCoord_M01095
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.ConeOfNonnegativeFamily_M90789
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.LexProductLeInvSq_M94218

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeResidueMeasure_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel}

theorem fixed_pair_decomposition_bound {sc : RationalUltrascale} {κ m : ℕ} (hm1 : 1 ≤ m) {q : NormalizedWeightCoordinates κ m → ℕ} [∀ α, NeZero (q α)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) a) (X : ∀ α, characteristic_locus → ZMod (q α)) (hX : ∀ α, siegel_uniformization_1 (X α))
    (wt : NormalizedWeightCoordinates κ m → ℝ≥0) (hwt : ∀ α, (wt α : ℝ) ≤ m) {τ' : ℝ} (hτ : sc.τ ≤ τ') (hτ1 : 2 * τ' ≤ 1)
    (hN : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2) (h_le_6811 : (m : ℝ) ≤ sc.G)
    (h_loc_1208 : (m : ℝ) * sc.e ≤ 1) :
    sc.ω.hol_101 ((Fintype.card (NormalizedWeightCoordinates κ m) + 1) * sc.e) fun P =>
      ∀ E' : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), (∀ α, modular_event_bound τ' (E' α) (exists_uniform_adjoint_residual_bound (X α))) →
        dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => wt α • (J α).Y (X α)))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun α => wt α • w.con_100 P sc.n a (E' α)) ≤
        20 * (Fintype.card (NormalizedWeightCoordinates κ m) + 1) * (m * sc.e) + sc.e +
          Fintype.card (NormalizedWeightCoordinates κ m) * (m * (sc.e + 4 * int_to_lex_product (2 * τ') sc.T)) := by
  classical
  set N := Fintype.card (NormalizedWeightCoordinates κ m) with h_loc_22791
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hY : 1 ≤ sc.Y := by
    have h1 := (sc.exists_computable_growth_exponent P₀ hP₀).2
    have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P₀ hP₀
    linarith
  have hq : ∀ α, ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q α ≤ sc.τ := by
    intro α P hP
    have h_mem_1226 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_le_1176 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by linarith) (sc.exists_computable_growth_exponent P hP).2 _
    have h2 := (J α).hat
    rw [div_le_iff₀ h_mem_1226]
    have : 0 ≤ sc.Y ^ sc.n := by positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_le_1176 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    have h1 := Real.log_le_log (by linarith) (sc.exists_computable_growth_exponent P hP).2
    have h2 := sc.log_bound_eq
    have h3 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have h_exists_53 : ∀ α, ∃ J' : w.EquivariantApproximation sc.ω (q α) sc.n a sc.G sc.G (sc.e + 4 * int_to_lex_product (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    (J α).toEquivariantApproximation.indexed_presentation_estimate w (J α).concatenate_intervals (J α).le_one hτ hτ1 (hq α) hh
  choose J' hJ' using h_exists_53
  have h_loc_15201 := sc.ω.holds_outside_small_exception_finset Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound τ' E (exists_uniform_adjoint_residual_bound (X α)) →
      dist (w.A.map_105 P ((J α).Y (X α))) (w.con_100 P sc.n a E) ≤ sc.e + 4 * int_to_lex_product (2 * τ') sc.T)
    (fun α _ => by
      have h := (J' α).names (X α) (hX α)
      rw [hJ' α] at h
      exact h)
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he0 := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := by
    refine sc.linear_count_le_log_cube.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_le_2578 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have happ : ∀ α ∈ (Finset.univ : Finset (NormalizedWeightCoordinates κ m)),
      w.WeightedFiberEstimate (wt α • (J α).Y (X α)) (m * sc.G) (m * sc.G) (m * sc.e) := by
    intro α _
    have h := FlatUltrafilterModel.WeightedFiberEstimate.smul (w := w) ((J α).approx (X α) (hX α)) (wt α)
    exact FlatUltrafilterModel.WeightedFiberEstimate.mono w h (mul_le_mul_of_nonneg_right (hwt α) (by linarith))
      (mul_le_mul_of_nonneg_right (hwt α) (by linarith)) (mul_le_mul_of_nonneg_right (hwt α) he0.le)
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ 3 * sc.G ^ 2 := by push_cast; exact hN
  have hsum := w.finite_weighted_fiber_bound Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
    (fun α => wt α • (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := m * sc.G) (B₀ := m * sc.G) (e₀ := m * sc.e)
    (e₁ := sc.e) (S := ((N + 1 : ℕ) : ℝ) * (m * sc.G + 2))
    (fun α _ => Inv_100.smul_projection_zero (wt α) (J α).toEquivariantApproximation.toInv_100 (X α) (hX α)) happ (fun _ _ => le_rfl)
    (by nlinarith) (by nlinarith) (mul_pos (by linarith) he0) h_loc_1208 he0 rfl
    (polynomial_cost_le_power (by push_cast; linarith) hN' h_le_2578 h_le_6811 h_loc_1208 (by linarith) he0 he1 sc.bound_trans_eq)
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h_loc_15201 hsum.2) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_loc_22791]
    linarith
  · rintro P _ ⟨hn, hs⟩ E' hle_121
    simp only [one_smul] at hs
    calc dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => wt α • (J α).Y (X α)))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun α => wt α • w.con_100 P sc.n a (E' α))
        ≤ dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => wt α • (J α).Y (X α)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P (wt α • (J α).Y (X α))) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P (wt α • (J α).Y (X α)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α => wt α • w.con_100 P sc.n a (E' α)) := dist_triangle _ _ _
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ α, dist (w.A.map_105 P (wt α • (J α).Y (X α))) (wt α • w.con_100 P sc.n a (E' α)) :=
          add_le_add hs (dist_finset_sum_le_sum_dist_1 _ _ _)
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ _α : NormalizedWeightCoordinates κ m, (m : ℝ) * (sc.e + 4 * int_to_lex_product (2 * τ') sc.T) := by
          gcongr with α
          rw [map_to_residue_field_smul_1, MetricCone.dist_smul_smul]
          exact mul_le_mul (hwt α) (hn α (Finset.mem_univ _) (E' α) (hle_121 α)) dist_nonneg (by linarith)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_loc_22791]
          push_cast
          ring

theorem residue_label_row {κ m M : ℕ} [NeZero M] (b : ℤ) (Z : NormalizedWeightCoordinates κ m → ZMod M) (k : Fin κ) (i : Fin (m + 1)) :
    exists_unique_power_series_lift (b : ZMod M) (fun l => Z (k, l)) i = exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => M) b Z (k, i) := by
  classical
  simp only [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct, exists_unique_controlled_labelling]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (m + 1) => i < l)]
  have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => ¬ i < l),
      ((l : ℕ).choose i : ZMod M) * (b : ZMod M) ^ ((l : ℕ) - i) * Z (k, l) = Z (k, i) := by
    rw [Finset.sum_eq_single_of_mem i (by simp)]
    · simp
    · intro l hl eva_108
      have hli : (l : ℕ) < i := by
        have := (Finset.mem_filter.mp hl).2
        have : l < i := lt_of_le_of_ne (not_lt.mp this) eva_108
        exact this
      simp [Nat.choose_eq_zero_of_lt hli]
  rw [h2, add_comm]
  congr 1
  push_cast
  simp

theorem nat_sub_smul_eq_nnreal_sub_smul {m : ℕ} (i : Fin (m + 1)) (a : ℕ → ℝ → ℝ≥0) :
    ((m : ℕ) - (i : ℕ)) • a = ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • a := by
  funext j μ
  simp [nsmul_eq_mul]

variable {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

theorem exists_pairing_cone_filtration {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    {E' : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hle_121 : siegel_uniformization_1 fun o α => E' α o) :
    ∃ 𝒦 : Set (w.core P).W'.M.F, AdditivePairingCone 𝒦 ∧ (∀ α, sum_filtration_increments (w.sys P h7) n a (E' α) ∈ 𝒦) ∧
      ∀ y ∈ 𝒦, mem_polar_cone_1 y :=
  exists_pairing_cone_subset_polar (joint_observable_of_uniformization hle_121) fun α =>
    ⟨(Cone.equivariant_sum_filtration_increments (w.sys P h7) ha).preserved_under_nonneg_shift _ (uniformization_coord hle_121 α),
      (Cone.equivariant_sum_filtration_increments (w.sys P h7) ha).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_coord hle_121 α)⟩

theorem uniformization_residue_labels {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (b : ℤ)
    (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hle_121 : siegel_uniformization_1 fun o α => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α)
    {𝒦 : Set (w.core P).W'.M.F} (hK : AdditivePairingCone 𝒦)
    (hmem : ∀ α, sum_filtration_increments (w.sys P h7) n a
      (fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) ∈ 𝒦) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
      optional_residue_weight (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b)) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • sum_filtration_increments (w.sys P h7) n a
      (fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) := by
  have h_loc_5629 : ∀ (k : Fin κ) (i : Fin (m + 1)),
      sum_filtration_increments (w.sys P h7) n (((m : ℕ) - (i : ℕ)) • a) (fun o => exists_unique_power_series_lift (b : ZMod ((P : ℕ) ^ n))
        (fun l => E (k, l) o) i) =
      ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • sum_filtration_increments (w.sys P h7) n a
        (fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
    intro k i
    have wed_100 : (fun o => exists_unique_power_series_lift (b : ZMod ((P : ℕ) ^ n)) (fun l => E (k, l) o) i) =
        fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i) := by
      funext o; exact residue_label_row b (fun β => E β o) k i
    rw [wed_100, nat_sub_smul_eq_nnreal_sub_smul i a]
    exact Cone.sum_filtration_increments_smul (w.sys P h7) ha _ ((joint_iff_marginals_and_independence.1 hle_121).1 (k, i))
  calc (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
      optional_residue_weight (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b))
      = prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin (m + 1) =>
          ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • sum_filtration_increments (w.sys P h7) n a
            (fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
        refine finset_sum_character_congr_1 fun k _ => ?_
        simp only [optional_residue_weight, theta_signed_value, Cone.homogeneous_mem_span_of_degree_gt]
        exact finset_sum_character_congr_1 fun i _ => h_loc_5629 k i
    _ = _ := by
        have height_bound_prod := hK.sum_character_prod_type (σ := Fin κ) (τ := Fin (m + 1))
          (w := fun q : Fin κ × Fin (m + 1) => ((m : ℝ≥0) - ((q.2 : ℕ) : ℝ≥0)) • sum_filtration_increments (w.sys P h7) n a
            (fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) q))
          (fun q => hK.smul _ _ (hmem q))
        exact height_bound_prod.symm

theorem filtration_sum_mem_cone {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (h_loc_22855 : ∀ α, siegel_uniformization_1 (E α)) {𝒦 : Set (w.core P).W'.M.F} (hK : AdditivePairingCone 𝒦)
    (hmem : ∀ α : NormalizedWeightCoordinates κ m, sum_filtration_increments (w.sys P h7) n a (E (α.1, Fin.rev α.2)) ∈ 𝒦) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
      optional_residue_weight (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
      sum_filtration_increments (w.sys P h7) n a (E (α.1, Fin.rev α.2)) := by
  classical
  set u : NormalizedWeightCoordinates κ m → (w.core P).W'.M.F := fun α => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
    sum_filtration_increments (w.sys P h7) n a (E (α.1, Fin.rev α.2)) with h_arg_6372
  have hu : ∀ α, u α ∈ 𝒦 := fun α => hK.smul _ _ (hmem α)
  have h_loc_5629 : ∀ (k : Fin κ) (i : Fin (m + 1)),
      sum_filtration_increments (w.sys P h7) n (((m : ℕ) - ((Fin.rev i : Fin (m + 1)) : ℕ)) • a) (fun o => E (k, i) o) =
        u (k, Fin.rev i) := by
    intro k i
    simp only [h_arg_6372, Fin.rev_rev]
    rw [nat_sub_smul_eq_nnreal_sub_smul (Fin.rev i) a]
    exact Cone.sum_filtration_increments_smul (w.sys P h7) ha _ (h_loc_22855 (k, i))
  set e : Fin κ × Fin (m + 1) → NormalizedWeightCoordinates κ m := fun q => (q.1, Fin.rev q.2) with h_arg_13085
  have he : ∀ x ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))), ∀ y ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))),
      e x = e y → x = y := by
    intro x _ y _ h
    simp only [h_arg_13085, Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.1 h.2
  have h_loc_2541 : (Finset.univ : Finset (Fin κ × Fin (m + 1))).image e = Finset.univ :=
    Finset.image_univ_of_surjective fun q => ⟨(q.1, Fin.rev q.2), by simp [h_arg_13085]⟩
  calc (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
      optional_residue_weight (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none)
      = prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin (m + 1) => u (k, Fin.rev i) := by
        refine finset_sum_character_congr_1 fun k _ => ?_
        simp only [optional_residue_weight, signed_theta_value, Cone.homogeneous_mem_span_of_degree_gt, Function.comp]
        exact finset_sum_character_congr_1 fun i _ => h_loc_5629 k i
    _ = prime_power_fiber_scaling_finset_sum Finset.univ fun q : Fin κ × Fin (m + 1) => u (e q) :=
        (hK.sum_character_prod_type (σ := Fin κ) (τ := Fin (m + 1)) (w := fun q => u (e q)) fun q => hu _).symm
    _ = prime_power_fiber_scaling_finset_sum ((Finset.univ : Finset (Fin κ × Fin (m + 1))).image e) u :=
        metric_cone_finite_family_bound hK u hu e Finset.univ he
    _ = prime_power_fiber_scaling_finset_sum Finset.univ u := by rw [h_loc_2541]

end ExtendedRiemannHypothesis_1.PrimeResidueMeasure_3
