module

public import P.PrimeResidueTransform_M13618
public import P.ClassificationErrorLogBound_M55972
public import P.ScaleErrorLeNegMulBound_M41967
public import P.MatrixFactorZero_M50049
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.DistLeOfObservableFamilyClose_M80661
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.BoundedAndZeroSmul_M44795
public import P.FinitePolynomialSystemEstimate_M26091
public import P.ProjMem_M64211
public import P.FinsetSumMemCone_M52545
public import P.MeasureOrLeAdd_M95603
public import P.ExistsBoundedIndexSpanningFamily_M22129
public import P.NonnegativeFamilyBoundZero_M16394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureFilter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17
open Ari_102.Pri_101 Matrix Had_100

variable {w : com_125.FlatUltrafilterModel}

section Gen
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type}

theorem finset_sum_mem_closed (S : Set W.M.F) (h0 : (0 : W.M.F) ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, x ⊞₂ y ∈ S)
    (s : Finset ι) (u : ι → W.M.F) (hu : ∀ i ∈ s, u i ∈ S) : prime_power_fiber_scaling_finset_sum s u ∈ S := by
  unfold prime_power_fiber_scaling_finset_sum
  have : ∀ l : List ι, (∀ i ∈ l, u i ∈ S) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ S := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      exact hb _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact this _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem smul_finset_character_sum (g : residue_coordinate_space) (s : Finset ι) (u : ι → W.M.F) : g • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => g • u i := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => simp [pri_109]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_box_add, ih]

theorem dist_sum_le_sum_dist_1 (s : Finset ι) (u u' : ι → W.M.F) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold prime_power_fiber_scaling_finset_sum
  have : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map u').foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)
  exact (this _).trans (le_of_eq (Finset.sum_map_toList s fun i => dist (u i) (u' i)))

end Gen


section Table
variable (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {r : ℕ}

theorem uniformization_int_smul {Z : characteristic_locus → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (int_109 : siegel_uniformization_1 Z) (u : ℤ) :
    siegel_uniformization_1 fun o => exists_unique_power_series_lift (u : ZMod ((P : ℕ) ^ n)) (Z o) := by
  refine int_109.comp (prime_condition_of_surjective (scalar_step_matrix r (u : ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom fun y => ⟨scalar_step_matrix r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y, ?_⟩)
  show scalar_step_matrix r (u : ZMod ((P : ℕ) ^ n)) *ᵥ (scalar_step_matrix r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, matrix_family_mul, add_neg_cancel, matrix_factor_zero, Matrix.one_mulVec]

theorem residue_weight_equivariant {a : SignOrderData r} (ha : sign_order_condition_1 n a) (v : marked_geometric_fiber) :
    Eqv fun Z : characteristic_locus → Fin (r + 1) → ZMod ((P : ℕ) ^ n) => optional_residue_weight (w.sys P h7) n a Z v := by
  intro g Z int_109
  cases v with
  | none => exact (com_125.Cone.equivariant_of_nonnegative_bounds (w.sys P h7) fun i => ha (Fin.rev i)).eqv g Z int_109
  | some u => exact (com_125.Cone.equivariant_of_nonnegative_bounds (w.sys P h7) ha).eqv g _ (uniformization_int_smul P n int_109 u)

theorem residue_weight_dist_bound_1 {a : SignOrderData r} (ha : sign_order_condition_1 n a) {ϱ : ℝ≥0} (h_loc_1054 : ∀ i, ∀ μ ∈ ima_100 (P : ℕ), a i 0 μ ≤ ϱ)
    (v : marked_geometric_fiber) {Z₁ Z₂ : characteristic_locus → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : siegel_uniformization_1 Z₁) (h₂ : siegel_uniformization_1 Z₂) :
    dist (optional_residue_weight (w.sys P h7) n a Z₁ v) (optional_residue_weight (w.sys P h7) n a Z₂ v) ≤ 4 * ϱ * √(H fun o => Z₁ o - Z₂ o) := by
  cases v with
  | none =>
    exact com_125.Cone.dist_homogeneous_span_le_entropy (w.sys P h7) (fun i => ha (Fin.rev i)) (fun i μ hμ => h_loc_1054 (Fin.rev i) μ hμ) h₁ h₂
  | some u =>
    refine (com_125.Cone.dist_homogeneous_span_le_entropy (w.sys P h7) ha h_loc_1054 (uniformization_int_smul P n h₁ u) (uniformization_int_smul P n h₂ u)).trans ?_
    gcongr
    refine entropy_le_of_observable ((h₁.1.exi_114 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
    simp only [exists_unique_power_series_lift, ← Matrix.mulVec_sub]
    exact congrArg _ h

end Table

section FiniteIndexData_1
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)

theorem siegel_uniformization_section {E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) (φ : Φ) :
    siegel_uniformization_1 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  classical
  refine hE.comp (prime_condition_of_surjective (AddMonoidHom.pi fun l : Fin (r + 1) =>
    Pi.evalAddMonoidHom (fun _ : Φ × Fin (r + 1) => ZMod ((P : ℕ) ^ n)) (φ, l)) fun y =>
      ⟨fun α => if α.1 = φ then y α.2 else 0, ?_⟩)
  funext l
  show (if (φ, l).1 = φ then y (φ, l).2 else 0) = y l
  simp

theorem smul_fiber_residue_weight (h7 : 7 ≤ (P : ℕ)) (a : Φ → SignOrderData r) (ha : ∀ φ, sign_order_condition_1 n (a φ)) (v : marked_geometric_fiber)
    {E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) (g : residue_coordinate_space) :
    g • fiber_residue_weight (w := w) P n a E v = fiber_residue_weight (w := w) P n a (prime_power_lift_condition_reindex g E) v := by
  unfold fiber_residue_weight
  simp only [h7, ↓reduceDIte]
  rw [smul_finset_character_sum]
  refine finset_sum_character_congr_1 fun φ _ => ?_
  exact residue_weight_equivariant P h7 n (ha φ) v g _ (siegel_uniformization_section P n hE φ)

theorem uniformization_pair_comparison (h7 : 7 ≤ (P : ℕ)) (a : Φ → SignOrderData r) (ha : ∀ φ, sign_order_condition_1 n (a φ)) {ϱ : ℝ≥0}
    (h_loc_1054 : ∀ φ i, ∀ μ ∈ ima_100 (P : ℕ), a φ i 0 μ ≤ ϱ) (v : marked_geometric_fiber)
    {E₁ E₂ : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : siegel_uniformization_1 E₁) (h₂ : siegel_uniformization_1 E₂) :
    dist (fiber_residue_weight (w := w) P n a E₁ v) (fiber_residue_weight (w := w) P n a E₂ v) ≤
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
  unfold fiber_residue_weight
  simp only [h7, ↓reduceDIte]
  refine (dist_sum_le_sum_dist_1 _ _ _).trans ?_
  have hsum : ∑ _φ : Φ, (4 * (ϱ : ℝ) * √(H fun o => E₁ o - E₂ o)) =
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun φ _ => ?_
  refine (residue_weight_dist_bound_1 P h7 n (ha φ) (h_loc_1054 φ) v (siegel_uniformization_section P n h₁ φ) (siegel_uniformization_section P n h₂ φ)).trans ?_
  gcongr
  refine entropy_le_of_observable ((h₁.1.exi_114 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
  funext l
  have := congrFun h (φ, l)
  simpa using this

end FiniteIndexData_1

section SquareCornerBounds
variable {K : Type} [Field K] {W : NormalizedMeasureAction K}

theorem prime_family_scale_estimate {Γ : Type} (Z : characteristic_locus → Γ) {η : ℝ} {u : W.M.F}
    (h : ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → dist (g • u) u ≤ η) : ∃ q : W.M.F, bou_100 Z q ∧ dist q u ≤ η := by
  let G : Subgroup residue_coordinate_space := trace_span_of_paired_scalars (Setoid.ker Z)
  have : IsIsometricSMul G W.M.F := ⟨fun c => isometry_smul W.M.F (c : residue_coordinate_space)⟩
  have hK : NonemptyClosedConvexSet (Set.univ : Set W.M.F) :=
    ⟨isClosed_univ, fun _ _ _ _ _ _ => Set.mem_univ _, Set.univ_nonempty⟩
  obtain ⟨q, -, hq, h_loc_10071⟩ := exists_nearby_fixed_point (G := G) hK u η (fun _ => Set.mem_univ _)
    (fun c => h c.1 (reindex_eq_self_iff_mem_stabilizer.2 c.2))
  exact ⟨q, fun c hc => hq ⟨c, reindex_eq_self_iff_mem_stabilizer.1 hc⟩, h_loc_10071⟩

end SquareCornerBounds


section h_arg_6388

theorem joint_observable_of_uniformization {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {A : characteristic_locus → ∀ α, ZMod (q α)} (hA : siegel_uniformization_1 A) : joint_observable_condition fun α o => A o α := by
  have hU : siegel_uniformization_1 fun o α => (fun α o => A o α) α o := hA
  refine ⟨fun α => (siegel_uniformization_coordinate_3 hU α).1, fun c => ?_⟩
  have h1 : thi_100 (fun ω => ∀ α, A ω α = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hA.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, thi_100 (fun ω => A ω α = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(siegel_uniformization_coordinate_3 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem uniformization_restrict_prefix {A : characteristic_locus → ∀ α, ZMod (Q α)} (hA : siegel_uniformization_1 A) (i : ℕ) :
    siegel_uniformization_1 fun o => restrict_residue_prefix i (A o) := by
  classical
  refine hA.comp (prime_condition_of_surjective (AddMonoidHom.pi fun p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} =>
    Pi.evalAddMonoidHom (fun α => ZMod (Q α)) (p.1, p.2.1)) fun y =>
      ⟨fun α => if h : (α.2 : ℕ) ≤ i then y (α.1, ⟨α.2, h⟩) else 0, ?_⟩)
  funext p
  show (if h : (p.2.1 : ℕ) ≤ i then y (p.1, ⟨p.2.1, h⟩) else 0) = y p
  simp only [p.2.2, ↓reduceDIte]

theorem residue_transform_mem_polar_cone (P : Nat.Primes) (ρ₀ : ℝ≥0) {A : characteristic_locus → ∀ α, ZMod (Q α)} (hA : siegel_uniformization_1 A) :
    mem_polar_cone_1 (prime_residue_transform (w := w) P ρ₀ A) ∧ bou_100 A (prime_residue_transform (w := w) P ρ₀ A) := by
  classical
  set W := (w.core P).W'
  have hL : ∀ α, Loc fun o => A o α := fun α => hA.1.comp fun x => x α
  obtain ⟨𝒦, h_loc_5357, hmem, hN⟩ := exists_pairing_cone_subset_polar (W := W) (joint_observable_of_uniformization hA) (x := fun α => witt_lift_matrix_condition W fun o => A o α)
    fun α => ⟨mem_polar_cone_of_local (hL α), bounded_parameter_set_of_loc (hL α)⟩
  have height_bihomogeneous_le : ∀ i, witt_lift_matrix_condition W (fun o => restrict_residue_prefix i (A o)) ∈ 𝒦 := fun i => by
    have hU := uniformization_restrict_prefix hA i
    have h_loc_11844 : ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, Loc fun o => restrict_residue_prefix i (A o) p :=
      fun p => hU.1.comp fun x => x p
    have hm := com_125.first_iterate_eq_joint_value W (joint_observable_of_uniformization hU) h_loc_11844
    rw [show (witt_lift_matrix_condition W fun o => restrict_residue_prefix i (A o)) = witt_lift_matrix_condition W (fun ω j => restrict_residue_prefix i (A ω) j) from rfl, ← hm]
    exact finset_sum_mem_closed 𝒦 h_loc_5357.zero h_loc_5357.box _ _ fun p _ => h_loc_5357.smul _ _ (hmem (p.1, p.2.1))
  have szp_100 : witt_lift_matrix_condition W A ∈ 𝒦 := by
    have hm := com_125.first_iterate_eq_joint_value W (joint_observable_of_uniformization hA) hL
    rw [show witt_lift_matrix_condition W A = witt_lift_matrix_condition W (fun ω j => A ω j) from rfl, ← hm]
    exact finset_sum_mem_closed 𝒦 h_loc_5357.zero h_loc_5357.box _ _ fun p _ => h_loc_5357.smul _ _ (hmem p)
  have h_loc_3566 : prime_residue_transform (w := w) P ρ₀ A ∈ 𝒦 :=
    h_loc_5357.box _ (finset_sum_mem_closed 𝒦 h_loc_5357.zero h_loc_5357.box _ _ fun i _ => height_bihomogeneous_le i) _ (h_loc_5357.smul _ _ szp_100)
  refine ⟨hN _ h_loc_3566, ?_⟩
  have hS0 : bou_100 A (0 : W.M.F) := fun g _ => pri_109 g
  have h_le_6888 : ∀ x : W.M.F, bou_100 A x → ∀ y : W.M.F, bou_100 A y → bou_100 A (x ⊞₂ y) := fun x hx y hy g hg => by
    rw [smul_box_add, hx g hg, hy g hg]
  have h_mem_2445 : ∀ (c : ℝ≥0) (x : W.M.F), bou_100 A x → bou_100 A (c • x) := fun c x hx g hg => by
    rw [smul_comm, hx g hg]
  refine h_le_6888 _ (finset_sum_mem_closed {y | bou_100 A y} hS0 h_le_6888 _ _ fun i _ => ?_) _ (h_mem_2445 _ _ (bounded_parameter_set_of_loc hA.1))
  exact (bounded_parameter_set_of_loc (hA.1.comp fun x => restrict_residue_prefix i x)).mono fun o o' h => by simp only [Function.comp, h]

end h_arg_6388


section finite_alphabet_entropy_bound
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q' : Φ × Fin (r + 1) → ℕ}

theorem local_residue_uniformization {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (P : Nat.Primes) (h_loc_14536 : P ∈ sc.ω.S)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : characteristic_locus → ∀ α, ZMod (Q' α)) (hX : Loc X)
    (E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : siegel_uniformization_1 E)
    (h_loc_16937 : ∀ α, thi_100 (fun o => E o α ≠ derivation_residue_set _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T)
    (g : residue_coordinate_space) (hg : prime_power_lift_condition_reindex g X = X) :
    √(H fun o => E o - prime_power_lift_condition_reindex g E o) ≤ 2 * sc.e := by
  classical
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN
  set R : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o α => (((X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    with hR
  have h_le_663 : prime_power_lift_condition_reindex g R = R := by
    show (fun o α => (((prime_power_lift_condition_reindex g X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))) = R
    rw [hg]
  have hLE : Loc E := hE.1
  have h_loc_16342 : Loc R := hX.comp fun x α => (((x α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  set π₁ := thi_100 fun o => E o ≠ R o with hπ₁
  have h_le_6680 : π₁ ≤ N * (sc.τ / sc.T) := by
    calc π₁ ≤ thi_100 (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ R o α) :=
          com_125.ResidueMeasures_2.event_measure_mono_of_imp fun o h => by
            by_contra hc
            simp only [not_exists, not_and, not_not] at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), thi_100 (fun o => E o α ≠ R o α) :=
          com_125.measure_finset_union_le_sum _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.τ / sc.T := Finset.sum_le_sum fun α _ => h_loc_16937 α
      _ = N * (sc.τ / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hπ₂ : thi_100 (fun o => prime_power_lift_condition_reindex g E o ≠ R o) = π₁ := by
    have hloc : Loc fun o => E o ≠ R o := (hLE.exi_114 h_loc_16342).comp fun x => x.1 ≠ x.2
    rw [hπ₁, ← frame_matrix_reindex_eq g hloc]
    congr 1
    funext o
    show (prime_power_lift_condition_reindex g E o ≠ R o) = (prime_power_lift_condition_reindex g E o ≠ prime_power_lift_condition_reindex g R o)
    rw [h_le_663]
  set D := fun o => E o - prime_power_lift_condition_reindex g E o with hD
  have h_le_986 : Loc D := (hLE.exi_114 (hE.prime_power_lift_condition_reindex g).1).comp fun x => x.1 - x.2
  set π := thi_100 fun o => D o ≠ 0 with hπ
  have h_le_4710 : π ≤ 2 * (N * (sc.τ / sc.T)) := by
    calc π ≤ thi_100 (fun o => E o ≠ R o ∨ prime_power_lift_condition_reindex g E o ≠ R o) :=
          com_125.ResidueMeasures_2.event_measure_mono_of_imp fun o h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (by simp only [hD, hc.1, hc.2, sub_self])
      _ ≤ π₁ + thi_100 (fun o => prime_power_lift_condition_reindex g E o ≠ R o) := com_125.ResidueMeasures_2.measure_or_le_add _ _
      _ ≤ 2 * (N * (sc.τ / sc.T)) := by rw [hπ₂]; linarith
  have hF := entropy_le_bin_entropy_add_mul_log h_le_986 0
  set L := Real.log (Fintype.card (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n))) with hL
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_4907 := sc.tau_pos
  have hu := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NonnegativeLogarithms.ten_mul_rpow_le_scale aev_102
  have hc3 := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NonnegativeLogarithms.tau_mul_cube_le_fourth_pow (sc := sc)
  set u := sc.T ^ (1 / 1000 : ℝ) with h_arg_6372
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
  have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_14536).2
  have h_le_110 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have h_loc_631 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_loc_19448
  have h_loc_24771 : (sc.n : ℝ) * Real.log sc.Y ≤ u := aev_102.2.1
  have h_le_6114 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul_of_nonneg_left h_loc_631 (Nat.cast_nonneg _)) h_loc_24771
  have h_loc_2546 : L = N * (sc.n * Real.log ((P : ℕ) : ℝ)) := by
    rw [hL, Fintype.card_fun, ZMod.card, ← hN]
    push_cast
    rw [Real.log_pow, Real.log_pow]
  have h_lt_325 : 0 ≤ L := by rw [h_loc_2546]; positivity
  have h_loc_4062 : L ≤ u * u := by
    rw [h_loc_2546]
    exact mul_le_mul hnm h_le_6114 (by positivity) hu0
  have uniformizer_ne_zero_1 : 0 ≤ π := FiniteMeasureModels.frame_weight_nonneg _
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_loc_13844 : π ≤ 2 * u * sc.τ / sc.T := by
    have : 2 * (N * (sc.τ / sc.T)) ≤ 2 * (u * (sc.τ / sc.T)) := by gcongr
    calc π ≤ 2 * (u * (sc.τ / sc.T)) := h_le_4710.trans this
      _ = 2 * u * sc.τ / sc.T := by ring
  have h_lt_1240 : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := hc3
  have h_loc_24018 : sc.τ ≤ sc.e ^ 4 := by
    have : sc.τ ≤ sc.τ * sc.T ^ 3 := le_mul_of_one_le_right h_le_4907.le (one_le_pow₀ (by linarith))
    linarith
  have h_loc_1774 : u ≤ sc.T := by linarith
  have h_loc_6046 : π ≤ sc.τ := by
    refine h_loc_13844.trans ?_
    rw [div_le_iff₀ h_loc_18580]
    nlinarith
  have h_mem_518 : π * L ≤ sc.e ^ 4 := by
    have h1 : π * L ≤ (2 * u * sc.τ / sc.T) * (u * u) := mul_le_mul h_loc_13844 h_loc_4062 h_lt_325 (by positivity)
    have h2 : (2 * u * sc.τ / sc.T) * (u * u) ≤ sc.τ * sc.T ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h_loc_18580]
      have hu3 : u * u * u ≤ sc.T * sc.T * sc.T := by
        have := mul_le_mul h_loc_1774 h_loc_1774 hu0 (by linarith)
        exact mul_le_mul this h_loc_1774 hu0 (by positivity)
      have polynomial_relation_iff : 2 * sc.T ^ 3 ≤ sc.T ^ 4 := by nlinarith [pow_pos h_loc_18580 3]
      nlinarith [mul_le_mul_of_nonneg_left hu3 h_le_4907.le]
    linarith
  have finite_place_sum_of_projective_image := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NonnegativeLogarithms.bin_entropy_add_le_sq (sc := sc) uniformizer_ne_zero_1 (h_loc_6046.trans h_loc_24018) h_mem_518
  have hH : H D ≤ (2 * sc.e) ^ 2 := hF.trans finite_place_sum_of_projective_image
  calc √(H D) ≤ √((2 * sc.e) ^ 2) := Real.sqrt_le_sqrt hH
    _ = 2 * sc.e := Real.sqrt_sq (by linarith [sc.ramification_index_pos])

end finite_alphabet_entropy_bound


end ExtendedRiemannHypothesis_1.PrimeMeasureFilter
