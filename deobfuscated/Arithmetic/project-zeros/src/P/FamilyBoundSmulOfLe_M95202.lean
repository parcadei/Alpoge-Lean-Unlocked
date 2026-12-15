module

public import P.MarkedResidueTransform_M22682
public import P.UniformizationIntSmul_M00099
public import P.ExistsIterateCloseToConstant_M47972
public import P.SumIteratesEqIterateSum_M44202
public import P.ModularEstimateOfDomination_M58996
public import P.UniformizationRowSum_M01645
public import P.FinsetSumMemCone_M24116

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Pair

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

private theorem weight_eq_sum_single_add_constant (ρ₀ : ℝ≥0) :
    (∑ i ∈ Finset.range r, ∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0)) + ρ₀ • 1 =
      wt ρ₀ := by
  classical
  funext α
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, wt]
  congr 1
  have hk : ∀ i, (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
      (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0) α) =
      if (α.2 : ℕ) ≤ i then 1 else 0 := by
    intro i
    split_ifs with h
    · rw [Finset.sum_eq_single (α.1, ⟨α.2, h⟩)]
      · simp
      · rintro ⟨a, b⟩ _ eva_108
        rw [Pi.single_apply, ite_eq_right_iff]
        rintro rfl
        exact absurd rfl eva_108
      · simp
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact absurd k.2.2 h
  simp only [hk]
  rw [Finset.sum_boole]
  have : (Finset.range r).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem valuation_prefix_add {K : Type} [Field K] (W : NormalizedMeasureAction K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (ρ₀ : ℝ≥0)
    (A : characteristic_locus → ∀ α, ZMod (Q α)) (hA : siegel_uniformization_1 A) :
    prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition W fun o => restrict_residue_prefix i (A o)) ⊞₂ ρ₀ • witt_lift_matrix_condition W A =
      exists_iterate_close_to_constant W (fun α o => A o α) (wt ρ₀) := by
  classical
  have hI : joint_observable_condition (fun α o => A o α) := ExtendedRiemannHypothesis_1.PrimeMeasureFilter.joint_observable_of_uniformization hA
  have hL : ∀ α, Loc (fun o => A o α) := fun α => hA.1.comp fun x => x α
  have height_bihomogeneous_le : (fun i => witt_lift_matrix_condition W fun o => restrict_residue_prefix i (A o)) = fun i =>
      exists_iterate_close_to_constant W (fun α o => A o α) (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) 1) := by
    funext i
    exact iterate_reindex W hK hI hL (fun k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (k.1, k.2.1))
      (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; rw [Subtype.ext h2])
  have szp_100 : witt_lift_matrix_condition W A = exists_iterate_close_to_constant W (fun α o => A o α) 1 := (first_iterate_eq_joint_value W hI hL).symm
  rw [height_bihomogeneous_le, sum_iterates_eq_iterate_sum W hK hI hL, szp_100, ← close_to_constant_smul, ← iterate_add_3 W hK hI hL, weight_eq_sum_single_add_constant]

private theorem family_bound_smul_of_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) : nonnegative_function_family_bound n (c • a) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h3 m μ) (by positivity)
  · rw [Pi.smul_apply, h4 m hm, _root_.smul_zero]

private theorem polar_cone_pairing_estimate {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {m : ℕ} [NeZero m]
    {E : characteristic_locus → Φ × Fin (r + 1) → ZMod m} {A : characteristic_locus → ∀ α, ZMod (Q α)} (h : siegel_uniformization_1 (exi_114 E A))
    (x y : Φ × Fin (r + 1) → W.M.F) (hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (fun o => E o α) (x α))
    (hy : ∀ α, mem_polar_cone_1 (y α) ∧ bou_100 (fun o => A o α) (y α)) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ α, y α ∈ 𝒦 := by
  classical
  let Γ : (Φ × Fin (r + 1)) ⊕ (Φ × Fin (r + 1)) → Type := Sum.elim (fun _ => ZMod m) fun α => ZMod (Q α)
  let _ : ∀ s, Fintype (Γ s) := fun s => Sum.rec (motive := fun s => Fintype (Γ s))
    (fun _ => (inferInstance : Fintype (ZMod m))) (fun α => (inferInstance : Fintype (ZMod (Q α)))) s
  let Z : ∀ s, characteristic_locus → Γ s := fun s => Sum.rec (motive := fun s => characteristic_locus → Γ s) (fun α o => E o α) (fun α o => A o α) s
  let e : (Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α)) ≃ ∀ s, Γ s := (Equiv.sumPiEquivProdPi Γ).symm
  have hU : siegel_uniformization_1 fun o s => Z s o := by
    have h' := FiniteMeasureModels.siegel_uniformization_comp_equiv h e
    convert h' using 1
    funext o s
    cases s <;> rfl
  have hI : joint_observable_condition Z := ((joint_iff_marginals_and_independence (E := Z)).1 hU).2
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := W) hI
    (x := fun s => Sum.rec (motive := fun _ => W.M.F) x y s)
    (fun s => Sum.rec (motive := fun s => mem_polar_cone_1 (Sum.rec (motive := fun _ => W.M.F) x y s) ∧
      bou_100 (Z s) (Sum.rec (motive := fun _ => W.M.F) x y s)) hx hy s)
  exact ⟨𝒦, h_loc_5357, fun α => hmem (Sum.inl α), fun α => hmem (Sum.inr α)⟩

theorem bounded_prime_power_profile (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, nonnegative_function_family_bound n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (F : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (A : characteristic_locus → ∀ α, ZMod (Q α))
    (hI : joint_observable_condition (fun α => exi_114 (fun o => F o α) (fun o => A o α)))
    (hU : ∀ α, siegel_uniformization_1 (exi_114 (fun o => F o α) (fun o => A o α)))
    (κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ n)) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun α => sum_filtration_increments (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂
        exists_iterate_close_to_constant (w.core P).W' (fun α o => A o α) (wt ρ₀) =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α => sum_filtration_increments (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α) ⊞₂
        exists_iterate_close_to_constant (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  set W := (w.core P).W'
  have hV : siegel_uniformization_1 fun o α => (F o α, A o α) :=
    (joint_iff_marginals_and_independence (E := fun α => exi_114 (fun o => F o α) (fun o => A o α))).2 ⟨hU, hI⟩
  let valuation_bound_polynomial_eval : (∀ α, ZMod ((P : ℕ) ^ n) × ZMod (Q α)) ≃ (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun v => (fun α => (v α).1, fun α => (v α).2), invFun := fun q α => (q.1 α, q.2 α),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_ne_zero_1014 : siegel_uniformization_1 (exi_114 F A) := FiniteMeasureModels.siegel_uniformization_comp_equiv hV valuation_bound_polynomial_eval
  let matrix_transform_bound_mono_1 : (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (∀ α, ZMod (Q α)) ≃
      (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun q => (fun α => q.1 α + κ α (q.2 α), q.2),
      invFun := fun q => (fun α => q.1 α - κ α (q.2 α), q.2),
      left_inv := fun q => by ext <;> simp, right_inv := fun q => by ext <;> simp }
  have h_loc_3274 : siegel_uniformization_1 (exi_114 (fun o α => F o α + κ α (A o α)) A) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_ne_zero_1014 matrix_transform_bound_mono_1
  have h_loc_18213 : ∀ {E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, siegel_uniformization_1 (exi_114 E A) → ∀ α, siegel_uniformization_1 fun o => E o α :=
    fun hE α => ((joint_iff_marginals_and_independence (E := fun α o => _)).1 (uniform_pair_iff.1 hE).1).1 α
  have hL : ∀ α, Loc fun o => A o α := fun α => (uniform_pair_iff.1 (hU α)).2.1.1
  have to_homogeneous_elimination_data : ∀ α, mem_polar_cone_1 (witt_lift_matrix_condition W fun o => A o α) ∧ bou_100 (fun o => A o α) (witt_lift_matrix_condition W fun o => A o α) :=
    fun α => ⟨mem_polar_cone_of_local (hL α), bounded_parameter_set_of_loc (hL α)⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ {E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, siegel_uniformization_1 (exi_114 E A) → ∀ α,
      mem_polar_cone_1 (sum_filtration_increments S n (wt ρ₀ α • g α) fun o => E o α) ∧
        bou_100 (fun o => E o α) (sum_filtration_increments S n (wt ρ₀ α • g α) fun o => E o α) :=
    fun hE α => (S.cone_additive_and_bounded (h_loc_18213 hE α)).2 _ (Cone.cone_of_nonnegative_family S (family_bound_smul_of_le (hst α) _))
  obtain ⟨K₁, hK₁, hu₁, hp₁⟩ := polar_cone_pairing_estimate h_loc_3274 _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_3274) to_homogeneous_elimination_data
  obtain ⟨K₂, hK₂, hu₂, hp₂⟩ := polar_cone_pairing_estimate h_ne_zero_1014 _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings h_ne_zero_1014) to_homogeneous_elimination_data
  have h_loc_5629 : ∀ α, (sum_filtration_increments S n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂ wt ρ₀ α • witt_lift_matrix_condition W (fun o => A o α) =
      (sum_filtration_increments S n (wt ρ₀ α • g α) fun o => F o α) ⊞₂ wt ρ₀ α • witt_lift_matrix_condition W (fun o => A o α) := fun α =>
    Cone.filtration_shift_eq S (κ α) (family_bound_smul_of_le (hst α) _)
      (fun μ _ => by simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hg α 0 μ) (by positivity))
      (uniform_pair_iff.1 (hU α)).1 (uniform_pair_iff.1 (hU α)).2.2
  unfold com_125.exists_iterate_close_to_constant
  rw [sum_character_add_reindex hK₁ _ hu₁ fun α => hK₁.smul _ _ (hp₁ α), sum_character_add_reindex hK₂ _ hu₂ fun α => hK₂.smul _ _ (hp₂ α)]
  exact congrArg _ (funext h_loc_5629)

private theorem eq_of_sq_le_of_pairing_le {X : Type} [MetricSpace X] [MetricCone X] {y y' : X}
    (h₁ : matrix_family_bilinear_form y y = matrix_family_bilinear_form y y') (h₂ : matrix_family_bilinear_form y' y = matrix_family_bilinear_form y' y') : y = y' := by
  have key : ∀ a b : X, matrix_family_bilinear_form a b = (isi_100 a ^ 2 + isi_100 b ^ 2 - dist a b ^ 2) / 2 := fun _ _ => rfl
  rw [key, key, dist_self] at h₁ h₂
  rw [dist_comm y' y] at h₂
  have hd : dist y y' ^ 2 = 0 := by nlinarith [sq_nonneg (dist y y')]
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

private def coordinate_translation (m : ℕ) (u : ℤ) : (Φ × Fin (r + 1) → ZMod m) →+ (Φ × Fin (r + 1) → ZMod m) where
  toFun := marked_residue_transform (some u)
  map_zero' := by
    funext p
    simp only [marked_residue_transform, exists_unique_power_series_lift, Pi.zero_apply]
    exact congrFun (Matrix.mulVec_zero _) p.2
  map_add' x y := by
    funext p
    simp only [marked_residue_transform, exists_unique_power_series_lift, Pi.add_apply]
    exact congrFun (Matrix.mulVec_add _ (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

private theorem uniformization_insert_fixed_residue {m : ℕ} [NeZero m] (u : ℤ) {E₁ : characteristic_locus → Φ × Fin (r + 1) → ZMod m} (h_loc_9427 : siegel_uniformization_1 E₁) :
    siegel_uniformization_1 fun o => marked_residue_transform (some u) (E₁ o) := by
  refine h_loc_9427.comp (prime_condition_of_surjective (coordinate_translation m u) fun y => ⟨marked_residue_transform (some (-u)) y, ?_⟩)
  funext p
  show (Matrix.mulVec (scalar_step_matrix r (u : ZMod m)) (Matrix.mulVec (scalar_step_matrix r ((-u : ℤ) : ZMod m)) fun l => y (p.1, l))) p.2 = y p
  rw [Matrix.mulVec_mulVec, matrix_family_mul, Int.cast_neg, add_neg_cancel, matrix_factor_zero, Matrix.one_mulVec]

theorem uniform_prime_power_profile (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (v : marked_geometric_fiber) (ρ₀ : ℝ≥0)
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hst : ∀ α, nonnegative_function_family_bound n (g α))
    (E₁ : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (h_loc_9427 : siegel_uniformization_1 E₁) (A : characteristic_locus → ∀ α, ZMod (Q α))
    (hA : siegel_uniformization_1 A) :
    fiber_residue_weight (w := w) P n (radius_weighted_sign_order_data ρ₀ g) E₁ v ⊞₂ prime_residue_transform (w := w) P ρ₀ A =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α => sum_filtration_increments (w.sys P h) n (wt ρ₀ α • g α) fun o => marked_residue_transform v (E₁ o) α) ⊞₂
        exists_iterate_close_to_constant (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  have hK : ∃ a : prime_field_alg_closure P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (prime_field_alg_closure P))
    exact ⟨a, fun e => ha (by simp [e]), fun e => ha (by simp [e])⟩
  unfold prime_residue_transform
  rw [valuation_prefix_add (w.core P).W' hK ρ₀ A hA]
  congr 1
  unfold fiber_residue_weight
  simp only [h, ↓reduceDIte]
  have h_loc_17876 : ∀ α, nonnegative_function_family_bound n (wt ρ₀ α • g α) := fun α => family_bound_smul_of_le (hst α) _
  cases v with
  | none =>
    obtain ⟨ℒ, h_arg_13434, hmem, -⟩ := S.exists_additive_pairing_cone_2 (E := fun α o => E₁ o α) h_loc_9427
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ α (a : ℕ → ℝ → ℝ≥0), nonnegative_function_family_bound n a → sum_filtration_increments S n a (fun o => E₁ o α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.cone_of_nonnegative_family S ha)
    have combine_arithmetic_bounds : ∀ φ, optional_residue_weight S n (radius_weighted_sign_order_data ρ₀ g φ) (fun o l => E₁ o (φ, l)) none ∈ ℒ := fun φ =>
      com_125.finset_sum_mem_cone h_arg_13434 _ fun j => exists_ad_nilpotent_eigenvector_of_row_pairings (φ, j) _ (h_loc_17876 (φ, Fin.rev j))
    have h_le_115 : ∀ α, (sum_filtration_increments S n (wt ρ₀ α • g α) fun o => marked_residue_transform none (E₁ o) α) ∈ ℒ :=
      fun α => exists_ad_nilpotent_eigenvector_of_row_pairings (α.1, Fin.rev α.2) _ (h_loc_17876 α)
    have hip : ∀ z ∈ ℒ, matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum Finset.univ fun φ => optional_residue_weight S n (radius_weighted_sign_order_data ρ₀ g φ) (fun o l => E₁ o (φ, l)) none) =
        matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum Finset.univ fun α => sum_filtration_increments S n (wt ρ₀ α • g α) fun o => marked_residue_transform none (E₁ o) α) := by
      intro z hz
      rw [com_125.polar_family_comparison_1 h_arg_13434 hz _ combine_arithmetic_bounds, com_125.polar_family_comparison_1 h_arg_13434 hz _ h_le_115, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show optional_residue_weight S n (radius_weighted_sign_order_data ρ₀ g φ) (fun o l => E₁ o (φ, l)) none =
          prime_power_fiber_scaling_finset_sum Finset.univ (fun j => sum_filtration_increments S n (wt ρ₀ (φ, Fin.rev j) • g (φ, Fin.rev j)) fun o => E₁ o (φ, j)) from rfl,
        com_125.polar_family_comparison_1 h_arg_13434 hz _ fun j => exists_ad_nilpotent_eigenvector_of_row_pairings (φ, j) _ (h_loc_17876 (φ, Fin.rev j))]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp [marked_residue_transform, wt]
    exact eq_of_sq_le_of_pairing_le (hip _ (com_125.finset_sum_mem_cone h_arg_13434 _ combine_arithmetic_bounds)) (hip _ (com_125.finset_sum_mem_cone h_arg_13434 _ h_le_115))
  | some u =>
    have hG := uniformization_insert_fixed_residue u h_loc_9427
    obtain ⟨ℒ, h_arg_13434, hmem, -⟩ := S.exists_additive_pairing_cone_2 (E := fun α o => marked_residue_transform (some u) (E₁ o) α) hG
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ α (a : ℕ → ℝ → ℝ≥0), nonnegative_function_family_bound n a → sum_filtration_increments S n a (fun o => marked_residue_transform (some u) (E₁ o) α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.cone_of_nonnegative_family S ha)
    have combine_arithmetic_bounds : ∀ φ, optional_residue_weight S n (radius_weighted_sign_order_data ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) ∈ ℒ := fun φ =>
      com_125.finset_sum_mem_cone h_arg_13434 _ fun i => exists_ad_nilpotent_eigenvector_of_row_pairings (φ, i) _ (h_loc_17876 (φ, i))
    have h_le_115 : ∀ α, (sum_filtration_increments S n (wt ρ₀ α • g α) fun o => marked_residue_transform (some u) (E₁ o) α) ∈ ℒ :=
      fun α => exists_ad_nilpotent_eigenvector_of_row_pairings α _ (h_loc_17876 α)
    have hip : ∀ z ∈ ℒ, matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum Finset.univ fun φ => optional_residue_weight S n (radius_weighted_sign_order_data ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u)) =
        matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum Finset.univ fun α => sum_filtration_increments S n (wt ρ₀ α • g α) fun o => marked_residue_transform (some u) (E₁ o) α) := by
      intro z hz
      rw [com_125.polar_family_comparison_1 h_arg_13434 hz _ combine_arithmetic_bounds, com_125.polar_family_comparison_1 h_arg_13434 hz _ h_le_115, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show optional_residue_weight S n (radius_weighted_sign_order_data ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) =
          prime_power_fiber_scaling_finset_sum Finset.univ (fun i => sum_filtration_increments S n (wt ρ₀ (φ, i) • g (φ, i)) fun o => marked_residue_transform (some u) (E₁ o) (φ, i)) from rfl]
      exact com_125.polar_family_comparison_1 h_arg_13434 hz _ fun i => exists_ad_nilpotent_eigenvector_of_row_pairings (φ, i) _ (h_loc_17876 (φ, i))
    exact eq_of_sq_le_of_pairing_le (hip _ (com_125.finset_sum_mem_cone h_arg_13434 _ combine_arithmetic_bounds)) (hip _ (com_125.finset_sum_mem_cone h_arg_13434 _ h_le_115))

end ExtendedRiemannHypothesis_1.Pair
