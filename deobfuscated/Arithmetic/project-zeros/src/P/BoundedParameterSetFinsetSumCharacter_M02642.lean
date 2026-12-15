module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.CoprimeUltrascaleEstimate_M41127
public import P.ExistsUniformWeightPowerBound_M38826
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsUniformTraceBound_M17797
public import P.FinitePolynomialSystemEstimate_M26091
public import P.BoundedParameterSetOfLoc_M68071
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.FinsetSumCharacterCongr_M94857
public import P.ExistsFiniteFiberOffExceptionalSet_M74690
public import P.FinsetSumCharacterCongr_M81169

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6

variable {w : com_125.FlatUltrafilterModel}

section Split

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} {Γ : Type} [Fintype Γ]

def split_residue_coordinate_1 (α : σ) : ((∀ β, ZMod (q β)) × Γ) ≃ ((∀ β : {β // β ≠ α}, ZMod (q β)) × (ZMod (q α) × Γ)) where
  toFun p := (fun β => p.1 β.1, (p.1 α, p.2))
  invFun r := (fun β => if h : β = α then h ▸ r.2.1 else r.1 ⟨β, h⟩, r.2.2)
  left_inv p := by
    ext β
    · by_cases h : β = α
      · subst h; simp
      · simp [h]
    · rfl
  right_inv r := by
    ext β
    · simp [β.2]
    · simp
    · rfl

end Split

section Step

variable {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
  {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

private theorem sum_character_univ_eq_add_erase {𝒦 : Set w.A.M.F} (h_loc_5357 : AdditivePairingCone 𝒦) (α : σ) (u : σ → w.A.M.F)
    (hu : ∀ β, u β ∈ 𝒦) : prime_power_fiber_scaling_finset_sum Finset.univ u = u α ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.univ.erase α) u := by
  rw [← Finset.insert_erase (Finset.mem_univ α)]
  rw [uniformized_polar_family_bound h_loc_5357 (Finset.notMem_erase α _) (fun i _ => hu i)]
  rw [Finset.insert_erase (Finset.mem_univ α)]

omit [Fintype σ] in
private theorem bounded_parameter_set_finset_sum_character_2 {𝒦 : Set w.A.M.F} (h_loc_5357 : AdditivePairingCone 𝒦) {Δ : Type} {Z : characteristic_locus → Δ} (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) (hf : ∀ β ∈ s, bou_100 Z (u β)) : bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_character_empty]; exact ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z
  | insert a s ha ih =>
    rw [uniformized_polar_family_bound h_loc_5357 ha (fun i _ => hu i)]
    exact ModularMeasure_3.exists_uniform_witt_bound_1 (hf a (Finset.mem_insert_self a s)) (ih fun β hβ => hf β (Finset.mem_insert_of_mem hβ))

omit [Fintype σ] [DecidableEq σ] in
private theorem finset_sum_mem_polar_cone {𝒦 : Set w.A.M.F} (h_loc_5357 : AdditivePairingCone 𝒦) (hN : ∀ y ∈ 𝒦, mem_polar_cone_1 y) (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s u) :=
  hN _ (AdditivePairingCone.finset_sum_mem_cone h_loc_5357 fun i _ => hu i)

theorem residue_family_distance (K : ∀ α, Inv_100 w (ZMod (q α))) (α : σ) {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc (q α) a)
    (hK : (K α).Y = J.Y) (c : Γ → Θ) (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : Θ → ℤ)
    {U U' : characteristic_locus → ∀ β, ZMod (q β)} {X : characteristic_locus → Γ} (hUX : siegel_uniformization_1 (exi_114 U X)) (h_arg_14622 : siegel_uniformization_1 (exi_114 U' X))
    (h_loc_19963 : ∀ o β, β ≠ α → U' o β = U o β) {p : ℝ} (hp : p ≤ 1 / 4)
    (h_loc_3012 : thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => U' o α) o ≠
      exists_uniform_adjoint_residual_bound (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o) ≤ p)
    (h_loc_1740 : thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o ≠
      κ (c (X o)) + exists_uniform_adjoint_residual_bound (fun o => U o α) o) ≤ sc.τ / 4) :
    dist ((Inv_100.wei_100 K).Y U ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => c (X o)))
      ((Inv_100.wei_100 K).Y U' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => c (X o))) ≤
      50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * p + 2 * sc.τ) sc.T) := by
  classical
  set V : characteristic_locus → ZMod (q α) := fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α)) with h_arg_13208
  set F : w.A.M.F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => c (X o)) with h_loc_13165
  obtain ⟨hU, hX, h_arg_7372⟩ := uniform_pair_iff.1 hUX
  obtain ⟨hU', -, -⟩ := uniform_pair_iff.1 h_arg_14622
  obtain ⟨hUc, h_loc_24473⟩ := (joint_iff_marginals_and_independence (E := fun β o => U o β)).1 hU
  obtain ⟨h_arg_5128, h_arg_8771⟩ := (joint_iff_marginals_and_independence (E := fun β o => U' o β)).1 hU'
  have h_loc_11738 : siegel_uniformization_1 (exi_114 (fun o => U o α) X) :=
    uniform_pair_iff.2 ⟨hUc α, hX, h_arg_7372.mono (fun _ _ h => by rw [h]) (fun _ _ h => h)⟩
  have hV : siegel_uniformization_1 V := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_11738 (fun x => ((κ (c x) : ℤ) : ZMod (q α))))
  set Z : characteristic_locus → ∀ β : {β // β ≠ α}, ZMod (q β) := fun o β => U o β.1 with h_arg_7554
  set Z' : characteristic_locus → ZMod (q α) × Γ := exi_114 (fun o => U o α) X with h_arg_8169
  have h_loc_13163 : Indep Z Z' := by
    have h := siegel_uniformization_1.comp hUX (uniform_fibers_of_equiv (split_residue_coordinate_1 (q := q) (Γ := Γ) α))
    exact (uniform_pair_iff.1 h).2.2
  have h_mem_1669 : Loc fun o => c (X o) := Loc.comp hX.1 c
  have h_loc_4846 : bou_100 Z' F := bou_100.mono (bounded_parameter_set_of_loc h_mem_1669) (fun o o' h => by
    simp only [h_arg_8169, exi_114, Prod.mk.injEq] at h; simp only [h.2])
  have h_le_664 : bou_100 Z' (J.Y fun o => U o α) := bou_100.mono (J.fix _ (hUc α)) (fun o o' h => by
    simp only [h_arg_8169, exi_114, Prod.mk.injEq] at h; exact h.1)
  have h_le_129 : bou_100 Z' (J.Y V) := bou_100.mono (J.fix _ hV) (fun o o' h => by
    simp only [h_arg_8169, exi_114, Prod.mk.injEq] at h; simp only [h_arg_13208, h.1, h.2])
  obtain ⟨𝒦, h_loc_5357, hmem, hN⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) h_loc_24473
    (x := fun β => (K β).Y fun o => U o β) fun β =>
      ⟨mem_polar_cone_of_action_eq_zero ((K β).mean _ (hUc β)), (K β).fix _ (hUc β)⟩
  obtain ⟨h_arg_13369, h_arg_3834, h_loc_11548, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) h_arg_8771
    (x := fun β => (K β).Y fun o => U' o β) fun β =>
      ⟨mem_polar_cone_of_action_eq_zero ((K β).mean _ (h_arg_5128 β)), (K β).fix _ (h_arg_5128 β)⟩
  set com_108 : w.A.M.F := prime_power_fiber_scaling_finset_sum (Finset.univ.erase α) (fun β => (K β).Y fun o => U o β) with h_mem_588
  have h_loc_25176 : prime_power_fiber_scaling_finset_sum (Finset.univ.erase α) (fun β => (K β).Y fun o => U' o β) = com_108 := by
    refine finset_sum_character_congr_1 fun β hβ => ?_
    have eva_108 : β ≠ α := Finset.ne_of_mem_erase hβ
    simp only [h_loc_19963 _ β eva_108]
  have h_loc_2201 : mem_polar_cone_1 com_108 := finset_sum_mem_polar_cone h_loc_5357 hN _ _ hmem
  have h_loc_23579 : bou_100 Z com_108 := bounded_parameter_set_finset_sum_character_2 h_loc_5357 _ _ hmem fun β hβ =>
    bou_100.mono ((K β).fix _ (hUc β)) (fun o o' h => by
      have := congrFun h ⟨β, Finset.ne_of_mem_erase hβ⟩
      simpa [h_arg_7554] using this)
  have h_loc_16544 : (Inv_100.wei_100 K).Y U = (J.Y fun o => U o α) ⊞₂ com_108 := by
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun β => (K β).Y fun o => U o β) = _
    rw [sum_character_univ_eq_add_erase h_loc_5357 α _ hmem, hK]
  have h_loc_15150 : (Inv_100.wei_100 K).Y U' = (J.Y fun o => U' o α) ⊞₂ com_108 := by
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun β => (K β).Y fun o => U' o β) = _
    rw [sum_character_univ_eq_add_erase h_arg_3834 α _ h_loc_11548, hK, h_loc_25176]
  have hunit : dist (J.Y V ⊞₂ F) (J.Y (fun o => U o α) ⊞₂ F) ≤ 50 * sc.e := by
    refine ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.coprime_ultrascale_estimate w J J (bounded_range_condition := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      h_mem_1669 hcard (hUc α) ?_ κ hV ?_
    · exact (h_arg_7372.mono (fun _ _ h => by rw [h]) (fun o o' h => by simp only [h])).symm.symm
    · simpa using h_loc_1740
  have h_le_8549 : dist (J.Y fun o => U' o α) (J.Y V) ≤ 20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * p + 2 * sc.τ) sc.T :=
    FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w J J (h_arg_5128 α) hV hp h_loc_3012
  have hA := (indep_dist_and_assoc (W := w.A.toNormalizedMeasureAction) h_loc_13163 h_loc_2201 h_loc_23579 h_le_664 h_loc_4846).2
  have hB := (indep_dist_and_assoc (W := w.A.toNormalizedMeasureAction) h_loc_13163 h_loc_2201 h_loc_23579 h_le_129 h_loc_4846).2
  have hC := (indep_dist_and_assoc (W := w.A.toNormalizedMeasureAction) h_loc_13163 h_loc_2201 h_loc_23579 (ModularMeasure_3.exists_uniform_witt_bound_1 h_le_129 h_loc_4846)
    (ModularMeasure_3.exists_uniform_witt_bound_1 h_le_664 h_loc_4846)).1
  rw [h_loc_16544, h_loc_15150]
  calc dist ((J.Y fun o => U o α) ⊞₂ com_108 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ com_108 ⊞₂ F)
      ≤ dist ((J.Y fun o => U o α) ⊞₂ com_108 ⊞₂ F) (J.Y V ⊞₂ com_108 ⊞₂ F) +
        dist (J.Y V ⊞₂ com_108 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ com_108 ⊞₂ F) := dist_triangle _ _ _
    _ ≤ 50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * p + 2 * sc.τ) sc.T) := by
      gcongr
      · rw [binary_sum_comm (J.Y fun o => U o α), binary_sum_comm (J.Y V), ← hA, ← hB, dist_comm, hC]
        exact hunit
      · refine (dist_translate_scaled_sum _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (dist_translate_scaled_sum _ _ _ _).trans ?_
        rw [dist_self, add_zero, dist_comm]
        exact h_le_8549

end Step

section h_arg_11013

variable {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q' : σ → ℕ} [∀ α, NeZero (q' α)]
  {Γ₀ Γ Θ scale_eq_1 : Type} [Fintype Γ₀] [Fintype Γ] [Fintype Θ]

def translated_residue_vector (f : Γ₀ → ∀ α, ZMod (q' α)) (act : Γ₀ → Γ → Γ₀) (S : Finset σ) (a : Γ₀) (x : Γ) :
    ∀ α, ZMod (q' α) :=
  fun α => if α ∈ S then f (act a x) α else f a α

theorem invariant_family_residue_action_bound (f : Γ₀ → ∀ α, ZMod (q' α)) (h_loc_19390 : padic_coefficient_condition f) (h_loc_9233 : Fintype.card Γ₀ = Fintype.card (∀ α, ZMod (q' α)))
    (act : Γ₀ → Γ → Γ₀) (hact : ∀ x, Function.Bijective fun a => act a x)
    (L : Finset σ) (K : ∀ α, Inv_100 w (ZMod (q' α))) (hK0 : ∀ α ∉ L, K α = FiniteIndexData.exists_bounded_local_ideal_expansion)
    (a : σ → ℕ → ℝ → ℝ≥0) (J : ∀ α, w.InvariantPairApproximation sc (q' α) (a α)) (h_loc_11169 : ∀ α ∈ L, (K α).Y = (J α).Y)
    (g : Γ → scale_eq_1) (c : Γ → Θ) (mem_bot_of_is_algebraic : ∀ x x', g x = g x' ↔ c x = c x')
    (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : σ → Θ → ℤ) {p : ℝ} (hp : p ≤ 1 / 4)
    (hinj : ∀ (S : Finset σ) x, Function.Injective fun a => translated_residue_vector f act S a x)
    (h_loc_3012 : ∀ (A : characteristic_locus → Γ₀) (X : characteristic_locus → Γ), siegel_uniformization_1 (exi_114 A X) → ∀ α ∈ L,
      thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => f (act (A o) (X o)) α) o ≠
        exists_uniform_adjoint_residual_bound (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o) ≤ p)
    (h_loc_1740 : ∀ (A : characteristic_locus → Γ₀) (X : characteristic_locus → Γ), siegel_uniformization_1 (exi_114 A X) → ∀ α ∈ L,
      thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o ≠
        κ α (c (X o)) + exists_uniform_adjoint_residual_bound (fun o => f (A o) α) o) ≤ sc.τ / 4) :
    Le act (FiniteIndexData.exi_108 f h_loc_19390 (Inv_100.wei_100 K)) (weighted_observable_family 1 g)
      (L.card * (50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * p + 2 * sc.τ) sc.T))) := by
  classical
  refine ⟨hact, fun A X h_le_5470 => ?_⟩
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have h_lt_1145 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => g (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => c (X o)) :=
    valuation_matrix_eq_of_same_fibers (fun o o' h => (mem_bot_of_is_algebraic _ _).2 h) (fun o o' h => (mem_bot_of_is_algebraic _ _).1 h)
  have measure_bound_1 : (weighted_observable_family (w := w) 1 g).Y X = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => c (X o)) := by
    rw [weighted_observable_identity, one_smul, h_lt_1145]
  have h_loc_23266 : ∀ S : Finset σ, siegel_uniformization_1 (exi_114 (fun o => translated_residue_vector f act S (A o) (X o)) X) := by
    intro S
    have hi : Function.Injective fun p : Γ₀ × Γ => (translated_residue_vector f act S p.1 p.2, p.2) := by
      rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext (hinj S x₁ h1) rfl
    have hb : Function.Bijective fun p : Γ₀ × Γ => (translated_residue_vector f act S p.1 p.2, p.2) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hi, ?_⟩
      simp only [Fintype.card_prod, h_loc_9233]
    exact siegel_uniformization_1.comp h_le_5470 (uniform_fibers_of_equiv (Equiv.ofBijective _ hb))
  have exists_square_parameter_configuration : ∀ S ⊆ L, dist ((Inv_100.wei_100 K).Y (fun o => translated_residue_vector f act ∅ (A o) (X o)) ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => c (X o)))
      ((Inv_100.wei_100 K).Y (fun o => translated_residue_vector f act S (A o) (X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => c (X o))) ≤
      S.card * δ₁ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert α S hα ih =>
      intro special_linear
      have h_loc_3810 : α ∈ L := special_linear (Finset.mem_insert_self α S)
      have h1 := ih (fun β hβ => special_linear (Finset.mem_insert_of_mem hβ))
      have h2 := residue_family_distance (sc := sc) K α (J α) (h_loc_11169 α h_loc_3810) c hcard (κ α) (h_loc_23266 S) (h_loc_23266 (insert α S))
        (fun o β hβ => by simp [translated_residue_vector, Finset.mem_insert, hβ]) hp
        (by
          have := h_loc_3012 A X h_le_5470 α h_loc_3810
          simpa [translated_residue_vector, hα] using this)
        (by
          have := h_loc_1740 A X h_le_5470 α h_loc_3810
          simpa [translated_residue_vector, hα] using this)
      rw [Finset.card_insert_of_notMem hα, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h0 : (fun o => translated_residue_vector f act ∅ (A o) (X o)) = fun o => f (A o) := by
    funext o α; simp [translated_residue_vector]
  have hL : (Inv_100.wei_100 K).Y (fun o => translated_residue_vector f act L (A o) (X o)) = (Inv_100.wei_100 K).Y (fun o => f (act (A o) (X o))) := by
    show prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
    refine finset_sum_character_congr_1 fun β _ => ?_
    by_cases hβ : β ∈ L
    · simp only [translated_residue_vector, hβ, ite_true]
    · rw [hK0 β hβ]; rfl
  have h_loc_3471 := exists_square_parameter_configuration L le_rfl
  rw [h0, hL] at h_loc_3471
  show dist ((Inv_100.wei_100 K).Y (fun o => f (A o)) ⊞₂ (weighted_observable_family (w := w) 1 g).Y X)
    ((Inv_100.wei_100 K).Y (fun o => f (act (A o) (X o))) ⊞₂ (weighted_observable_family (w := w) 1 g).Y X) ≤ _
  rw [measure_bound_1]
  exact h_loc_3471

end h_arg_11013

section dyadic_multivariate_degree_condition

theorem eq_of_pairings_eq {𝒦 : Set w.A.M.F} {u v : w.A.M.F} (hu : u ∈ 𝒦) (wed_100 : v ∈ 𝒦)
    (h : ∀ z ∈ 𝒦, matrix_family_bilinear_form z u = matrix_family_bilinear_form z v) : u = v := by
  have h1 := h u hu
  have h2 := h v wed_100
  have hd := dist_sq_eq_symm_integral u v
  rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq] at hd
  have hc : matrix_family_bilinear_form v u = matrix_family_bilinear_form u v := matrix_family_pairing_comm v u
  have : dist u v ^ 2 = 0 := by rw [hd]; linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

variable {κ m : ℕ} {q : Fin κ × Fin (m + 1) → ℕ} [∀ α, NeZero (q α)]

def indexed_siegel_product (K : ∀ α : Fin κ × Fin (m + 1), Inv_100 w (ZMod (q α))) (i' : ℕ) : Inv_100 w (∀ α, ZMod (q α)) :=
  Inv_100.wei_100 fun α => if (α.2 : ℕ) ≤ i' then K α else FiniteIndexData.exists_bounded_local_ideal_expansion

theorem direct_sum_value_eq_sum_1 {Γ : Type} [Fintype Γ] {𝒦 : Set w.A.M.F} (h_loc_5357 : AdditivePairingCone 𝒦) (t : ℕ → Inv_100 w Γ)
    (X : characteristic_locus → Γ) (n : ℕ) (hu : ∀ i < n, (t i).Y X ∈ 𝒦) :
    (value_direct_sum_ge_log_card t n).Y X = prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => (t i).Y X := by
  induction n with
  | zero => rw [Finset.range_zero, sum_character_empty]; rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), (t i).Y X ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact hu i (by omega)
    rw [Finset.range_add_one, uniformized_polar_family_bound h_loc_5357 (by simp) hmem]
    show (value_direct_sum_ge_log_card t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), binary_sum_comm]

theorem square_corner_bounds_weighted_product_1 (K : ∀ α : Fin κ × Fin (m + 1), Inv_100 w (ZMod (q α))) :
    FiniteIndexData.SquareCornerBounds (Inv_100.wei_100 fun α => Inv_100.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)) (value_direct_sum_ge_log_card (indexed_siegel_product K) m) 0 := by
  classical
  intro X hX
  obtain ⟨h_loc_8274, h_loc_15161⟩ := (joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) h_loc_15161
    (x := fun α => (K α).Y fun o => X o α) fun α =>
      ⟨mem_polar_cone_of_action_eq_zero ((K α).mean _ (h_loc_8274 α)), (K α).fix _ (h_loc_8274 α)⟩
  have hei_109 : ∀ i' α, (if (α.2 : ℕ) ≤ i' then K α else FiniteIndexData.exists_bounded_local_ideal_expansion).Y (fun o => X o α) =
      if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i' α
    split_ifs <;> rfl
  have h_loc_8559 : ∀ i' α, (if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0) ∈ 𝒦 := by
    intro i' α
    split_ifs
    · exact hmem α
    · exact h_loc_5357.zero
  have hpi : ∀ i', (indexed_siegel_product K i').Y X =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i'
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (if (α.2 : ℕ) ≤ i' then K α else FiniteIndexData.exists_bounded_local_ideal_expansion).Y fun o => X o α) = _
    exact finset_sum_character_congr_1 fun α _ => hei_109 i' α
  have h_mem_2550 : ∀ i', (indexed_siegel_product K i').Y X ∈ 𝒦 := fun i' => by
    rw [hpi]; exact AdditivePairingCone.finset_sum_mem_cone h_loc_5357 fun α _ => h_loc_8559 i' α
  rw [direct_sum_value_eq_sum_1 h_loc_5357 _ X m fun i _ => h_mem_2550 i]
  have hL : (Inv_100.wei_100 fun α => Inv_100.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)).Y X =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α) := rfl
  rw [hL]
  have h_loc_4295 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α)) ∈ 𝒦 :=
    AdditivePairingCone.finset_sum_mem_cone h_loc_5357 fun α _ => h_loc_5357.smul _ _ (hmem α)
  have h_le_8075 : (prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => (indexed_siegel_product K i).Y X) ∈ 𝒦 :=
    AdditivePairingCone.finset_sum_mem_cone h_loc_5357 fun i _ => h_mem_2550 i
  rw [eq_of_pairings_eq h_loc_4295 h_le_8075 ?_, dist_self]
  intro z hz
  rw [PrimeAverages.polar_family_comparison_1 h_loc_5357 hz (fun α _ => h_loc_5357.smul _ _ (hmem α)),
    PrimeAverages.polar_family_comparison_1 h_loc_5357 hz (fun i _ => h_mem_2550 i)]
  simp_rw [hpi, PrimeAverages.polar_family_comparison_1 h_loc_5357 hz (fun α _ => h_loc_8559 _ α), matrix_family_bilinear_form_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h_loc_20465 : ∑ i ∈ Finset.range m, matrix_family_bilinear_form z (if (α.2 : ℕ) ≤ i then (K α).Y (fun o => X o α) else 0) =
      ((Finset.range m).filter fun i => (α.2 : ℕ) ≤ i).card * matrix_family_bilinear_form z ((K α).Y fun o => X o α) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h_loc_20465]
  have h_loc_2669 : (Finset.range m).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) m := by
    ext i; simp [Finset.mem_Ico]; omega
  rw [h_loc_2669, Nat.card_Ico]
  have hle : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.1 α.2.2
  congr 1
  rw [NNReal.coe_sub (by exact_mod_cast hle)]
  push_cast [hle]
  ring

end dyadic_multivariate_degree_condition

end ExtendedRiemannHypothesis_1.prime_power_residue_condition_1
