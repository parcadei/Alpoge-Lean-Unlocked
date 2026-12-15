module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.FiniteActionReindex_M30961
public import P.CompareLocalSections_M14032
public import P.FiberTransformLiftNone_M19716
public import P.ExistsFiniteFiberOffExceptionalSet_M74690
public import P.SumLexErrorBound_M16622

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasureLimits

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6

variable {w : com_125.FlatUltrafilterModel}

theorem comparison_of_zero_corner_bounds {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ h_loc_21387 : Inv_100 w Γ}
    {y derivation_expansion_with_integral_remainder : Inv_100 w Δ} {δ : ℝ} (h : Le act h_loc_21387 derivation_expansion_with_integral_remainder δ) (h₁ : SquareCornerBounds ξ h_loc_21387 0) (h₂ : SquareCornerBounds y derivation_expansion_with_integral_remainder 0) : Le act ξ y δ := by
  have h₁' : SquareCornerBounds h_loc_21387 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : SquareCornerBounds derivation_expansion_with_integral_remainder y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := le_of_square_corner_bounds (action_bound_of_square_error h h₁') h₂'
  simpa using this

theorem square_corner_bounds_constant {Δ : Type} [Fintype Δ] :
    SquareCornerBounds (exists_bounded_local_ideal_expansion : Inv_100 w Δ) (weighted_observable_family 1 fun _ : Δ => ()) 0 := by
  intro X _
  have e : (exists_bounded_local_ideal_expansion : Inv_100 w Δ).Y X = 0 := rfl
  rw [e, weighted_observable_identity, one_smul]
  have e' : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (fun _ : Δ => ()) (X o)) = 0 := valuation_matrix_const ()
  rw [e', dist_self]

theorem bijective_action_comparison {Γ Δ Θ scale_eq_1 Ω : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Θ] [DecidableEq Ω]
    {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → scale_eq_1)
    (V : Γ → Δ → Ω) (c : scale_eq_1 → Θ) (L : Ω → Θ) (hφ : ∀ a d, φ (act a d) = φ a + c (ψ d) - L (V a d))
    (h_loc_16306 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t) {τ h : ℝ} (h_loc_6163 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ h_loc_16306).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) :
    Le act (weighted_observable_family (w := w) 1 φ) (weighted_observable_family 1 ψ) (2 * int_to_lex_product τ h) := by
  refine ⟨hact, fun A X h_le_5470 => ?_⟩
  simp only [weighted_observable_identity, one_smul]
  exact PairingPermutations.finite_action_reindex hact φ ψ V (fun e u x => x + c e - L u)
    (fun e u x y hxy => by simpa using hxy) hφ h_loc_16306 t ht h_loc_6163 hτ hh A X h_le_5470

theorem equivariant_domain_map_apply {κ m k N MonotoneOrbitBounds : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ))
    (γ : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) : Function.Bijective fun x : EquivariantDomainMap 𝓔 N => transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds x γ := by
  constructor
  · intro x y hxy
    simp only [transform_equivariant_map, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (funext fun α => add_right_cancel (congrFun hxy.2 α))
  · intro x
    refine ⟨(x.1, fun α => x.2 α - (lift_weight_function k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) α : ZMod N)), ?_⟩
    simp only [transform_equivariant_map, sub_add_cancel]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasureLimits

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6

theorem modular_injection_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {κ m k N MonotoneOrbitBounds : ℕ} [NeZero N] [NeZero MonotoneOrbitBounds]
    {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)} {B : ℝ} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (global_bound_of_local_estimates_1 : k < m)
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) (h_arg_6130 : Function.Injective (domain_weight_vector h_arg_8394 MonotoneOrbitBounds))
    (hB : ∀ x α, |(domain_weight_vector h_arg_8394 MonotoneOrbitBounds x α : ℝ)| ≤ B) (hBN : B * sc.T ^ 4 ≤ N)
    (hN : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ)) (hκ : ((κ : ℝ) * (m + 1)) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : marked_geometric_fiber) :
    Le (transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))
      (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k v) id (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds))) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_loc_9193 : (1 : ℝ) < sc.T ^ 4 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) (hlo_156.trans hT.1)) (by norm_num)
  set B' : ℝ := max B 0 with h_arg_2380
  have h_le_288 : 0 ≤ B' := le_max_right _ _
  have h_le_219 : B' * sc.T ^ 4 ≤ N := by
    rcases le_total B 0 with hb | hb
    · rw [h_arg_2380, max_eq_right hb, zero_mul]
      exact lie_103.le
    · rw [h_arg_2380, max_eq_left hb]
      exact hBN
  have h_le_258 : B' ≤ N := le_trans (le_mul_of_one_le_right h_le_288 integral_base_eq) h_le_219
  have h_lt_39 : B < N := by
    rcases le_or_gt B 0 with hb | hb
    · linarith
    · calc B = B * 1 := (mul_one B).symm
        _ < B * sc.T ^ 4 := mul_lt_mul_of_pos_left h_loc_9193 hb
        _ ≤ N := hBN
  have h_loc_20404 : ∀ γ α, |(domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ α : ℝ)| ≤ B' := fun γ α => (hB γ α).trans (le_max_left _ _)
  have h_loc_6163 : 0 ≤ (κ : ℝ) * (m + 1) * B' / N := by positivity
  have ht : ∀ x γ, ResidueMeasure_4.compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds x γ ∈
      Fintype.piFinset fun _ : NormalizedWeightCoordinates κ m => ({-1, 0, 1} : Finset ℤ) :=
    fun x γ => ResidueMeasure_4.compare_sections_of_orbit_bounds hB h_lt_39 x γ
  have hh : Real.log (Fintype.piFinset fun _ : NormalizedWeightCoordinates κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have hτ := ResidueMeasure_4.card_filter_weight_bound (𝓔 := 𝓔) (h_arg_8394 := h_arg_8394) h_loc_20404 h_le_288 h_le_258
  have hact : ∀ γ, Function.Bijective fun x => transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds x γ := fun γ =>
    ResidueMeasureLimits.equivariant_domain_map_apply 𝓔 h_arg_8394 γ
  have hsum := FiniteLogSum_3.sum_lex_error_bound hT lie_103 h_le_288 h_le_219 hκ
  have h_loc_5629 : ∀ (v : marked_geometric_fiber) (i : ℕ) {scale_eq_1 : Type} (ψ : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds → scale_eq_1)
      (c : scale_eq_1 → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ)),
      (∀ γ, restrict_initial_coordinates v i (lift_weight_function (m := m) k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ)) = c (ψ γ)) →
      Le (transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds) (weighted_observable_family (w := w) 1 fun a => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N a)) (weighted_observable_family 1 ψ)
        (2 * int_to_lex_product ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro v i scale_eq_1 ψ c hc
    refine ResidueMeasureLimits.bijective_action_comparison hact (fun a => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N a)) ψ (ResidueMeasure_4.compare_local_sections 𝓔 N h_arg_8394 MonotoneOrbitBounds) c
      (fun u => restrict_initial_coordinates v i ((N : ℤ) • u)) (fun a d => ?_) 0 _ ht h_loc_6163 hτ hh
    beta_reduce
    rw [ResidueMeasure_4.domain_weight_add_lift, MatrixMeasure_11.restrict_initial_sub, MatrixMeasure_11.restrict_initial_add, hc]
  cases v with
  | none =>
    refine family_le_mono (ResidueMeasureLimits.comparison_of_zero_corner_bounds (shift_box_relation_comp hact m
      (δ := fun _ => 2 * int_to_lex_product ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (square_corner_bounds_of_fiber m none _) (square_corner_bounds_fiber global_bound_of_local_estimates_1.le _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i + k < m
    · rw [if_pos hik]
      have h0 := h_loc_5629 none i (fun _ => ()) (fun _ => 0)
        (fun γ => MatrixMeasure_11.restrict_lift_none hik _)
      exact ResidueMeasureLimits.comparison_of_zero_corner_bounds h0 (fun X _ => by simp) ResidueMeasureLimits.square_corner_bounds_constant
    · rw [if_neg hik]
      refine h_loc_5629 none i (fun γ => restrict_initial_coordinates none (i + k - m) (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ))
        (fun e => if hx : ∃ γ, restrict_initial_coordinates none (i + k - m) (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) = e then
          restrict_initial_coordinates none i (lift_weight_function (m := m) k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', restrict_initial_coordinates none (i + k - m) (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ') = restrict_initial_coordinates none (i + k - m) (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) :=
        ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact MatrixMeasure_11.restrict_lift_none_of_le (by omega) global_bound_of_local_estimates_1.le hx.choose_spec.symm
  | some s =>
    refine family_le_mono (ResidueMeasureLimits.comparison_of_zero_corner_bounds (shift_box_relation_comp hact m
      (δ := fun _ => 2 * int_to_lex_product ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (square_corner_bounds_of_fiber m (some s) _) (square_corner_family_bounds global_bound_of_local_estimates_1.le s _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i < k
    · rw [if_pos hik]
      refine h_loc_5629 (some s) i (fun γ => restrict_initial_coordinates (some s) i (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ))
        (fun e => if hx : ∃ γ, restrict_initial_coordinates (some s) i (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) = e then
          restrict_initial_coordinates (some s) i (lift_weight_function (m := m) k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', restrict_initial_coordinates (some s) i (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ') = restrict_initial_coordinates (some s) i (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ) := ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact MatrixMeasure_11.restrict_lift_some s hik.le global_bound_of_local_estimates_1.le hx.choose_spec.symm
    · rw [if_neg hik]
      exact h_loc_5629 (some s) i id (fun γ => restrict_initial_coordinates (some s) i (lift_weight_function (m := m) k (domain_weight_vector h_arg_8394 MonotoneOrbitBounds γ)))
        (fun _ => rfl)

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
