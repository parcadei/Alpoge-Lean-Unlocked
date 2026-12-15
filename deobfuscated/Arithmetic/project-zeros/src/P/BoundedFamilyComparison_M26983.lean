module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.LocalComponentLifting_M51577
public import P.LocusMeasureMono_M58155
public import P.FinsetSumMemCone_M24116
public import P.IndexedPresentationEstimate_M11065

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.LogarithmicBlockBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteIndexData

private theorem event_measure_le_of_imp {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem frame_matrix_apply_add (A B : characteristic_locus → Prop) : thi_100 (fun ω => A ω ∨ B ω) ≤ thi_100 A + thi_100 B := by
  unfold thi_100
  exact measureReal_union_le _ _

private theorem siegel_uniformization_coord {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : characteristic_locus → ∀ α, ZMod (q α)} (int_109 : siegel_uniformization_1 Z) (α : τ) : siegel_uniformization_1 fun o => Z o α := by
  have hb : padic_coefficient_condition (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    prime_condition_of_surjective _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact int_109.comp hb

private theorem event_measure_le_card_div {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : complex_function_condition_2.thi_100 P ≤ (s.card : ℝ) / n := by
  classical
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem inverse_quartic_error_le {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    int_to_lex_product (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have first_period_eq : 0 < M := by linarith
  unfold int_to_lex_product
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul first_period_eq.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have spe_100 : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one first_period_eq]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have finite_prime_condition_of_max_valuation_diff : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [finite_prime_condition_of_max_valuation_diff]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem endpoint_box_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Pl h_arg_11590 : Type} (e : endpoint_order_condition Pl h_arg_11590 σ) (π : Pl) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo π) ≤ Q (e.up π)) {B : characteristic_locus → Box Q} (hB : siegel_uniformization_1 B) :
    thi_100 (fun o => ((e.finite_polynomial_system_estimate u (B o) (e.up π)).val : ℤ) ≠
      ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) ≤ K⁻¹ := by
  classical
  have h_mem_1021 : siegel_uniformization_1 fun o => B o (e.up π) := siegel_uniformization_coord hB _
  have h_loc_10071 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) ≤ K⁻¹ := by
    push_cast
    have h_loc_3471 : (u.natAbs : ℝ) * Q (e.lo π) * K ≤ Q (e.up π) := by
      calc (u.natAbs : ℝ) * Q (e.lo π) * K ≤ H * Q (e.lo π) * K := by gcongr
        _ = H * K * Q (e.lo π) := by ring
        _ ≤ Q (e.up π) := hQ
    rw [div_le_iff₀ h_loc_10071]
    have := mul_le_mul_of_nonneg_right h_loc_3471 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up π) ≤ (Z (e.up π)).val + m * Q (e.lo π)) →
        ((e.finite_polynomial_system_estimate (m : ℤ) Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by
      intro Z int_109
      rw [not_le] at int_109
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have h_le_8669 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up π)).val + m * (Z (e.lo π)).val < Q (e.up π) := by linarith
      rw [e.system_estimate_up]
      have hc : Z (e.up π) + ((((m : ℤ) * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val + m * (Z (e.lo π)).val : ℕ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ thi_100 (fun o => Q (e.up π) ≤ (B o (e.up π)).val + m * Q (e.lo π)) :=
          event_measure_le_of_imp (fun o h => by by_contra h'; exact h (key _ h'))
      _ = complex_function_condition_2.thi_100 (fun y : ZMod (Q (e.up π)) => Q (e.up π) ≤ y.val + m * Q (e.lo π)) :=
          FiniteMeasureModels.uniform_event_pullback_eq h_mem_1021 (fun y => Q (e.up π) ≤ y.val + m * Q (e.lo π))
      _ ≤ ((Finset.Ico (Q (e.up π) - m * Q (e.lo π)) (Q (e.up π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          event_measure_le_card_div _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up π)).val < m * Q (e.lo π)) →
        ((e.finite_polynomial_system_estimate u Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
      intro Z int_109
      rw [not_lt] at int_109
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have h_le_8669 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have polynomial_descent_of_dehomogenization : (Z (e.up π)).val < Q (e.up π) := ZMod.val_lt _
      rw [e.system_estimate_up]
      have hc : Z (e.up π) + (((u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo π)).val : ℕ) : ℤ) ≤ ((Z (e.up π)).val : ℤ) := by exact_mod_cast h_le_8669.trans int_109
        push_cast at this
        linarith
      have hhi : ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) < (Q (e.up π) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by positivity
        have h2 : ((Z (e.up π)).val : ℤ) < (Q (e.up π) : ℤ) := by exact_mod_cast polynomial_descent_of_dehomogenization
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have h_loc_24055 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ thi_100 (fun o => (B o (e.up π)).val < m * Q (e.lo π)) :=
          event_measure_le_of_imp (fun o h => by by_contra h'; exact h (key _ h'))
      _ = complex_function_condition_2.thi_100 (fun y : ZMod (Q (e.up π)) => y.val < m * Q (e.lo π)) :=
          FiniteMeasureModels.uniform_event_pullback_eq h_mem_1021 (fun y => y.val < m * Q (e.lo π))
      _ ≤ ((Finset.range (m * Q (e.lo π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          event_measure_le_card_div _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Finset.card_range, h_loc_24055]
      _ ≤ K⁻¹ := hfin

theorem siegel_uniformization_eval {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : characteristic_locus → ∀ α, ZMod (q α)} (int_109 : siegel_uniformization_1 Z) (α : τ) : siegel_uniformization_1 fun o => Z o α :=
  siegel_uniformization_coord int_109 α

variable {Pl h_arg_11590 σ : Type}

theorem uniform_polynomial_coordinate [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (u : ℤ) {B : characteristic_locus → Box Q} (hB : siegel_uniformization_1 B) (α : σ) : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (B o) α :=
  siegel_uniformization_coord (FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) B hB) α

theorem not_torus_lower (e : endpoint_order_condition Pl h_arg_11590 σ) (π : Pl) : ¬ e.torus_realization_condition (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem not_torus_inr (e : endpoint_order_condition Pl h_arg_11590 σ) (j : h_arg_11590) : ¬ e.torus_realization_condition (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem finite_polynomial_system_shift {m : ℕ} [NeZero m] (e : endpoint_order_condition Pl h_arg_11590 σ) (u : ℤ) (X : σ → ZMod m) (π : Pl) :
    e.finite_polynomial_system_estimate (q := fun _ => m) u X (e.up π) = X (e.up π) + (u : ZMod m) * X (e.lo π) := by
  rw [e.system_estimate_up]
  push_cast
  simp

theorem separated_scale_weight_bound [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (hu : (|u| : ℝ) ≤ H)
    (hQ : ∀ π, H * K * Q (e.lo π) ≤ Q (e.up π)) {B : characteristic_locus → Box Q} (hB : siegel_uniformization_1 B) {E : σ → characteristic_locus → ZMod m}
    (hE : prime_power_residue_condition_1 τ E (fun α => exists_uniform_adjoint_residual_bound fun o => B o α)) :
    siegel_uniformization_1 (fun o α => e.finite_polynomial_system_estimate (q := fun _ => m) u (fun β => E β o) α) ∧
      ∀ α, thi_100 (fun o => e.finite_polynomial_system_estimate (q := fun _ => m) u (fun β => E β o) α ≠
        derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => e.finite_polynomial_system_estimate u (B o) α) o) ≤ 2 * τ + K⁻¹ := by
  classical
  refine ⟨FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate (q := fun _ => m) u) (fun o β => E β o) hE.1,
    fun α => ?_⟩
  have hK' : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
  by_cases height_linear_forms_le : e.torus_realization_condition α
  · obtain ⟨π, rfl⟩ := height_linear_forms_le
    calc _ ≤ thi_100 (fun o => (E (e.up π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.up π)) o ∨
              E (e.lo π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.lo π)) o) ∨
              ((e.finite_polynomial_system_estimate u (B o) (e.up π)).val : ℤ) ≠
                ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) := by
          refine event_measure_le_of_imp fun o h => ?_
          by_contra hn
          simp only [not_or, not_not] at hn
          obtain ⟨⟨h1, h2⟩, h3⟩ := hn
          apply h
          rw [finite_polynomial_system_shift]
          simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound] at h1 h2 ⊢
          rw [h1, h2, h3]
          push_cast
          ring
      _ ≤ (τ + τ) + K⁻¹ :=
          (frame_matrix_apply_add _ _).trans (add_le_add ((frame_matrix_apply_add _ _).trans (add_le_add (hE.2 _) (hE.2 _)))
            (endpoint_box_bound e π hK hu (hQ π) hB))
      _ = 2 * τ + K⁻¹ := by ring
  · have h1 : ∀ o, e.finite_polynomial_system_estimate (q := fun _ => m) u (fun β => E β o) α = E α o := fun o =>
      e.box_update_apply_of_inactive u _ α height_linear_forms_le
    have h2 : (fun o => e.finite_polynomial_system_estimate u (B o) α) = fun o => B o α :=
      funext fun o => e.box_update_apply_of_inactive u _ α height_linear_forms_le
    simp only [h1, h2]
    linarith [hE.2 α]

theorem bounded_family_comparison {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

section Flat

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {𝒦 : Set W.M.F}

theorem sum_character_sum_type (h : AdditivePairingCone 𝒦) {A C : Type} [Fintype A] [Fintype C] (g : A ⊕ C → W.M.F)
    (hg : ∀ x, g x ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum Finset.univ g = prime_power_fiber_scaling_finset_sum Finset.univ (fun a => g (Sum.inl a)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun c => g (Sum.inr c)) := by
  classical
  have hU : (Finset.univ : Finset (A ⊕ C)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : A ↪ A ⊕ C))
      (Finset.univ.map (Function.Embedding.inr : C ↪ A ⊕ C)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hx'
    exact Sum.inr_ne_inl hc
  rw [hU, com_125.Cone.LocalResidueMeasures.finset_sum_character_union_1 h hd (fun x _ => hg x),
    PrimeAverages.sum_character_map h _ (fun x _ => hg _), PrimeAverages.sum_character_map h _ (fun x _ => hg _)]
  rfl

theorem sum_character_fin_two (h : AdditivePairingCone 𝒦) (u : Fin 2 → W.M.F) (hu : ∀ i, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = u 0 ⊞₂ u 1 := by
  have hU : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [hU, com_125.Cone.LocalResidueMeasures.finset_sum_character_insert h (by decide) (fun i _ => hu i)]
  congr 1
  unfold prime_power_fiber_scaling_finset_sum
  simp

theorem sum_character_split_1 (h : AdditivePairingCone 𝒦) {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ]
    (e : endpoint_order_condition Pl h_arg_11590 σ) (f : σ → W.M.F) (hf : ∀ α, f α ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum Finset.univ f =
      prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i)))) := by
  classical
  have h1 : prime_power_fiber_scaling_finset_sum Finset.univ f = prime_power_fiber_scaling_finset_sum Finset.univ (fun x => f (e x)) := by
    rw [← Finset.map_univ_equiv e, PrimeAverages.sum_character_map h e.toEmbedding (fun i _ => hf _)]
    rfl
  have hmem : ∀ x, Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i))) x ∈ 𝒦 := by
    intro x
    cases x with
    | inl π => exact h.box _ (hf _) _ (hf _)
    | inr i => exact hf _
  rw [h1, sum_character_sum_type h _ (fun x => hf _), sum_character_sum_type h _ hmem]
  congr 1
  rw [← Finset.univ_product_univ, com_125.Cone.LocalResidueMeasures.sum_character_product h _ _ (fun q => hf _)]
  refine PrimeAverages.finset_sum_character_congr_1 fun π _ => ?_
  rw [sum_character_fin_two h _ (fun i => hf _)]
  rfl

end Flat

end ExtendedRiemannHypothesis_1.BlockNormalForm.LogarithmicBlockBounds
