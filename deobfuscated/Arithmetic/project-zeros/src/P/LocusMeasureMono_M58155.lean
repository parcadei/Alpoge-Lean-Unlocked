module

public import P.RationalBoxApproximation_M51188
public import P.DetOneFamilyEstimate_M26220

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem locus_measure_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem uniformization_apply {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : characteristic_locus → ∀ α, ZMod (q α)} (int_109 : siegel_uniformization_1 Z) (α : τ) : siegel_uniformization_1 fun o => Z o α := by
  have hb : padic_coefficient_condition (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    prime_condition_of_surjective _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact int_109.comp hb

private theorem event_mass_le_card_div {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : complex_function_condition_2.thi_100 P ≤ (s.card : ℝ) / n := by
  classical
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem coordinatewise_pair_eq (e : endpoint_order_condition Unit Empty σ) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, Inv_100 w (Γ α))
    (Z : characteristic_locus → ∀ α, Γ α) :
    (Inv_100.wei_100 F).Y Z = (F (e.up ())).Y (fun o => Z o (e.up ())) ⊞₂ (F (e.lo ())).Y (fun o => Z o (e.lo ())) := by
  have eva_108 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset σ) = {e.up (), e.lo ()} := by
    ext α
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · left; rfl
      · right; rfl
    · exact x.elim
  show Inv_100.evaluate_siegel_family F Z = _
  unfold Inv_100.evaluate_siegel_family
  rw [huniv, Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.sum_pair_eq_binary_sum eva_108]

theorem single_endpoint_weight_bound (e : endpoint_order_condition Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q) (polynomial_differentiation : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi) {Hn T : ℝ}
    (hle_101 : 1 ≤ Hn) (hwH : (wi : ℝ) ≤ Hn) (hT : 1 ≤ T) (hQ : Hn * T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()))
    {X' : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q)} (hX' : siegel_uniformization_1 X') :
    siegel_uniformization_1 (exi_114 (fun o => e.ex a wi (X' o) (e.up ())) (fun o => e.ex a wi (X' o) (e.lo ()))) ∧
      (∀ o, ((e.box_place_index a (X' o) () : ℕ) : ZMod (Q (e.lo ()))) = e.ex a wi (X' o) (e.lo ())) ∧
      thi_100 (fun o => ((X' o (e.up ())).val : ℤ) ≠
        (a : ℤ) * (((e.ex a wi (X' o) (e.up ())).val : ℤ) + wi * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) +
          ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ 2 * (T ^ 4)⁻¹ ∧
      ∀ s : ℤ, 0 ≤ s → (s : ℝ) ≤ Hn →
        thi_100 (fun o => ((e.finite_polynomial_system_estimate s (e.ex a wi (X' o)) (e.up ())).val : ℤ) ≠
          ((e.ex a wi (X' o) (e.up ())).val : ℤ) + s * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ (T ^ 4)⁻¹ := by
  classical
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  have eva_108 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have finite_family_of_valuation_bound : e.symm (e.up ()) = Sum.inl ((), 0) := e.symm_apply_apply _
  have exists_bounded_automorphy_factor_1 : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  have h_loc_9085 : e.skew_adjoint_of_hermitian_contraction a Q (e.up ()) = a * Q (e.up ()) := by simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, finite_family_of_valuation_bound]
  have h_loc_3389 : e.skew_adjoint_of_hermitian_contraction a Q (e.lo ()) = Q (e.lo ()) / a := by simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, exists_bounded_automorphy_factor_1]
  have h_loc_7244 : ∀ X : Box (e.skew_adjoint_of_hermitian_contraction a Q),
      e.ex a (n : ℤ) X (e.up ()) = ((e.box_place_weight a n X () : ℤ) : ZMod (Q (e.up ()))) := by
    intro X; simp [endpoint_order_condition.ex, finite_family_of_valuation_bound]
  have h_loc_16321 : ∀ X : Box (e.skew_adjoint_of_hermitian_contraction a Q),
      e.ex a (n : ℤ) X (e.lo ()) = ((e.box_place_index a X () : ℕ) : ZMod (Q (e.lo ()))) := by
    intro X; simp [endpoint_order_condition.ex, exists_bounded_automorphy_factor_1]
  have h_lt_943 : ∀ X : Box (e.skew_adjoint_of_hermitian_contraction a Q), (X (e.lo ())).val < Q (e.lo ()) / a := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.lo ()))) h_loc_3389
  have h_loc_8652 : ∀ X : Box (e.skew_adjoint_of_hermitian_contraction a Q), (X (e.up ())).val < a * Q (e.up ()) := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.up ()))) h_loc_9085
  have hei_109 : ∀ X : Box (e.skew_adjoint_of_hermitian_contraction a Q), e.box_place_index a X () < Q (e.lo ()) := by
    intro X
    have hr : (X (e.up ())).val % a < a := Nat.mod_lt _ ha.1
    have hd : a * (Q (e.lo ()) / a) = Q (e.lo ()) := Nat.mul_div_cancel' (ha.2 ())
    have h1 : a * ((X (e.lo ())).val + 1) ≤ a * (Q (e.lo ()) / a) := Nat.mul_le_mul_left _ (h_lt_943 X)
    rw [hd, Nat.mul_add, Nat.mul_one] at h1
    unfold endpoint_order_condition.box_place_index
    linarith
  have h_loc_24823 : ∀ X : Box (e.skew_adjoint_of_hermitian_contraction a Q), (e.ex a (n : ℤ) X (e.lo ())).val = e.box_place_index a X () := by
    intro X; rw [h_loc_16321, ZMod.val_natCast, Nat.mod_eq_of_lt (hei_109 X)]
  have hE : siegel_uniformization_1 fun o => e.ex a (n : ℤ) (X' o) := hX'.comp (e.extended_padic_condition ha _)
  refine ⟨?_, fun o => (h_loc_16321 (X' o)).symm, ?_, ?_⟩
  · let g : Box Q →+ ZMod (Q (e.up ())) × ZMod (Q (e.lo ())) :=
      (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.up ())).prod
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.lo ()))
    have hg : padic_coefficient_condition g := prime_condition_of_surjective g (by
      rintro ⟨y₁, y₂⟩
      refine ⟨Function.update (Function.update 0 (e.up ()) y₁) (e.lo ()) y₂, ?_⟩
      simp [g, eva_108])
    exact hE.comp hg
  · have key : ∀ X : Box (e.skew_adjoint_of_hermitian_contraction a Q), ¬ ((X (e.up ())).val / a < (1 + n) * Q (e.lo ())) →
        ((X (e.up ())).val : ℤ) = (a : ℤ) * (((e.ex a (n : ℤ) X (e.up ())).val : ℤ) +
          (n : ℤ) * ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ)) + ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ) := by
      intro X hX
      rw [not_lt] at hX
      have hx := h_lt_943 X
      have hxl : (X (e.lo ())).val < Q (e.lo ()) := lt_of_lt_of_le hx (Nat.div_le_self _ _)
      have height_ratio_le : (X (e.up ())).val / a < Q (e.up ()) := by
        rw [Nat.div_lt_iff_lt_mul ha.1, mul_comm]; exact h_loc_8652 X
      have h_loc_20566 := hei_109 X
      have h_loc_16518 : n * e.box_place_index a X () ≤ n * Q (e.lo ()) := Nat.mul_le_mul_left _ h_loc_20566.le
      have hsum : (X (e.lo ())).val + n * e.box_place_index a X () < (X (e.up ())).val / a := by
        rw [Nat.add_mul, Nat.one_mul] at hX; linarith
      have h_mem_1528 : 0 ≤ e.box_place_weight a n X () := by
        unfold endpoint_order_condition.box_place_weight
        have : (((X (e.lo ())).val + n * e.box_place_index a X () : ℕ) : ℤ) < (((X (e.up ())).val / a : ℕ) : ℤ) := by
          exact_mod_cast hsum
        simp only [Nat.cast_add, Nat.cast_mul] at this
        linarith
      have h_lt_234 : e.box_place_weight a n X () < Q (e.up ()) := by
        unfold endpoint_order_condition.box_place_weight
        have : (((X (e.up ())).val / a : ℕ) : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast height_ratio_le
        have h2 : (0 : ℤ) ≤ (n : ℤ) * (e.box_place_index a X () : ℤ) := by positivity
        have h3 : (0 : ℤ) ≤ ((X (e.lo ())).val : ℤ) := by positivity
        linarith
      have h_loc_11074 : ((e.ex a (n : ℤ) X (e.up ())).val : ℤ) = e.box_place_weight a n X () := by
        rw [h_loc_7244, ZMod.val_intCast, Int.emod_eq_of_lt h_mem_1528 (by exact_mod_cast h_lt_234)]
      rw [h_loc_11074, h_loc_24823 X]
      have log_height_nat_cast_le_finrank_mul := Nat.div_add_mod (X (e.up ())).val a
      have hz : (a : ℤ) * (((X (e.up ())).val / a : ℕ) : ℤ) + (((X (e.up ())).val % a : ℕ) : ℤ) =
          ((X (e.up ())).val : ℤ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
      unfold endpoint_order_condition.box_place_weight endpoint_order_condition.box_place_index
      simp only [Nat.cast_add, Nat.cast_mul]
      linear_combination -hz
    have integral_base_eq : (0 : ℝ) < T ^ 4 := by positivity
    have h_loc_10071 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
    have hn : (n : ℝ) ≤ Hn := by exact_mod_cast hwH
    have h_loc_8304 : (0 : ℝ) ≤ Q (e.lo ()) := by positivity
    calc _ ≤ thi_100 (fun o => (X' o (e.up ())).val / a < (1 + n) * Q (e.lo ())) :=
          locus_measure_mono (fun o h => by by_contra h'; exact h (key _ h'))
      _ = complex_function_condition_2.thi_100 (fun y : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up ())) => y.val / a < (1 + n) * Q (e.lo ())) :=
          FiniteMeasureModels.uniform_event_pullback_eq (uniformization_apply hX' _) (fun y => y.val / a < (1 + n) * Q (e.lo ()))
      _ ≤ ((Finset.range ((1 + n) * Q (e.lo ()) * a)).card : ℝ) / (e.skew_adjoint_of_hermitian_contraction a Q (e.up ()) : ℕ) :=
          event_mass_le_card_div _ (fun y hy => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha.1).mp hy))
      _ ≤ 2 * (T ^ 4)⁻¹ := by
          rw [Finset.card_range, h_loc_9085]
          push_cast
          have h_loc_3471 : (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Q (e.up ()) := by
            have h1 : (1 + n : ℝ) ≤ 2 * Hn := by linarith
            calc (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Hn * Q (e.lo ()) * T ^ 4 := by
                  gcongr
              _ = 2 * (Hn * T ^ 4 * Q (e.lo ())) := by ring
              _ ≤ 2 * Q (e.up ()) := by linarith
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right h_loc_3471 (inv_nonneg.mpr integral_base_eq.le)
          rw [mul_assoc, mul_inv_cancel₀ integral_base_eq.ne', mul_one] at this
          nlinarith
  · intro s hs0 h_le_8393
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    have h_mem_1021 : siegel_uniformization_1 fun o => e.ex a (n : ℤ) (X' o) (e.up ()) := uniformization_apply hE _
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.finite_polynomial_system_estimate (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z int_109
      rw [not_le] at int_109
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_le_8669 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.system_estimate_up]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    have integral_base_eq : (0 : ℝ) < T ^ 4 := by positivity
    have h_loc_10071 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hm : (m : ℝ) ≤ Hn := by exact_mod_cast h_le_8393
    calc _ ≤ thi_100 (fun o => Q (e.up ()) ≤ (e.ex a (n : ℤ) (X' o) (e.up ())).val + m * Q (e.lo ())) :=
          locus_measure_mono (fun o h => by by_contra h'; exact h (key _ h'))
      _ = complex_function_condition_2.thi_100 (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          FiniteMeasureModels.uniform_event_pullback_eq h_mem_1021 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          event_mass_le_card_div _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ (T ^ 4)⁻¹ := by
          rw [Nat.card_Ico]
          have hc : ((Q (e.up ()) - (Q (e.up ()) - m * Q (e.lo ())) : ℕ) : ℝ) ≤ m * Q (e.lo ()) := by
            exact_mod_cast tsub_tsub_le
          have h_loc_3471 : (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Q (e.up ()) := by
            calc (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Hn * Q (e.lo ()) * T ^ 4 := by gcongr
              _ = Hn * T ^ 4 * Q (e.lo ()) := by ring
              _ ≤ Q (e.up ()) := hQ
          rw [div_le_iff₀ h_loc_10071]
          have := mul_le_mul_of_nonneg_right h_loc_3471 (inv_nonneg.mpr integral_base_eq.le)
          rw [mul_assoc, mul_inv_cancel₀ integral_base_eq.ne', mul_one] at this
          nlinarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration
