module

public import P.ConeSumLeAdd_M91343

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.ModularMeasure_12
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis ModularSum

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem eq_of_coordinate_data {D a b x y : ℕ} (hD : 0 < D) (hx : x < D) (hy : y < D)
    (h : a * D + x = b * D + y) : a = b ∧ x = y := by
  have h1 : (a * D + x) / D = (b * D + y) / D := by rw [h]
  have h2 : (a * D + x) % D = (b * D + y) % D := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * D), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * D), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

theorem mixed_radix_lt {D m a x : ℕ} (ha : a < m) (hx : x < D) : a * D + x < D * m := by
  have h1 : (a + 1) * D ≤ m * D := Nat.mul_le_mul_right D ha
  nlinarith

theorem nat_eq_of_zmod_cast_eq {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem square_modulus_coordinate_decomposition {h : ℕ} {D exponents : σ → ℕ} [NeZero h] [∀ α, NeZero (D α)] [∀ α, NeZero (exponents α)]
    [∀ α, NeZero (D α * h ^ 2)] {U : characteristic_locus → ∀ α, ZMod (exponents α)} {V₀ : characteristic_locus → ∀ _ : σ, ZMod (h ^ 2)}
    {bounded_field_representation : characteristic_locus → ∀ _ : σ, ZMod h} {L : characteristic_locus → ∀ α, ZMod (D α)} (hG : siegel_uniformization_1 (exi_114 U (exi_114 V₀ (exi_114 bounded_field_representation L)))) :
    siegel_uniformization_1 fun ω α => (((V₀ ω α + (((bounded_field_representation ω α).val : ℕ) : ZMod (h ^ 2))).val * D α + (L ω α).val : ℕ) :
      ZMod (D α * h ^ 2)) := by
  let f : ((∀ α, ZMod (exponents α)) × ((∀ _ : σ, ZMod (h ^ 2)) × ((∀ _ : σ, ZMod h) × (∀ α, ZMod (D α))))) →
      (∀ α, ZMod (D α * h ^ 2)) × ((∀ α, ZMod (exponents α)) × (∀ _ : σ, ZMod h)) := fun p =>
    (fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (h ^ 2))).val * D α + (p.2.2.2 α).val : ℕ) :
      ZMod (D α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, h_loc_12741⟩ := he
      subst hu h_loc_12741
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have := nat_eq_of_zmod_cast_eq (mixed_radix_lt (ZMod.val_lt _) (l α).val_lt)
          (mixed_radix_lt (ZMod.val_lt _) (l' α).val_lt) e1
        obtain ⟨h1, h2⟩ := eq_of_coordinate_data hD (l α).val_lt (l' α).val_lt this
        exact ⟨add_right_cancel (ZMod.val_injective _ h1), ZMod.val_injective _ h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => (key α).1, trivial, funext fun α => (key α).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv hG (Equiv.ofBijective f hf))
  exact this

theorem measure_val_lt_le {n : ℕ} [NeZero n] {E : characteristic_locus → ZMod n} (hE : siegel_uniformization_1 E) (c : ℕ) :
    thi_100 (fun ω => (E ω).val < c) ≤ (c : ℝ) / n := by
  classical
  rw [FiniteMeasureModels.uniform_event_pullback_eq hE (fun u => u.val < c), complex_function_condition_2.thi_100, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => u.val < c).card ≤ (Finset.range c).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simpa using hu
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Finset.card_range] at hcard
  have h' : ((Finset.univ.filter fun u : ZMod n => u.val < c).card : ℝ) ≤ c := by exact_mod_cast hcard
  convert h'

theorem uniform_residue_tail_le {n : ℕ} [NeZero n] {E : characteristic_locus → ZMod n} (hE : siegel_uniformization_1 E) (c : ℕ) :
    thi_100 (fun ω => n ≤ (E ω).val + c) ≤ (c : ℝ) / n := by
  classical
  rw [FiniteMeasureModels.uniform_event_pullback_eq hE (fun u => n ≤ u.val + c), complex_function_condition_2.thi_100, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card ≤ (Finset.Ico (n - c) n).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, u.val_lt⟩
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Nat.card_Ico] at hcard
  have : n - (n - c) ≤ c := by omega
  have h' : ((Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card : ℝ) ≤ c := by
    exact_mod_cast hcard.trans this
  convert h'

theorem siegel_uniformization_add_scaled {q exponents N : ℕ} [NeZero q] [NeZero exponents] [NeZero N] {P : ℕ} {τ₁ τ₂ : ℝ}
    {Z X : characteristic_locus → ZMod q} {U : characteristic_locus → ZMod exponents} {Y : characteristic_locus → ZMod N} (int_109 : siegel_uniformization_1 Z) (hU : siegel_uniformization_1 U)
    (hX : ∀ ω, X ω = Z ω + (((U ω).val : ℕ) : ZMod q) - ((P * (Y ω).val : ℕ) : ZMod q))
    (h1 : (P : ℝ) * N ≤ τ₁ * exponents) (h2 : (exponents : ℝ) ≤ τ₂ * q) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound Z ω + exists_uniform_adjoint_residual_bound (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod exponents)) ω) ≤ τ₁ + τ₂ := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h_mem_2319 : (0 : ℝ) < exponents := Nat.cast_pos.mpr (NeZero.pos exponents)
  have hA := measure_val_lt_le hU (P * N)
  have hB := uniform_residue_tail_le int_109 exponents
  have hmono : thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound Z ω + exists_uniform_adjoint_residual_bound (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod exponents)) ω) ≤
      thi_100 (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + exponents) := by
    unfold thi_100
    refine MeasureTheory.measureReal_mono (fun ω h_loc_9509 => ?_) (MeasureTheory.measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at h_loc_9509 ⊢
    by_contra hc
    push Not at hc
    obtain ⟨hc1, nor_101⟩ := hc
    apply h_loc_9509
    have hy : P * (Y ω).val ≤ (U ω).val := le_trans (Nat.mul_le_mul_left P (Y ω).val_lt.le) hc1
    have h_loc_10578 : U ω - ((P * (Y ω).val : ℕ) : ZMod exponents) = (((U ω).val - P * (Y ω).val : ℕ) : ZMod exponents) := by
      rw [Nat.cast_sub hy, ZMod.natCast_zmod_val]
    have h_lt_278 : (U ω).val - P * (Y ω).val < exponents := lt_of_le_of_lt (Nat.sub_le _ _) (U ω).val_lt
    have h_loc_3417 : (U ω - ((P * (Y ω).val : ℕ) : ZMod exponents)).val = (U ω).val - P * (Y ω).val := by
      rw [h_loc_10578, ZMod.val_natCast, Nat.mod_eq_of_lt h_lt_278]
    have hX' : X ω = (((Z ω).val + ((U ω).val - P * (Y ω).val) : ℕ) : ZMod q) := by
      rw [hX ω, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_zmod_val]
      ring
    have hlt : (Z ω).val + ((U ω).val - P * (Y ω).val) < q := by omega
    show ((X ω).val : ℤ) = ((Z ω).val : ℤ) + ((U ω - ((P * (Y ω).val : ℕ) : ZMod exponents)).val : ℤ)
    rw [h_loc_3417, hX', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have exists_linear_derivation_matrix : thi_100 (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + exponents) ≤
      thi_100 (fun ω => (U ω).val < P * N) + thi_100 (fun ω => q ≤ (Z ω).val + exponents) := by
    unfold thi_100
    rw [Set.ofPred_or]
    exact MeasureTheory.measureReal_union_le _ _
  have e1 : (((P * N : ℕ) : ℝ)) / exponents ≤ τ₁ := by
    rw [div_le_iff₀ h_mem_2319]
    push_cast
    linarith
  have e2 : (exponents : ℝ) / q ≤ τ₂ := by
    rw [div_le_iff₀ hq]
    linarith
  linarith

theorem event_weight_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem uniform_upper_tail_le {N : ℕ} [NeZero N] {Y : characteristic_locus → ZMod N} (hY : siegel_uniformization_1 Y) (t : ℕ) :
    thi_100 (fun ω => t ≤ (Y ω).val) ≤ ((N - t : ℕ) : ℝ) / N := by
  rw [FiniteMeasureModels.uniform_event_pullback_eq hY (fun y => t ≤ y.val)]
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card ≤ (Finset.Ico t N).card := by
    apply Finset.card_le_card_of_injOn (fun y : ZMod N => y.val)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨hy, ZMod.val_lt y⟩
    · intro a _ b _ hab
      exact ZMod.val_injective N hab
  rw [Nat.card_Ico] at hc
  have hc' : ((Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card : ℝ) ≤ ((N - t : ℕ) : ℝ) := by
    exact_mod_cast hc
  convert hc'

theorem prob_zero_le_inv {h : ℕ} [NeZero h] {Y : characteristic_locus → ZMod h} (hY : siegel_uniformization_1 Y) :
    thi_100 (fun ω => Y ω = 0) ≤ 1 / h := by
  rw [FiniteMeasureModels.uniform_event_pullback_eq hY (fun y => y = 0)]
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod h => y = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha, hb]
  have hc' : ((Finset.univ.filter (fun y : ZMod h => y = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  convert hc'

theorem endpoint_box_bound {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] {P : ℕ} {τ : ℝ}
    {X X' : characteristic_locus → ZMod q} {Y : characteristic_locus → ZMod N} {W : characteristic_locus → ZMod M} (hY : siegel_uniformization_1 Y)
    (hX' : ∀ ω, X' ω = X ω + ((P * (Y ω).val : ℕ) : ZMod q) -
      ((P * (Y ω + (((W ω).val : ℕ) : ZMod N)).val : ℕ) : ZMod q))
    (hM : (M : ℝ) ≤ τ * N) :
    thi_100 (fun ω => X' ω ≠ valuation_of_directional_difference X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω) ≤ τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ valuation_of_directional_difference X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω → N - M ≤ (Y ω).val := by
    intro ω eva_108
    by_contra hlt'
    have hlt := not_le.mp hlt'
    apply eva_108
    have hW : (W ω).val < M := ZMod.val_lt _
    have hsum : (Y ω).val + (W ω).val < N := by omega
    have h_loc_14161 : (W ω).val < N := by omega
    have wed_100 : (Y ω + (((W ω).val : ℕ) : ZMod N)).val = (Y ω).val + (W ω).val := by
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_loc_14161]
      exact hsum
    rw [hX' ω, wed_100]
    simp only [valuation_of_directional_difference]
    push_cast
    ring
  have hMN : N - (N - M) ≤ M := by omega
  calc thi_100 _ ≤ thi_100 (fun ω => N - M ≤ (Y ω).val) := event_weight_mono key
    _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := uniform_upper_tail_le hY _
    _ ≤ (M : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast hMN
    _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM

theorem frame_matrix_modular_expansion {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : characteristic_locus → ZMod (h ^ 2)} {bounded_field_representation : characteristic_locus → ZMod h} {L Y₀ : characteristic_locus → ZMod D} (hH : siegel_uniformization_1 bounded_field_representation) :
    thi_100 (fun ω => (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
             (((((((bounded_field_representation ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
               ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((bounded_field_representation ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  have key : ∀ ω, (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
        (((((((bounded_field_representation ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
          ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((bounded_field_representation ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2)) → bounded_field_representation ω = 0 := by
    intro ω eva_108
    by_contra h0
    apply eva_108
    have h_le_3732 : 1 ≤ (bounded_field_representation ω).val := Nat.one_le_iff_ne_zero.mpr fun e => h0 ((ZMod.val_eq_zero _).mp e)
    have h_loc_12741 : (bounded_field_representation ω).val < h := ZMod.val_lt _
    have hy : (Y₀ ω).val < D := ZMod.val_lt _
    have hl : (L ω).val < D := ZMod.val_lt _
    have hD1 : D ≤ (bounded_field_representation ω).val * D := Nat.le_mul_of_pos_left D h_le_3732
    have hle : (Y₀ ω).val ≤ (bounded_field_representation ω).val * D + (L ω).val := by omega
    have h_diff_29 : ((bounded_field_representation ω).val + 1) * D ≤ h * D := Nat.mul_le_mul_right D h_loc_12741
    have hlt : (bounded_field_representation ω).val * D + (L ω).val - (Y₀ ω).val < h * D := by
      have : (bounded_field_representation ω).val * D + (L ω).val < ((bounded_field_representation ω).val + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hW : ((((bounded_field_representation ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val =
        (bounded_field_representation ω).val * D + (L ω).val - (Y₀ ω).val := by
      rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have h_loc_110 : (bounded_field_representation ω).val < h ^ 2 := lt_of_lt_of_le h_loc_12741 (Nat.le_self_pow two_ne_zero h)
    have hV : (V₀ ω + (((bounded_field_representation ω).val : ℕ) : ZMod (h ^ 2))).val = ((V₀ ω).val + (bounded_field_representation ω).val) % h ^ 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_loc_110]
    have orbit_height : ((((V₀ ω).val + (bounded_field_representation ω).val) % h ^ 2 * D : ℕ) : ZMod (D * h ^ 2)) =
        ((((V₀ ω).val + (bounded_field_representation ω).val) * D : ℕ) : ZMod (D * h ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mul_comm D (h ^ 2), Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
        Nat.mod_mod]
    have hsum : (V₀ ω).val * D + (Y₀ ω).val + ((bounded_field_representation ω).val * D + (L ω).val - (Y₀ ω).val) =
        ((V₀ ω).val + (bounded_field_representation ω).val) * D + (L ω).val := by
      rw [add_assoc, Nat.add_sub_cancel' hle]
      ring
    rw [hW, hV, ← Nat.cast_add, hsum, Nat.cast_add, Nat.cast_add, orbit_height]
  calc thi_100 _ ≤ thi_100 (fun ω => bounded_field_representation ω = 0) := event_weight_mono key
    _ ≤ 1 / h := prob_zero_le_inv hH

end com_125.ModularMeasure_12
