module

public import P.MeasureOrLe_M28963

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceDistributions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_extension_prime_power (E : BlowupSequenceOpenCover L) {μ : Type} [Fintype μ] [DecidableEq μ] (e : ℕ) {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] (V : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (hnone : q none = E.P ^ e)
    (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) (hV : E.coordinate_extension_condition V) (hc : 1 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T)
    (k : μ) :
    thi_100 (fun o => E.w.conjugate_integer_family 1 (E.add_residue_representatives (V (some k)) (V none)) o ≠ E.w.conjugate_integer_family 1 (V (some k)) o + E.w.conjugate_integer_family 1 (V none) o) ≤
      E.sc.τ / 8 := by
  classical
  have hsub : ∀ o, E.w.conjugate_integer_family 1 (E.add_residue_representatives (V (some k)) (V none)) o ≠
      E.w.conjugate_integer_family 1 (V (some k)) o + E.w.conjugate_integer_family 1 (V none) o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val := by
    intro o h
    by_contra hn
    simp only [not_exists, not_and, not_le] at hn
    apply h
    simp only [Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := hn j (Finset.mem_univ _)
    have hb : (V none o j).val < E.P ^ e := by
      rw [← hnone]
      exact ZMod.val_lt _
    have h_loc_24222 : (V none o j).val < q (some k) := by omega
    have wed_100 : (E.add_residue_representatives (V (some k)) (V none) o j).val = (V (some k) o j).val + (V none o j).val := by
      show (V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))).val = _
      rw [ZMod.val_add_of_lt, ZMod.val_natCast, Nat.mod_eq_of_lt h_loc_24222]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_loc_24222]
      omega
    rw [wed_100, Nat.cast_add, add_smul]
  have hunion : thi_100 (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val) ≤
      ∑ j, thi_100 (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) := by
    unfold thi_100
    have hs : {o | ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val} =
        ⋃ j ∈ (Finset.univ : Finset E.w.D), {o | q (some k) - E.P ^ e ≤ (V (some k) o j).val} := by
      ext o
      simp
    rw [hs]
    exact MeasureTheory.measureReal_biUnion_finset_le _ _
  have h_loc_18213 : ∀ j, thi_100 (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) ≤
      (E.P ^ e : ℕ) / (q (some k) : ℝ) := by
    intro j
    let f : (∀ i, mem_of_coordinate_extension E.w.D (q i)) →+ ZMod (q (some k)) :=
      (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (q (some k))) j).comp
        (Pi.evalAddMonoidHom (fun i => mem_of_coordinate_extension E.w.D (q i)) (some k))
    have hf : Function.Surjective f := fun c => ⟨Pi.single (some k) (fun _ => c), by simp [f]⟩
    have hV' : siegel_uniformization_1 (fun o i => V i o) := hV
    have hU : siegel_uniformization_1 (f ∘ fun o i => V i o) := hV'.comp (prime_condition_of_surjective f hf)
    have hpr := FiniteMeasureModels.uniform_event_pullback_eq hU (fun a : ZMod (q (some k)) => q (some k) - E.P ^ e ≤ a.val)
    calc thi_100 (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val)
        = complex_function_condition_2.thi_100 (fun a : ZMod (q (some k)) => q (some k) - E.P ^ e ≤ a.val) := hpr
      _ ≤ (E.P ^ e : ℕ) / (q (some k) : ℝ) := by
        unfold complex_function_condition_2.thi_100
        rw [ZMod.card]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Nat.cast_le.mpr
        calc _ ≤ ((Finset.Ico (q (some k) - E.P ^ e) (q (some k))).image (fun n : ℕ => (n : ZMod (q (some k))))).card := by
              apply Finset.card_le_card
              intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              simp only [Finset.mem_image, Finset.mem_Ico]
              exact ⟨a.val, ⟨ha, ZMod.val_lt a⟩, ZMod.natCast_zmod_val a⟩
          _ ≤ (Finset.Ico (q (some k) - E.P ^ e) (q (some k))).card := Finset.card_image_le
          _ = q (some k) - (q (some k) - E.P ^ e) := Nat.card_Ico _ _
          _ ≤ E.P ^ e := by omega
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have h_lt_117 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (by omega : 0 < E.P)
  have hm : (0 : ℝ) < ((E.P ^ e : ℕ) : ℝ) := by positivity
  have h_lt_473 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
  have h_loc_12721 : ((E.P ^ e : ℕ) : ℝ) / (q (some k) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    rw [hsome k]
    push_cast
    field_simp
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans (E.pow_le.trans hZT)
  have hW := E.log_terms_le_fractional_powers.1.2
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hβ : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans hW.2.2.1
  have hx : (100 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have h_loc_4340 : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ (by linarith) (by omega)).trans hW.2.2.2.1
  have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    simpa [BlowupSequenceOpenCover.Υ] using this
  have h_le_4468 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by linarith) h_loc_4340 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans h_le_468
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
  calc thi_100 (fun o => E.w.conjugate_integer_family 1 (E.add_residue_representatives (V (some k)) (V none)) o ≠
               E.w.conjugate_integer_family 1 (V (some k)) o + E.w.conjugate_integer_family 1 (V none) o)
      ≤ thi_100 (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val) :=
        PlaceDistributions.locus_measure_mono hsub
    _ ≤ ∑ j, thi_100 (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) := hunion
    _ ≤ ∑ _j : E.w.D, ((E.P ^ e : ℕ) : ℝ) / (q (some k) : ℝ) := Finset.sum_le_sum fun j _ => h_loc_18213 j
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_loc_12721]
        ring
    _ ≤ E.sc.T / (E.g.β * E.sc.T) ^ 4 := div_le_div₀ (by linarith) hD (by positivity) h_le_4468
    _ ≤ E.g.β⁻¹ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hx3 : (8 : ℝ) ≤ (E.g.β * E.sc.T) ^ 3 := by
          have := le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.g.β * E.sc.T) (by norm_num : (3 : ℕ) ≠ 0)
          linarith
        have : E.sc.T * 8 ≤ E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 := by
          have h_ne_zero_1056 : E.g.β ≠ 0 := by linarith
          have e1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.sc.T * (E.g.β * E.sc.T) ^ 3 := by
            field_simp
          rw [e1]
          exact mul_le_mul_of_nonneg_left hx3 (by linarith)
        linarith
    _ ≤ E.sc.τ / 8 := by linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_4

end
