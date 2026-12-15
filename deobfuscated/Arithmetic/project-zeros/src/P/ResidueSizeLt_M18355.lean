module

public import P.NumberFieldCoordinateConditions_M81766

@[expose] public section

noncomputable section
namespace com_125
namespace ModularIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def residue_pair_sub_mul_equiv : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (combine_residues P c.1 c.2, c.2)
  invFun c := (c.1 + ((P * c.2.val : ℕ) : ZMod q), c.2)
  left_inv c := by simp [combine_residues]
  right_inv c := by simp [combine_residues]

def residue_pair_equiv_3 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, residue_shift P Ω c.1 c.2)
  invFun c := (c.1, c.2 + ((residue_size P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp [residue_shift]
  right_inv c := by simp [residue_shift]

def residue_pair_add_size_equiv : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, c.2 + ((residue_size P Ω c.1 : ℕ) : ZMod D))
  invFun c := (c.1, c.2 - ((residue_size P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp
  right_inv c := by simp

theorem residue_size_lt (h_mem_2487 : 0 < Ω) (a : ZMod q) : residue_size P Ω a < Ω :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ h_mem_2487)

theorem prime_power_failure_probability_le [NeZero q] [NeZero D] (hP : 1 ≤ P) (h_mem_2487 : 1 ≤ Ω) {X'' : characteristic_locus → ZMod q} {Y₀ : characteristic_locus → ZMod D}
    (hU : siegel_uniformization_1 (exi_114 X'' Y₀)) :
    thi_100 (fun ω => ¬ Num_100 P Ω (X'' ω) (Y₀ ω)) ≤ 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω) := by
  have hPp : 0 < P := hP
  have h_lt_1045 : 0 < Ω := h_mem_2487
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hqp : (0 : ℝ) < q := lt_of_le_of_ne (Nat.cast_nonneg _) hq.symm
  have h_loc_6066 : (0 : ℝ) < D := lt_of_le_of_ne (Nat.cast_nonneg _) hD.symm
  have h_le_6804 : (0 : ℝ) < Ω := by exact_mod_cast h_lt_1045
  have h_loc_5753 : (1 : ℝ) ≤ Ω := by exact_mod_cast h_mem_2487
  have h_le_7266 : ((Fintype.card (ZMod q × ZMod D) : ℕ) : ℝ) = (q : ℝ) * D := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; ring
  have hX : siegel_uniformization_1 (exi_114 (fun ω => combine_residues P (X'' ω) (Y₀ ω)) Y₀) := hU.comp (uniform_fibers_of_equiv (residue_pair_sub_mul_equiv P))
  have h_loc_17860 : siegel_uniformization_1 (fun ω => residue_shift P Ω (X'' ω) (Y₀ ω)) :=
    FiniteMeasureModels.uniformization_right (E := X'') (E' := fun ω => residue_shift P Ω (X'' ω) (Y₀ ω))
      (hU.comp (uniform_fibers_of_equiv (residue_pair_equiv_3 P Ω)))
  have hA : thi_100 (fun ω => (X'' ω).val < P * (Y₀ ω).val) ≤ (P : ℝ) * D / q := by
    refine le_trans (probability_le_card_div hU (fun c : ZMod q × ZMod D => c.1.val < P * c.2.val) (P * D * D) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.1.val < P * c.2.val).card
          ≤ (Finset.range (P * D) ×ˢ (Finset.univ : Finset (ZMod D))).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1.val, c.2))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, and_true, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_of_lt_of_le hc (Nat.mul_le_mul_left P (ZMod.val_lt _).le)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext (ZMod.val_injective _ h1) h2
        _ = P * D * D := by simp [Finset.card_product, ZMod.card]
    · rw [h_le_7266, div_le_div_iff₀ (mul_pos hqp h_loc_6066) hqp]; push_cast; nlinarith [hqp, h_loc_6066]
  have hB : thi_100 (fun ω => (Y₀ ω).val < residue_size P Ω (X'' ω)) ≤ (Ω : ℝ) / D := by
    refine le_trans (probability_le_card_div hU (fun c : ZMod q × ZMod D => c.2.val < residue_size P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.2.val < residue_size P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_trans hc (residue_size_lt P Ω h_lt_1045 c.1)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext h1 (ZMod.val_injective _ h2)
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [h_le_7266, div_le_div_iff₀ (mul_pos hqp h_loc_6066) h_loc_6066]; push_cast; nlinarith [hqp, h_loc_6066]
  have hC : thi_100 (fun ω => P * (residue_shift P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ≤ (P : ℝ) / Ω + (Ω : ℝ) / D := by
    refine le_trans (probability_le_card_div h_loc_17860 (fun c : ZMod D => P * c.val % Ω < P) (P * D / Ω + 1) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod D => P * c.val % Ω < P).card
          ≤ (Finset.range (P * D / Ω + 1)).card := by
            apply Finset.card_le_card_of_injOn (fun c => P * c.val / Ω)
            · intro c _
              simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
              exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left P (ZMod.val_lt c).le))
            · intro c hc c' hc' h
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc hc'
              have h' : P * c.val / Ω = P * c'.val / Ω := h
              have K := Nat.div_add_mod (P * c.val) Ω
              have K' := Nat.div_add_mod (P * c'.val) Ω
              rw [h'] at K
              apply ZMod.val_injective
              rcases lt_trichotomy c.val c'.val with hl | he | hg
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hl)
                rw [Nat.mul_succ] at this
                omega
              · exact he
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hg)
                rw [Nat.mul_succ] at this
                omega
        _ = P * D / Ω + 1 := Finset.card_range _
    · rw [ZMod.card, div_le_iff₀ h_loc_6066]
      have h1 : ((P * D / Ω : ℕ) : ℝ) ≤ (P : ℝ) * D / Ω := by
        have := Nat.cast_div_le (α := ℝ) (m := P * D) (n := Ω)
        push_cast at this
        exact this
      have h2 : ((P : ℝ) / Ω + Ω / D) * D = P * D / Ω + Ω := by
        rw [add_mul, div_mul_cancel₀ (Ω : ℝ) hD, div_mul_eq_mul_div]
      push_cast
      rw [h2]
      linarith
  have hE : thi_100 (fun ω => D ≤ (Y₀ ω).val + residue_size P Ω (combine_residues P (X'' ω) (Y₀ ω))) ≤ (Ω : ℝ) / D := by
    refine le_trans (probability_le_card_div hX (fun c : ZMod q × ZMod D => D ≤ c.2.val + residue_size P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => D ≤ c.2.val + residue_size P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, D - 1 - c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              have := residue_size_lt P Ω h_lt_1045 c.1
              omega
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              have hb := ZMod.val_lt c.2
              have hb' := ZMod.val_lt c'.2
              exact Prod.ext h1 (ZMod.val_injective _ (by omega))
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [h_le_7266, div_le_div_iff₀ (mul_pos hqp h_loc_6066) h_loc_6066]; push_cast; nlinarith [hqp, h_loc_6066]
  have hsub : ∀ ω, ¬ Num_100 P Ω (X'' ω) (Y₀ ω) →
      ((((X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < residue_size P Ω (X'' ω)) ∨
        P * (residue_shift P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ∨
        D ≤ (Y₀ ω).val + residue_size P Ω (combine_residues P (X'' ω) (Y₀ ω))) := by
    intro ω h
    simp only [Num_100, not_and_or, not_le, not_lt] at h
    tauto
  have h_loc_13516 := le_trans (frame_matrix_mul_apply_mono_1 hsub) (measure_or_le _ _)
  have h_loc_369 := measure_or_le (fun ω => (X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < residue_size P Ω (X'' ω))
    (fun ω => P * (residue_shift P Ω (X'' ω) (Y₀ ω)).val % Ω < P)
  have double_le_scaled_pow := measure_or_le (fun ω => (X'' ω).val < P * (Y₀ ω).val) (fun ω => (Y₀ ω).val < residue_size P Ω (X'' ω))
  have h0 : (0 : ℝ) ≤ (P : ℝ) * D / q := by positivity
  have h_loc_23187 : (0 : ℝ) ≤ (Ω : ℝ) / D := by positivity
  have h_loc_18645 : (0 : ℝ) ≤ (P : ℝ) / Ω := by positivity
  linarith

end ModularIntegration
end com_125
