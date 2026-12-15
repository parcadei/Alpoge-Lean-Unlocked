module

public import P.FlatUltrafilterModel_M04735
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
namespace ModularIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def residue_size (a : ZMod q) : ℕ := a.val % Ω / P

def combine_residues (a : ZMod q) (b : ZMod D) : ZMod q := a - ((P * b.val : ℕ) : ZMod q)

def residue_shift (a : ZMod q) (b : ZMod D) : ZMod D := b - ((residue_size P Ω a : ℕ) : ZMod D)

def one_le_valuation_of_integral_ratios (a : ZMod q) (b : ZMod D) : ℕ := P * (residue_shift P Ω a b).val / Ω

def residue_shift_1 (a : ZMod q) (b : ZMod D) : ZMod D := b + ((residue_size P Ω (combine_residues P a b) : ℕ) : ZMod D)

def Num_100 (a : ZMod q) (b : ZMod D) : Prop :=
  P * b.val ≤ a.val ∧ residue_size P Ω a ≤ b.val ∧ P ≤ P * (residue_shift P Ω a b).val % Ω ∧
    b.val + residue_size P Ω (combine_residues P a b) < D

def exists_local_pairing_coordinates (c : ZMod q × ℕ) : ZMod P × ℕ × ZMod D :=
  ((c.1.val : ZMod P), c.1.val / Ω - 1 - c.2,
    (((c.1.val - (c.1.val / Ω - 1 - c.2) * Ω) / P : ℕ) : ZMod D))

def adjoin_generator_comparison (c : ZMod P × ℕ × ZMod D) : ℕ :=
  c.2.1 * Ω + (c.1 - ((c.2.1 * Ω : ℕ) : ZMod P)).val + P * c.2.2.val

def derivative_of_vanishing_curve (c : ZMod P × ℕ × ZMod D) : ZMod q × ℕ :=
  ((adjoin_generator_comparison P Ω c : ZMod q), adjoin_generator_comparison P Ω c / Ω - 1 - c.2.1)

theorem div_sub_mul_with_borrow {n y : ℕ} (hP : 0 < P) (h_mem_2487 : 0 < Ω) (ha : P * y ≤ n) (hb : n % Ω / P ≤ y)
    (hd : P ≤ P * (y - n % Ω / P) % Ω) :
    (n - P * y) / Ω = n / Ω - 1 - P * (y - n % Ω / P) / Ω ∧ P * (y - n % Ω / P) / Ω + 1 ≤ n / Ω := by
  have constraint_indicator_product := Nat.div_add_mod n Ω
  have joint_observable_filtration := Nat.div_add_mod (n % Ω) P
  have binary_cubic_value_1 : n % Ω % P < P := Nat.mod_lt _ hP
  have analytic_polynomial_hypothesis_1 := Nat.div_add_mod (P * (y - n % Ω / P)) Ω
  have analytic_mv_polynomial_condition_2 : P * (y - n % Ω / P) % Ω < Ω := Nat.mod_lt _ h_mem_2487
  have IntegralPolynomial_2 : P * (y - n % Ω / P) + P * (n % Ω / P) = P * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have hCA : Ω * (P * (y - n % Ω / P) / Ω) < Ω * (n / Ω) := by omega
  have h_loc_16647 := Nat.lt_of_mul_lt_mul_left hCA
  refine ⟨?_, by omega⟩
  obtain ⟨V, hV⟩ : ∃ V, V = n / Ω - 1 - P * (y - n % Ω / P) / Ω := ⟨_, rfl⟩
  have hA : n / Ω = V + P * (y - n % Ω / P) / Ω + 1 := by omega
  have h_mem_2351 : Ω * (n / Ω) = Ω * V + Ω * (P * (y - n % Ω / P) / Ω) + Ω := by rw [hA]; ring
  rw [← hV]
  have h1 : (n - P * y - Ω * V) + Ω * V = n - P * y := by omega
  have h2 : n - P * y - Ω * V < Ω := by omega
  exact ((Nat.div_mod_unique h_mem_2487).2 ⟨h1, h2⟩).1

theorem combine_residues_decomposition [NeZero q] [NeZero D] (hP : 0 < P) (h_mem_2487 : 0 < Ω) {a : ZMod q} {b : ZMod D}
    (h : Num_100 P Ω a b) :
    exists_local_pairing_coordinates P Ω (a, one_le_valuation_of_integral_ratios P Ω a b) = (((combine_residues P a b).val : ZMod P), (combine_residues P a b).val / Ω, residue_shift_1 P Ω a b) ∧
      derivative_of_vanishing_curve P Ω (((combine_residues P a b).val : ZMod P), (combine_residues P a b).val / Ω, residue_shift_1 P Ω a b) = (a, one_le_valuation_of_integral_ratios P Ω a b) := by
  obtain ⟨ha, hb, hd, hc⟩ := h
  have hb' : a.val % Ω / P ≤ b.val := hb
  have hx : (combine_residues P a b).val = a.val - P * b.val := by
    have h1 : combine_residues P a b = ((a.val - P * b.val : ℕ) : ZMod q) := by
      unfold combine_residues
      rw [Nat.cast_sub ha, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
  have field_condition_of_dehomogenization_1 : (residue_shift P Ω a b).val = b.val - a.val % Ω / P := by
    have h1 : residue_shift P Ω a b = ((b.val - a.val % Ω / P : ℕ) : ZMod D) := by
      unfold residue_shift residue_size
      rw [Nat.cast_sub hb', ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b))]
  have hs : residue_size P Ω (combine_residues P a b) = (a.val - P * b.val) % Ω / P := by
    unfold residue_size
    rw [hx]
  have hny : (residue_shift_1 P Ω a b).val = b.val + (a.val - P * b.val) % Ω / P := by
    have hc' : b.val + (a.val - P * b.val) % Ω / P < D := by rw [← hs]; exact hc
    have h1 : residue_shift_1 P Ω a b = ((b.val + (a.val - P * b.val) % Ω / P : ℕ) : ZMod D) := by
      unfold residue_shift_1
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hc']
  have hcell : one_le_valuation_of_integral_ratios P Ω a b = P * (b.val - a.val % Ω / P) / Ω := by
    unfold one_le_valuation_of_integral_ratios
    rw [field_condition_of_dehomogenization_1]
  have hd' : P ≤ P * (b.val - a.val % Ω / P) % Ω := by rw [← field_condition_of_dehomogenization_1]; exact hd
  obtain ⟨hV, hCA⟩ := div_sub_mul_with_borrow P Ω hP h_mem_2487 ha hb' hd'
  rw [hcell]
  rw [hx]
  generalize hxv : a.val - P * b.val = definable_exists_coordinates at hV hny hs
  have dominates_ackermann : a.val = definable_exists_coordinates + P * b.val := by omega
  have intermediate_field_analyticity_2 := Nat.div_add_mod definable_exists_coordinates Ω
  have EffectiveFiberHypotheses := Nat.div_add_mod (definable_exists_coordinates % Ω) P
  have continuous_derivative_condition_5 : definable_exists_coordinates % Ω % P < P := Nat.mod_lt _ hP
  generalize hC : P * (b.val - a.val % Ω / P) / Ω = C at hV hCA
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((a.val : ℕ) : ZMod P) = ((definable_exists_coordinates : ℕ) : ZMod P)
      rw [dominates_ackermann, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · show a.val / Ω - 1 - C = definable_exists_coordinates / Ω
      exact hV.symm
    · show (((a.val - (a.val / Ω - 1 - C) * Ω) / P : ℕ) : ZMod D) = residue_shift_1 P Ω a b
      have residue_pair_add_size_equiv : a.val - definable_exists_coordinates / Ω * Ω = definable_exists_coordinates % Ω % P + P * (definable_exists_coordinates % Ω / P + b.val) := by
        have hmul : P * (definable_exists_coordinates % Ω / P + b.val) = P * (definable_exists_coordinates % Ω / P) + P * b.val := Nat.mul_add _ _ _
        have hcomm : definable_exists_coordinates / Ω * Ω = Ω * (definable_exists_coordinates / Ω) := Nat.mul_comm _ _
        omega
      rw [← hV, residue_pair_add_size_equiv, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt continuous_derivative_condition_5, Nat.zero_add]
      unfold residue_shift_1
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  · have hsub : definable_exists_coordinates - definable_exists_coordinates / Ω * Ω = definable_exists_coordinates % Ω := by
      have hcomm : definable_exists_coordinates / Ω * Ω = Ω * (definable_exists_coordinates / Ω) := Nat.mul_comm _ _
      omega
    have hle : definable_exists_coordinates / Ω * Ω ≤ definable_exists_coordinates := Nat.div_mul_le_self definable_exists_coordinates Ω
    have hw : (((definable_exists_coordinates : ℕ) : ZMod P) - ((definable_exists_coordinates / Ω * Ω : ℕ) : ZMod P)).val = definable_exists_coordinates % Ω % P := by
      rw [← Nat.cast_sub hle, hsub, ZMod.val_natCast]
    have hlo_120 : adjoin_generator_comparison P Ω (((definable_exists_coordinates : ℕ) : ZMod P), definable_exists_coordinates / Ω, residue_shift_1 P Ω a b) = a.val := by
      unfold adjoin_generator_comparison
      simp only
      rw [hw, hny]
      have hmul : P * (b.val + definable_exists_coordinates % Ω / P) = P * b.val + P * (definable_exists_coordinates % Ω / P) := Nat.mul_add _ _ _
      have hcomm : definable_exists_coordinates / Ω * Ω = Ω * (definable_exists_coordinates / Ω) := Nat.mul_comm _ _
      omega
    unfold derivative_of_vanishing_curve
    rw [hlo_120, ZMod.natCast_zmod_val]
    refine Prod.ext rfl ?_
    show a.val / Ω - 1 - definable_exists_coordinates / Ω = C
    omega

theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun ω hω => h ω hω)

theorem measure_or_le (A B : characteristic_locus → Prop) : thi_100 (fun ω => A ω ∨ B ω) ≤ thi_100 A + thi_100 B := by
  unfold thi_100
  rw [Set.setOf_or]
  exact measureReal_union_le _ _

theorem probability_le_card_div {Γ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (p : Γ → Prop) (N : ℕ)
    (h : ∀ [DecidablePred p], (Finset.univ.filter p).card ≤ N) :
    thi_100 (fun ω => p (E ω)) ≤ (N : ℝ) / Fintype.card Γ := by
  classical
  rw [FiniteMeasureModels.uniform_event_pullback_eq hE p]
  unfold complex_function_condition_2.thi_100
  gcongr
  exact_mod_cast (@h _)

end ModularIntegration
end com_125
