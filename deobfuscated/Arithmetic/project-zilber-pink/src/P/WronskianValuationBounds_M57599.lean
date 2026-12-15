module
public import P.ExistsLocalSectionRefinement_M33897
public import P.ExistsBoundedColumnMap_M32845
import P.HomCongruenceOfTraceNondegenerate_M60497
import P.ExistsBoundedDyadicScale_M92213

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def counting_parameters (C K L v u : ℕ) : FiniteCountingParameters :=
  ⟨3 * L, C * K * L * v * eta_100 u, C * K * L * v * eta_100 u, 0, C * L * v⟩

def WronskianValuationBounds (x C C' : ℕ) : Prop := ∀ (V : Val) (DifferentialGeneratingSystem : Frame) (T h i₀ i₁ v₀ K n : ℕ), frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → weighted_norm_bound DifferentialGeneratingSystem T h i (counting_parameters C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem wronskian_bounds_of_group_data {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : weighted_norm_bound_descent x c c₂ C) :
    ∃ C', WronskianValuationBounds x C C' := by
  have hc0 : 0 < c := by omega
  have hx : 64 * c ≤ x := by
    have h_le_83 : 64 ≤ c ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 7)
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ h_le_83
      _ = c ^ 8 := by ring
      _ ≤ x := h2
  have hC : c₂ ≤ 2 ^ C := le_trans (Nat.le_self_pow (by norm_num) _) h3
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (8 * C + 28) ^ 5 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * (2 * C + 12) := ⟨_, rfl⟩
  refine ⟨P + Q + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : P + Q + 2 * A + 3 * C + 48 = C'
  intro V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW wed_100 hv₀ hT
  have h_loc_20097 : 10 ^ 8 ≤ T := E.2.2.1
  have hK : 0 < K := E.2.2.2.2.2.1
  have coefficient_norm_4 : 1 ≤ L := by omega
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by omega
  have hw' : C' * S ^ 5 ≤ w := by rw [hS]; exact hw
  have h_loc_10887 : C' * S ≤ w := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)) hw'
  have hxC : x ≤ C' := by omega
  have h_le_1510 : x * v₀ ≤ v := le_trans (Nat.mul_le_mul_right _ hxC) hv₀
  have hT' : C * v ≤ 2 ^ T := le_trans (Nat.mul_le_mul_right _ (by omega)) hT
  have h_loc_17074 : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w := by
    have e1 : τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4 ≤ (8 * C + 28) * S := by
      have a1 : 8 * C ≤ 8 * C * S := Nat.le_mul_of_pos_right _ hS1
      have a2 : (8 * C + 28) * S = 8 * C * S + 28 * S := by ring
      omega
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left e1 5
      _ = P * S ^ 5 := by rw [hP, mul_pow]
      _ ≤ C' * S ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw'
  have h_mem_1474 : C * (k + 2 * C + 5 + 6) ≤ w := by
    have e1 : k + 2 * C + 11 ≤ (2 * C + 12) * S := by
      have a1 : 2 * C ≤ 2 * C * S := Nat.le_mul_of_pos_right _ hS1
      have a2 : (2 * C + 12) * S = 2 * C * S + 12 * S := by ring
      omega
    calc C * (k + 2 * C + 5 + 6) ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by omega)
      _ = Q * S := by rw [hQ, mul_assoc]
      _ ≤ C' * S := Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := h_loc_10887
  have h_le_2026 : 48 * T ≤ w :=
    le_trans (Nat.mul_le_mul (by omega : 48 ≤ C') (by omega : T ≤ S)) h_loc_10887
  have h_loc_21411 : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    calc 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) = 2 ^ (T / 2 + (3 * C + 5)) * 2 ^ k * (x ^ L * w) := by
          rw [← pow_add, ← pow_add]; congr 2; omega
      _ ≤ 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) := by gcongr; omega
      _ ≤ v := wed_100
  have hy : v ≤ K * v * eta_100 (x ^ L * w) := by
    rw [mul_comm K, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hK (DifferentialGenerators_1.ratio_multiplier_pos _))
  have hM : (C + 5 * 10 ^ 15) * (K * v * eta_100 (x ^ L * w)) ≤ A * (K * v * eta_100 (x ^ L * w)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ A * (K * v * eta_100 (x ^ L * w)) :=
    Nat.mul_le_mul (by omega) hy
  have hk : k < 2 ^ L := hL ▸ Nat.lt_pow_succ_log_self (by norm_num) k
  have scaled_corrections_mem_valuation_subring := DifferentialGenerators_1.finite_scale_estimate H E hx hc0 (by omega) hC h_le_1510 hT' (B := k + 2 * C + 5) (R := τ + 2 * (k + 2 * C + 5))
    (by omega) (by omega) h_loc_17074 h_mem_1474 hn h_le_2026 h_loc_21411 hM hM' L i W N k τ hi hi' hN (by omega) (by omega) (by omega) le_rfl hW
  have commute_adjoin_of_commute_pow : (L + 1) * (A * (K * v * eta_100 (x ^ L * w))) ≤ C' * K * L * v * eta_100 (x ^ L * w) := by
    calc (L + 1) * (A * (K * v * eta_100 (x ^ L * w))) ≤ (2 * L) * (A * (K * v * eta_100 (x ^ L * w))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (L * (2 * A)) * (K * v * eta_100 (x ^ L * w)) := by ring
      _ ≤ (L * C') * (K * v * eta_100 (x ^ L * w)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = C' * K * L * v * eta_100 (x ^ L * w) := by ring
  refine DifferentialGenerators_1.weighted_norm_bound_of_flat scaled_corrections_mem_valuation_subring ⟨le_rfl, commute_adjoin_of_commute_pow, commute_adjoin_of_commute_pow, le_rfl, ?_⟩ (E.1.fg_adjoin_and_is_transcendence_basis hi (by omega) hi')
  show 12 * L * v ≤ C' * L * v
  gcongr; omega

def finite_configuration_counting_bound (x C C' : ℕ) : Prop := ∀ (V : Val) (DifferentialGeneratingSystem : Frame) (T h i₀ i₁ v₀ K n : ℕ), frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    fin_108 DifferentialGeneratingSystem T h i (counting_parameters C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem exists_bound_of_wronskian {x C C' : ℕ} (h1 : 2 ≤ x) (H : WronskianValuationBounds x C C') : ∃ C'', finite_configuration_counting_bound x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hD : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = D
  intro V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu h_le_634 wed_100 hv₀ hT
  have h_loc_20097 : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have h_le_4595 : n ≤ T := E.2.2.2.2.1
  have hK : 0 < K := E.2.2.2.2.2.1
  have coefficient_norm_4 : 1 ≤ L := by omega
  have pol_110 : 1 ≤ τ + T := by omega
  have pu : ∀ e, e ≤ D → (τ + T) ^ e ≤ u := fun e he => le_trans (Nat.pow_le_pow_right pol_110 he) hu
  have complex_coordinate_components : ∀ a, a ≤ D → a * v ≤ 2 ^ T := fun a ha => le_trans (Nat.mul_le_mul_right _ ha) hT
  have p2 : ∀ e, e ≤ 3 * T / 4 + D → 2 ^ e * u ≤ v := fun e he =>
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) he)) wed_100
  have hu0 : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < τ + T) 0) (pu 0 (Nat.zero_le _))
  have h_le_3876 : v / u * u ≤ v := Nat.div_mul_le_self v u
  have hNN' : N ≤ v / u := (Nat.le_div_iff_mul_le hu0).2 h_le_634
  have h_le_5706 : 2 ^ (T / 2 + 1) ≤ v / u := (Nat.le_div_iff_mul_le hu0).2 (p2 _ (by omega))
  have h_lt_382 : 16 * (v / u) ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) (complex_coordinate_components 16 (by omega))
  have polynomial_span_condition_holds : v ≤ 2 ^ T := by simpa using complex_coordinate_components 1 (by omega)
  obtain ⟨W, k, hk, h_le_2487, hX⟩ := DifferentialGenerators_1.exi_116 h_loc_20097 hNN' h_le_5706 h_lt_382 (pu 12 (by omega)) h_le_3876 polynomial_span_condition_holds
  have h_mem_1543 : k ≤ T := by omega
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 k + 1 := ⟨_, rfl⟩
  have h_loc_18130 : l ≤ L := by rw [hl, hL]; exact Nat.succ_le_succ (Nat.log_mono_right h_mem_1543)
  have level_ne_one : 1 ≤ l := by omega
  have h_loc_23 : T ^ (2 * x + C' + 10) ≤ u :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (pu _ (by omega))
  obtain ⟨w, hn, huw, hwu, hw⟩ := DifferentialGenerators_1.exists_scaled_multiple (T := T) (by omega) (by omega) n0 h_le_4595 (hl ▸ hL ▸ h_loc_18130) h_loc_23
  rw [← hl] at huw hwu
  have h_le_2916 : C' * (k + k + T) ^ 5 ≤ w :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)) hw
  have h_loc_3366 : W * 2 ^ k * (x ^ l * w) ≤ 49152 * v :=
    calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul h_le_2487 hwu
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := Nat.mul_le_mul_left _ h_le_3876
  have h_loc_23247 : 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 49152 * v :=
    calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ (T / 4 + 4) * (2 * u) := by
          gcongr
      _ = 2 ^ (T / 2 + C' + (T / 4 + 4) + 1) * u := by simp only [pow_succ, pow_add]; ring
      _ ≤ v := p2 _ (by omega)
      _ ≤ 49152 * v := Nat.le_mul_of_pos_left _ (by norm_num)
  have h_le_1510 : C' * v₀ ≤ 49152 * v :=
    le_trans (le_trans (Nat.mul_le_mul_right _ (by omega : C' ≤ D)) hv₀) (Nat.le_mul_of_pos_left _ (by norm_num))
  have h_lt_1271 : C' * (49152 * v) ≤ 2 ^ T := by rw [← mul_assoc]; exact complex_coordinate_components _ (by omega)
  have scaled_corrections_mem_valuation_subring := H V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl le_rfl h_le_2916 hn h_loc_3366 h_loc_23247 h_le_1510 h_lt_1271
  have exists_minor_with_bounded_coordinates_1 := hX _ (E.1.fg_adjoin_and_is_transcendence_basis hi (by omega) (by omega : i + 3 * l ≤ i₁)) (DifferentialGenerators_1.weighted_norm_bound_transfer scaled_corrections_mem_valuation_subring le_rfl le_rfl le_rfl huw)
  refine DifferentialGenerators_1.even_power_bound exists_minor_with_bounded_coordinates_1 ⟨?_, ?_, ?_, ?_, ?_⟩ (E.1.fg_adjoin_and_is_transcendence_basis hi (by omega) (by omega : i + 3 * L ≤ i₁))
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  rotate_left 2
  · show 0 + v / u * (τ + T) ^ 11 ≤ 0 + v / u * (τ + T) ^ 11
    exact le_rfl
  · show C' * l * (49152 * v) + 0 ≤ D * L * v + 0
    calc C' * l * (49152 * v) + 0 = (49152 * C' * v) * l := by ring
      _ ≤ (49152 * C' * v) * L := Nat.mul_le_mul_left _ h_loc_18130
      _ = (49152 * C') * L * v := by ring
      _ ≤ D * L * v + 0 := by rw [add_zero]; gcongr; omega
  all_goals
    show C' * K * l * (49152 * v) * eta_100 (x ^ l * w) + 10 ^ 19 * v ≤ D * K * L * v * eta_100 u + 0
    have hg : eta_100 (x ^ l * w) ≤ 8 * eta_100 u :=
      le_trans (DifferentialGenerators_1.ratio_multiplier_mono hwu) (DifferentialGenerators_1.rank_double_le_eight_mul u)
    have hpos : 0 < K * L * eta_100 u := Nat.mul_pos (Nat.mul_pos hK coefficient_norm_4) (DifferentialGenerators_1.ratio_multiplier_pos u)
    calc C' * K * l * (49152 * v) * eta_100 (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * eta_100 u) + 10 ^ 19 * v * (K * L * eta_100 u) :=
          add_le_add (by gcongr) (Nat.le_mul_of_pos_right _ hpos)
      _ = (393216 * C' + 10 ^ 19) * K * L * v * eta_100 u := by ring
      _ ≤ D * K * L * v * eta_100 u + 0 := by rw [add_zero]; gcongr; omega

end
end Ari_102.PolynomialEliminationData
