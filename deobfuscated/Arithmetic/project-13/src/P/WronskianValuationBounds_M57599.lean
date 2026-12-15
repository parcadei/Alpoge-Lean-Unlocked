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
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  refine ⟨(8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : (8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48 = C'
  intro V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW wed_100 hv₀ hT
  obtain ⟨hF, -, adjoint_relation_of_local_coordinates, -, -, K0, -⟩ := id E
  have hx : 64 * c ≤ x :=
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h1 7))
      _ ≤ x := by rwa [← pow_succ]
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  rw [← hS] at hw
  have log_terms_le_fractional_powers : ∀ a ≤ C', a * S ≤ w := fun a ha => (Nat.mul_le_mul ha (Nat.le_self_pow (by norm_num) S)).trans hw
  have coordinate_sublattice_2 : C ≤ C * S := Nat.le_mul_of_pos_right _ (by omega)
  have tags : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w :=
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left (by rw [add_mul, mul_assoc]; omega) 5
      _ ≤ C' * S ^ 5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw
  have addr : C * (k + 2 * C + 5 + 6) ≤ w :=
    calc _ ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega)
      _ ≤ w := by rw [← mul_assoc]; exact log_terms_le_fractional_powers _ (by omega)
  have many : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) wed_100
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = K * v * eta_100 (x ^ L * w) := ⟨_, rfl⟩
  have valuation_bound_of_total_degree : v ≤ y := hy ▸ (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (DifferentialGenerators_1.ratio_multiplier_pos _))
  have all := DifferentialGenerators_1.finite_scale_estimate (M := A * y) H E hx (by omega) (by omega) ((Nat.le_self_pow two_ne_zero c₂).trans h3)
    ((Nat.mul_le_mul_right _ (by omega)).trans hv₀) ((Nat.mul_le_mul_right _ (by omega)).trans hT)
    (B := k + 2 * C + 5) (by omega) (Nat.le_add_left _ τ) tags addr hn
    ((Nat.mul_le_mul_left _ (by omega)).trans (log_terms_le_fractional_powers 48 (by omega))) many
    (hy ▸ Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) valuation_bound_of_total_degree) L i W N k τ hi hi' hN
    (by have := Nat.lt_pow_succ_log_self one_lt_two k; rw [hL]; omega) (by omega) (by omega) le_rfl hW
  have submodule_dimension_bound_of_span : (L + 1) * (A * y) ≤ C' * K * L * v * eta_100 (x ^ L * w) :=
    calc (L + 1) * (A * y) ≤ 2 * L * (A * y) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * A * (L * y) := by ring
      _ ≤ C' * (L * y) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hy]; ring
  exact DifferentialGenerators_1.weighted_norm_bound_of_flat all ⟨le_rfl, submodule_dimension_bound_of_span, submodule_dimension_bound_of_span, le_rfl, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))⟩
    (hF.fg_adjoin_and_is_transcendence_basis hi (by omega) hi')

def finite_configuration_counting_bound (x C C' : ℕ) : Prop := ∀ (V : Val) (DifferentialGeneratingSystem : Frame) (T h i₀ i₁ v₀ K n : ℕ), frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    fin_108 DifferentialGeneratingSystem T h i (counting_parameters C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem exists_bound_of_wronskian {x C C' : ℕ} (h1 : 2 ≤ x) (H : WronskianValuationBounds x C C') : ∃ C'', finite_configuration_counting_bound x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hC'' : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = C''
  intro V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hN wed_100 hv₀ hT
  obtain ⟨hF, -, adjoint_relation_of_local_coordinates, n0, coordinate_not_mem, K0, -⟩ := id E
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ e ≤ C'', (τ + T) ^ e ≤ u := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hu
  have u0 : 0 < u := exists_uniform_valuation_bound_of_is_algebraic 0 (by omega)
  have NilpotentPeriodMap : v / u * u ≤ v := Nat.div_mul_le_self v u
  have padic_matrix_condition : v / u ≤ v := Nat.div_le_self v u
  have small : ∀ a ≤ C'', a * v ≤ 2 ^ T := fun a ha => (Nat.mul_le_mul_right _ ha).trans hT
  have exi_138 : ∀ e ≤ 3 * T / 4 + C'', 2 ^ e * u ≤ v := fun e he =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans wed_100
  obtain ⟨W, k, hk, hW, red⟩ := DifferentialGenerators_1.exi_116 (V := V) (DifferentialGeneratingSystem := DifferentialGeneratingSystem) (h := h) (i := i) adjoint_relation_of_local_coordinates
    ((Nat.le_div_iff_mul_le u0).2 hN) ((Nat.le_div_iff_mul_le u0).2 (exi_138 _ (by omega)))
    (by have := small 16 (by omega); omega) (exists_uniform_valuation_bound_of_is_algebraic 12 (by omega)) NilpotentPeriodMap (by have := small 1 (by omega); omega)
  have hL' : Nat.log 2 k + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := DifferentialGenerators_1.exists_scaled_multiple (x := x) (C := C') (u := u) (by omega) (by omega) n0 coordinate_not_mem (hL ▸ hL')
    ((Nat.pow_le_pow_left (Nat.le_add_left T τ) _).trans (exists_uniform_valuation_bound_of_is_algebraic _ (by omega)))
  generalize hl : Nat.log 2 k + 1 = l at hL' twm_100 analytic_tensor_entry
  have inner := H V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl.symm le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans invariant_period_coefficient) tez_100
    (calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hW analytic_tensor_entry
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := by omega)
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ k * (2 * u) := Nat.mul_le_mul_left _ analytic_tensor_entry
      _ = 2 ^ (T / 2 + C' + k + 1) * u := by ring
      _ ≤ v := exi_138 _ (by omega)
      _ ≤ 49152 * v := by omega)
    (((Nat.mul_le_mul_right _ (by omega)).trans hv₀).trans (by omega))
    (by rw [← mul_assoc]; exact small _ (by omega))
  have out := red _ (hF.fg_adjoin_and_is_transcendence_basis hi (by omega) (show i + 3 * l ≤ i₁ by omega)) (DifferentialGenerators_1.weighted_norm_bound_transfer inner le_rfl le_rfl le_rfl twm_100)
  have valuation_bound_of_total_degree : v ≤ K * L * v * eta_100 u :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos K0 (by omega))).trans (Nat.le_mul_of_pos_right _ (DifferentialGenerators_1.ratio_multiplier_pos u))
  have submodule_dimension_bound_of_span : C' * K * l * (49152 * v) * eta_100 (x ^ l * w) + 10 ^ 19 * v ≤ C'' * K * L * v * eta_100 u + 0 :=
    calc C' * K * l * (49152 * v) * eta_100 (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * eta_100 u) + 10 ^ 19 * (K * L * v * eta_100 u) := by
          gcongr; exact (DifferentialGenerators_1.ratio_multiplier_mono analytic_tensor_entry).trans (DifferentialGenerators_1.rank_double_le_eight_mul u)
      _ = (393216 * C' + 10 ^ 19) * (K * L * v * eta_100 u) := by ring
      _ ≤ C'' * (K * L * v * eta_100 u) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine DifferentialGenerators_1.even_power_bound out ⟨?_, submodule_dimension_bound_of_span, submodule_dimension_bound_of_span, le_rfl, ?_⟩ (hF.fg_adjoin_and_is_transcendence_basis hi (by omega) hi')
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  · calc C' * l * (49152 * v) + 0 = 49152 * C' * l * v := by ring
      _ ≤ C'' * L * v := by gcongr; omega

end
end Ari_102.PolynomialEliminationData
