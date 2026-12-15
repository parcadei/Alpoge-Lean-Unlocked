module

public import P.BilinearOperationBound_M90471
import P.RatioMultiplierMono_M07977

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FiniteFamily_1

variable {V : Val} {DifferentialGeneratingSystem : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

lemma iterated_finite_family_bound (H : weighted_norm_bound_descent x c c₂ C) (E : frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (complex_of_rooted_direction_system : c ≤ x)
    (h_arg_3446 : 1 ≤ c₂) {k w Λ R : ℕ} {p : FiniteCountingParameters} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) :
    ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.f670928) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w →
    c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    eta_100 (x ^ r * w) ≤ Λ → weighted_norm_bound DifferentialGeneratingSystem T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    weighted_norm_bound DifferentialGeneratingSystem T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p)
      (c₂ ^ r * U) N τ (x ^ r * w) := by
  have n0 : 0 < n := E.2.2.2.1
  have x1 : 1 ≤ x := c1.trans complex_of_rooted_direction_system
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    have constantZero_1 : weighted_norm_bound DifferentialGeneratingSystem T h i p U N τ w := by simpa using B
    refine weighted_norm_bound.mono constantZero_1 ?_ (flat_on_subinterval E.1 hi (by simp only [component_add]; omega)) (by simp) le_rfl le_rfl
      (by simp)
    simp only [FiniteCountingParameters.Le, component_add, cm_add, lower_sum_add, alpha_add, upper_sum_add]; omega
  | succ r ih =>
    intro i U N τ hi hi' hN hk hw hU hV hT wed_100 hR hΛ B
    have h_mem_432 := Nat.le_mul_of_pos_left w (Nat.one_le_pow r x x1)
    have h_loc_4242 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right x1 (Nat.le_succ r))
    have hlg := (ratio_multiplier_mono h_loc_4242).trans hΛ
    have nor_101 : 0 < c₂ ^ (r + 1) := Nat.one_le_pow _ _ h_arg_3446
    have h_le_389 : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ R := Eq.trans_le (by ring) hR
    have h_mem_2323 := (Nat.le_mul_of_pos_left _ x1).trans h_le_389
    have I := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (Eq.trans_le (by ring) hN)
      (by omega) (Eq.trans_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left U c1))
      (Eq.trans_le (by ring) hV) (hT.trans (Nat.le_mul_of_pos_left N h_arg_3446))
      (wed_100.trans ((Nat.le_mul_of_pos_left _ c1).trans_eq (by ring)))
      (Eq.trans_le (by ring) ((Nat.mul_le_mul_right _ complex_of_rooted_direction_system).trans h_le_389)) hlg
      (by convert B using 1 <;> ring)
    have J := H V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) _ N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left N nor_101).trans hN) hk
      ((Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.le_add_right _ _) 1)).trans (hw.trans h_mem_432))
      (hn.mul_left _) (hn'.trans h_mem_432) (hU.trans (Nat.le_mul_of_pos_left U nor_101))
      ((Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ c1))).trans hV)
      (hT.trans (Nat.le_mul_of_pos_right N (by omega))) (wed_100.trans (Nat.mul_le_mul_left _ h_mem_432))
      (le_of_eq (by ring)) I
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (C * K) h_mem_2323) hlg
    have := Nat.mul_le_mul_left x h_mem_2323
    refine weighted_norm_bound.mono J ?_ (flat_on_subinterval E.1 hi (by simp only [component_add]; omega)) le_rfl le_rfl le_rfl
      (le_of_eq (by ring))
    simp only [FiniteCountingParameters.Le, component_add, cm_add, lower_sum_add, alpha_add, upper_sum_add, counting_parameters_1, add_one_mul]; omega

def curve_point_bound_of_auxiliary_bounds (C : ℕ) : ℕ := 5 * C + 60

lemma auxiliary_lie_span_bound {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧
      4 * k + r * C + w + 2 * (2 * k) + 3 ≤ curve_point_bound_of_auxiliary_bounds C * k := by
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_⟩
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  unfold curve_point_bound_of_auxiliary_bounds
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [(C * k).zero_le]

lemma counting_bound_of_dvd (H : weighted_norm_bound_descent x c c₂ C) (E : frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (complex_of_rooted_direction_system : c ≤ x)
    (xC : x ≤ C)
    (h_arg_3446 : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : FiniteCountingParameters} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ curve_point_bound_of_auxiliary_bounds C * k)
    (hi : i₀ ≤ i) (hi' : i + (3 * r + p.f670928) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k))
    (hU : 2 ^ (T / 2 + C) ≤ U) (h_le_5949 : T ≤ N)
    (wed_100 : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (curve_point_bound_of_auxiliary_bounds C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : eta_100 (x ^ r * w) ≤ Λ)
    (B : finite_size_condition_1 DifferentialGeneratingSystem T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (curve_point_bound_of_auxiliary_bounds C * k)) :
    weighted_norm_bound DifferentialGeneratingSystem T h i (p + bilinear_operation_bound K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have wei_121 : 0 < w := by have := E.2.2.2.1; omega
  have h_loc_11639 : 0 < Λ := (one_le_ratio_multiplier _).trans hΛ
  have vector_submodule_of_matrix := weighted_norm_bound.mono (q := p + ⟨0, R, R + R, 0, 0⟩) (finite_size_condition_1.exists_simple_lie_algebra_realization (k := 2 * k) B le_rfl hw')
    (by simp only [FiniteCountingParameters.Le, component_add, cm_add, lower_sum_add, alpha_add, upper_sum_add]; omega)
    (flat_on_subinterval E.1 (by omega) (by simp only [component_add]; omega)) le_rfl hN le_rfl le_rfl
  have hV := (Nat.mul_le_mul_right (c₂ ^ r * U * N) (Nat.pow_le_pow_left complex_of_rooted_direction_system r)).trans
    ((Nat.le_mul_of_pos_right _ wei_121).trans (Eq.trans_le (by ring) hR))
  have I := iterated_finite_family_bound H E c1 complex_of_rooted_direction_system h_arg_3446 (k := 2 * k) hn hn' r i U N (4 * k) hi (by simp only [component_add]; omega)
    hN (by omega) hw hU ((Nat.mul_le_mul_left C hV).trans hT) h_le_5949 wed_100 hR hΛ vector_submodule_of_matrix
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos E.2.2.2.2.2.1 h_loc_11639)
  have := Nat.le_mul_of_pos_left R h_loc_11639
  have := Nat.mul_le_mul_left r (Nat.mul_le_mul_right R (xC.trans (Nat.le_mul_of_pos_right C h_loc_11639)))
  have : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * Λ * R) := by ring
  have : (r * C + 2) * Λ * R = r * (C * Λ * R) + 2 * (Λ * R) := by ring
  refine weighted_norm_bound.mono I ?_ (flat_on_subinterval E.1 hi (by simp only [component_add, bilinear_operation_bound]; omega)) le_rfl le_rfl le_rfl
    le_rfl
  simp only [FiniteCountingParameters.Le, component_add, cm_add, lower_sum_add, alpha_add, upper_sum_add, bilinear_operation_bound]; omega

lemma wronskian_counting_estimate (H : WronskianValuationBounds x C C') (E : frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ}
    (hi : i₀ ≤ i) (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (is_compatible_lie_extension : 0 < N)
    (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (wed_100 : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : eta_100 (x ^ l * w) ≤ Λ) :
    weighted_norm_bound DifferentialGeneratingSystem T h i (bilinear_operation_bound K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  have prime_measure_bound_condition_1 : 10 ^ 8 ≤ T := E.2.2.1
  have h_loc_15795 := Nat.le_pow_clog one_lt_two N
  have h_loc_21313 := DifferentialGenerators_1.pow_clog_double_succ_le is_compatible_lie_extension
  have prime_measure_eq_4 := (Nat.clog_le_iff_le_pow one_lt_two).2 hN
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (Nat.clog 2 N) + 1 := ⟨_, rfl⟩
  have := Nat.log_mul_base (n := T * 2) one_lt_two (by omega)
  have := Nat.log_mul_base (n := T) one_lt_two (by omega)
  have := Nat.log_mono_right (b := 2) (by omega : Nat.clog 2 N ≤ T * 2 * 2)
  obtain ⟨d, rfl⟩ : ∃ d, l = L + d := ⟨l - L, by omega⟩
  have hX : x ^ (L + d) * w = x ^ L * (x ^ d * w) := by ring
  have polynomial_span_condition_holds := (Nat.mul_le_mul_right (x ^ (L + d) * w) (Nat.mul_le_mul_left W h_loc_21313)).trans
    (Eq.trans_le (by ring) (Nat.mul_le_mul_left 2 hR))
  have J := H V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i W N _ τ (x ^ d * w) L
    (W * 2 ^ Nat.clog 2 N * (x ^ (L + d) * w)) hi (by omega) hL h_loc_15795
    ((Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (by omega) 5)).trans
      (hw.trans (Nat.le_mul_of_pos_left w (Nat.one_le_pow d x x1))))
    (hn.mul_left _) (le_of_eq (by rw [hX])) (by rw [hX]; gcongr) (wed_100.trans (by gcongr))
    ((Nat.mul_le_mul_left C' polynomial_span_condition_holds).trans hT)
  rw [← hX] at J
  have h_loc_11639 : 0 < Λ := (one_le_ratio_multiplier _).trans hΛ
  have :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C' * K) (Nat.le_add_right L d)) polynomial_span_condition_holds) hΛ
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left C' (Nat.le_add_right L d)) polynomial_span_condition_holds).trans
    (Nat.le_mul_of_pos_right _ h_loc_11639)
  have : C' * K * (L + d) * (2 * R) * Λ = K * (2 * C' * (L + d) * Λ * R) := by ring
  have : C' * (L + d) * (2 * R) * Λ = 2 * C' * (L + d) * Λ * R := by ring
  refine weighted_norm_bound.mono J ?_ (flat_on_subinterval E.1 hi (by simp only [bilinear_operation_bound]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [FiniteCountingParameters.Le, counting_parameters, bilinear_operation_bound]; omega

end FiniteFamily_1
end
end Ari_102.PolynomialEliminationData
