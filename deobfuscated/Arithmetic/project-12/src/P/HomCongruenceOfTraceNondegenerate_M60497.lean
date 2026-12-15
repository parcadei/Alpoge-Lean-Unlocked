module

public import P.ExistsLocalSectionRefinement_M33897
public import P.RatioMultiplierMono_M07977

@[expose] public section

namespace Ari_102.PolynomialEliminationData.DifferentialGenerators_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
noncomputable section

lemma exists_intermediate_dyadic_weights {x c c₂ C η k W G w v : ℕ} (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂) (hC : c₂ ≤ 2 ^ C)
    (hG : c₂ ≤ G) (hw : 0 < w) (hη : 2 * η ≤ k + 1) (hW : W * 2 ^ k * (x * w) ≤ v) (wed_100 : G * 2 ^ η * (x * w) ≤ v) :
    ∃ W₁ W' k', W * (2 * 2 ^ η) ≤ W₁ ∧ G ≤ W₁ ∧ x * (W₁ * (3 * 2 ^ η) * w) ≤ 12 * v ∧
      v ≤ x * (W₁ * (3 * 2 ^ η) * w) ∧ c * W₁ ≤ c₂ * W' ∧ c₂ * (3 * 2 ^ η) ≤ 2 ^ k' ∧ k' ≤ η + 2 + C ∧
      W' * 2 ^ k' * w ≤ v := by
  have x0 : 0 < x := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = 2 ^ η * (x * w) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = 4 * v / d := ⟨_, rfl⟩
  have up : W₁ * d ≤ 4 * v := hW₁ ▸ Nat.div_mul_le_self _ _
  have lo : 4 * v < W₁ * d + d := hW₁ ▸ Nat.lt_div_mul_add d0
  have compact_chart_density_gluing : x * (W₁ * (3 * 2 ^ η) * w) = 3 * (W₁ * d) := by rw [hd]; ring
  have h_loc_19712 : G * d ≤ v := by rwa [hd, ← mul_assoc]
  have h2 : G ≤ W₁ := hW₁ ▸ (Nat.le_div_iff_mul_le d0).2 (by omega)
  have exists_normalized_moment_derivative : d ≤ W₁ * d := Nat.le_mul_of_pos_left _ (by omega)
  have cl := pow_clog_double_succ_le h0
  refine ⟨W₁, c * W₁ / c₂ + 1, η + 2 + Nat.clog 2 c₂, ?_, h2, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · refine hW₁ ▸ (Nat.le_div_iff_mul_le d0).2 ?_
    calc W * (2 * 2 ^ η) * d = 2 * (W * 2 ^ (2 * η) * (x * w)) := by rw [hd]; ring
      _ ≤ 2 * (W * 2 ^ (k + 1) * (x * w)) := by gcongr
      _ = 4 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 4 * v := by omega
  · exact (Nat.lt_mul_div_succ _ h0).le
  · calc c₂ * (3 * 2 ^ η) ≤ 2 ^ Nat.clog 2 c₂ * (4 * 2 ^ η) :=
          Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) (by omega)
      _ = _ := by ring
  · have := (Nat.clog_le_iff_le_pow one_lt_two).2 hC
    omega
  · have e1 : (c * W₁ / c₂ + 1) * c₂ ≤ 2 * (c * W₁) := by
      have := Nat.div_mul_le_self (c * W₁) c₂
      have : W₁ ≤ c * W₁ := Nat.le_mul_of_pos_left _ hc
      rw [add_mul]; omega
    refine Nat.le_of_mul_le_mul_left ?_ x0
    calc x * ((c * W₁ / c₂ + 1) * 2 ^ (η + 2 + Nat.clog 2 c₂) * w)
        = 4 * ((c * W₁ / c₂ + 1) * 2 ^ Nat.clog 2 c₂) * d := by rw [hd]; ring
      _ ≤ 4 * ((c * W₁ / c₂ + 1) * (2 * c₂)) * d := by gcongr
      _ = 8 * ((c * W₁ / c₂ + 1) * c₂) * d := by ring
      _ ≤ 8 * (2 * (c * W₁)) * d := by gcongr
      _ = 16 * c * (W₁ * d) := by ring
      _ ≤ 16 * c * (4 * v) := by gcongr
      _ = 64 * c * v := by ring
      _ ≤ x * v := by gcongr

variable {x c c₂ C : ℕ} {V : Val} {DifferentialGeneratingSystem : Frame} {T h i₀ i₁ v₀ K n v M : ℕ}

lemma hom_congruence_of_trace_nondegenerate (H : weighted_norm_bound_descent x c c₂ C) (E : frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {i W N k η τ w : ℕ} {p : FiniteCountingParameters} (hi : i₀ ≤ i)
    (hi' : i + (3 + p.f670928) ≤ i₁) (hN : N ≤ 2 ^ k) (hk : k ≤ 2 * η) (hη : 2 * η ≤ k + 1) (hτ : (τ + η + 1) ^ 5 ≤ w)
    (hτ' : C * (2 * (η + 2) + 1) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w) (hW : W * 2 ^ k * (x * w) ≤ v)
    (wed_100 : 2 ^ (T / 2 + C) * 2 ^ η * (x * w) ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * eta_100 w) ≤ M)
    (next : ∀ W' k', k' ≤ η + 2 + C → W' * 2 ^ k' * w ≤ v → weighted_norm_bound DifferentialGeneratingSystem T h (i + 3) p W' (2 ^ k') (2 * (η + 2) + C) w) :
    weighted_norm_bound DifferentialGeneratingSystem T h i (⟨3, M, M, 0, 12 * v⟩ + p) W N τ (x * w) := by
  obtain ⟨hF, -, adjoint_relation_of_local_coordinates, -, coordinate_not_mem, K0, -⟩ := id E
  obtain ⟨W₁, W', k', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight⟩ := exists_intermediate_dyadic_weights (G := 2 ^ (T / 2 + C)) hx hc h0 hC
    (hC.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega) hη hW wed_100
  have x0 : 0 < x := by omega
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = W₁ * (3 * 2 ^ η) * w := ⟨_, rfl⟩
  have evr_100 : v₁ ≤ v := by
    have : 12 * v₁ ≤ x * v₁ := Nat.mul_le_mul_right _ (by omega)
    rw [← hv₁] at a3; omega
  have blm_100 : W₁ * (3 * 2 ^ η) ≤ v₁ := hv₁ ▸ Nat.le_mul_of_pos_right _ (by omega)
  have def_100 : w ≤ 3 * 2 ^ η * w := Nat.le_mul_of_pos_left _ (by positivity)
  have step := H V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i W₁ W' (3 * 2 ^ η) (η + 2) (2 * (η + 2)) w p hi (by omega)
    (by rw [pow_add]; omega) le_rfl hτ' hn (by omega) a2 ((Nat.mul_le_mul_left _ (blm_100.trans evr_100)).trans hT) (by omega)
    (Nat.le_of_mul_le_mul_left (hv₀.trans le_one_sub_inv_mul) x0) iterate_two_pow_le_ack (weighted_norm_bound_transfer (next W' k' a7 iterate_ack_six_le_ack_eight) le_rfl iterate_ack_le_higher_ack le_rfl le_rfl)
  have pad : W * 2 ^ (2 * η) * (x * w) ≤ 2 * v :=
    calc W * 2 ^ (2 * η) * (x * w) ≤ W * 2 ^ (k + 1) * (x * w) := by gcongr
      _ = 2 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 2 * v := by omega
  have preserves_product_and_polynomial_of_approx := generating_system_enlargement (τ := τ) (hN.trans (Nat.pow_le_pow_right two_pos hk)) (hτ.trans (Nat.le_mul_of_pos_left _ x0))
    pad (weighted_norm_bound_transfer step a1 le_rfl (by omega) le_rfl)
  refine weighted_norm_bound_of_flat preserves_product_and_polynomial_of_approx ?_ (hF.fg_adjoin_and_is_transcendence_basis hi (by omega) hi')
  have c1 : v ≤ K * v * eta_100 w := (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (ratio_multiplier_pos w))
  have c2 : C * K * v₁ * eta_100 w ≤ C * (K * v * eta_100 w) := by
    calc C * K * v₁ * eta_100 w ≤ C * K * v * eta_100 w := by gcongr
      _ = _ := by ring
  rw [add_mul] at hM
  rw [← hv₁] at a3 ⊢
  refine ⟨le_rfl, ?_, ?_, le_rfl, ?_⟩
  · show C * K * v₁ * eta_100 w + p.cm + 40 * (2 * v) ≤ M + p.cm
    omega
  · show C * K * v₁ * eta_100 w + p.s + (2 * 10 ^ 15 * (2 * v) + 40 * (2 * v)) ≤ M + p.s
    omega
  · show x * v₁ + p.S + 0 ≤ 12 * v + p.S
    omega

lemma finite_scale_estimate (H : weighted_norm_bound_descent x c c₂ C) (E : frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {B R w u : ℕ} (hB : 2 * C + 5 ≤ B) (hR : 2 * B ≤ R)
    (h_loc_17074 : (R + 2 * B + 4) ^ 5 ≤ w) (h_mem_1474 : C * (B + 6) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w)
    (wed_100 : 2 ^ (T / 2 + C) * 2 ^ B * u ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * eta_100 u) ≤ M)
    (hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ M) (l : ℕ) :
    ∀ i W N k τ, i₀ ≤ i → i + 3 * l ≤ i₁ → N ≤ 2 ^ k → k ≤ 2 ^ l + 2 * C + 5 → k ≤ B → τ ≤ R → x ^ l * w ≤ u →
      W * 2 ^ k * (x ^ l * w) ≤ v → weighted_norm_bound DifferentialGeneratingSystem T h i ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ W N τ (x ^ l * w) := by
  have hF := E.1
  induction l with
  | zero =>
    intro i W N k τ hi hi' hN hk h_loc_22556 hτ _ hW
    rw [pow_zero, one_mul] at hW ⊢
    have hw' : R + 2 * B + 4 ≤ w := (Nat.le_self_pow (by norm_num) _).trans h_loc_17074
    refine weighted_norm_bound_of_flat (differential_system_complexity_bound (b := 2 * w) hN (by omega)) ⟨le_rfl, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩
      (hF.fg_adjoin_and_is_transcendence_basis hi (by omega) hi')
    calc W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) ≤ W * (1002 * (2 ^ k * (2 * w) * (2 * C + 7) ^ 2)) := by
          gcongr W * (1002 * (?_ * (2 * w) * ?_ ^ 2)); omega
      _ = 2004 * (2 * C + 7) ^ 2 * (W * 2 ^ k * w) := by ring
      _ ≤ 2004 * (2 * C + 7) ^ 2 * v := Nat.mul_le_mul_left _ hW
      _ ≤ (0 + 1) * M := by omega
  | succ l ih =>
    intro i W N k τ hi hi' hN hk h_loc_22556 hτ hu hW
    have x0 : 0 < x := by omega
    have e : x ^ (l + 1) * w = x * (x ^ l * w) := by ring
    rw [e] at hu hW ⊢
    rw [pow_succ] at hk
    have tez_100 : w ≤ x ^ l * w := Nat.le_mul_of_pos_left _ (pow_pos x0 l)
    have twm_100 : x ^ l * w ≤ u := (Nat.le_mul_of_pos_left _ x0).trans hu
    have L := hom_congruence_of_trace_nondegenerate (η := (k + 1) / 2) (τ := τ) (M := M)
      (p := ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩) H E hx hc h0 hC hv₀ hT hi
      (show i + (3 + 3 * l) ≤ i₁ by omega)
      hN (by omega) (by omega) (((Nat.pow_le_pow_left (by omega) 5).trans h_loc_17074).trans tez_100)
      (((Nat.mul_le_mul_left _ (by omega)).trans h_mem_1474).trans tez_100) (hn.mul_left _) (hw.trans tez_100) hW
      (le_trans (by gcongr; omega) wed_100) (le_trans (by gcongr; exact ratio_multiplier_mono twm_100) hM)
      fun W' k' a b => ih (i + 3) W' _ k' _ (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) twm_100 b
    refine weighted_norm_bound_of_flat L ⟨?_, ?_, ?_, le_rfl, ?_⟩ (hF.fg_adjoin_and_is_transcendence_basis hi (by omega) hi')
    · show 3 + 3 * l ≤ 3 * (l + 1)
      omega
    · exact (show M + (l + 1) * M = (l + 1 + 1) * M by ring).le
    · exact (show M + (l + 1) * M = (l + 1 + 1) * M by ring).le
    · exact (show 12 * v + 12 * l * v = 12 * (l + 1) * v by ring).le

end
end Ari_102.PolynomialEliminationData.DifferentialGenerators_1
