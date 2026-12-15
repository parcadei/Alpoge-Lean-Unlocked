module

public import P.HomogeneousGradientEstimate_M17080
public import P.CoprimeTripleSequence_M39429
public import P.ChoosePeriodicModPrimePower_M49038
public import P.IsComplStepNeg_M55099
public import P.UniformTestBounds_M33961

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
open weighted_atlas_transform Fin_101 MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem cast_choose_prime_power {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = integer_indexed_coefficients K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have height_ratio_le : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [integer_indexed_coefficients, ← choose_periodic_mod_prime_power K p _ hn k, ← height_ratio_le, ← cast_ring_choose_prime_power_mul, Ring.choose_natCast, Int.cast_natCast]

variable (T : ControlledDifferential M) (G : SquareSummableGrading M) {Moc_103 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem step_le_local_contributions (h₁ : ∀ i, G.weight_lt_of_boundary_bound i ≤ Moc_103 i) (h₂ : ∀ i, Moc_103 i ≤ G.weight_lt_of_boundary_bound (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (has_independent_restrictions : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.finrank_le_sum_local_contributions (H + 1))
    (h_loc_6854 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ Moc_103 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ CoprimeTripleSequence G Moc_103 N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := mem_denominator_iff_exists_section_sum.1 (mem_iff_eval_unit_mem.1 hy)
  obtain ⟨hf, co_mul_vec_eq_map_of_real_mul_vec⟩ := coefficient_filtration_bound.1 hf
  have reduction_of_canonical_height_hypotheses : (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)).1 (∑ i, f i) - co (p ^ q * n) f ∈ bounded_aeval_of_common_denominator (CoprimeTripleSequence G Moc_103 N) := by
    refine coordinate_mem_or_boundary G h₁ h₂ fun H hH i => ?_
    have h_le_1608 : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (complexity_bound_mono ((T.x₀.anti (by exact_mod_cast hi)).trans (has_independent_restrictions H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (complexity_bound_mono ((T.x'.anti ?_).trans (h_loc_6854 H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (cast_choose_prime_power p hn (by linarith) (by linarith)))
  have := add_mem (complexity_bound_mono (le_sup_left (b := CoprimeTripleSequence G Moc_103 N)) (co_mul_vec_eq_map_of_real_mul_vec (p ^ q * n))) (complexity_bound_mono le_sup_right reduction_of_canonical_height_hypotheses)
  rwa [add_sub_cancel, hy] at this
end Integer

theorem ratio_multiplier_add_sub (f : M.toint_102.admissible_endomorphisms) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.transform_submodule f ≤ P' ⊔ B) :
    Con_101.rel (P.transform_submodule f : M.Sub Unit) P' ≤ eta_100 P - eta_100 Y + eta_100 B := by
  refine (Con_101.rel_triangle_1 (L := M.Sub Unit) _ (Y.transform_submodule f) _).trans (add_le_add ?_ ?_)
  · rw [Con_101.rel, inf_eq_right.2 (int_102.Sub.transform_submodule_mono f hY)]
    exact endomorphism_ratio_bound_of_le f hY
  · refine (Con_101.rel_monotone_left h _).trans ?_
    rw [Con_101.rel_eq_val_sup_sub, sup_right_comm, sup_idem, val_eq_ratio_multiplier, val_eq_ratio_multiplier]
    linarith [sup_bound_le_add P' B]

theorem truncate_step (R : ℕ) (z : M.F) (m : ℤ) :
    (filtration_eq_self_of_bounded R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast

theorem truncated_step_le {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (filtration_eq_self_of_bounded R z).step m ≤ z.step m := by
  rw [truncate_step, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]

theorem step_le_bounded_filtration {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (filtration_eq_self_of_bounded R z).step m := by
  rw [truncate_step, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]

structure LocalMatrixApproximation (M : Fin_101.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : SquareSummableGrading M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.finrank_le_sum_local_contributions i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.weight_lt_of_boundary_bound i = L'.step (-(i * h))

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation M)

theorem filtration_steps_complementary {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((filtration_eq_self_of_bounded R (Λ • S.L₀)).step m) ((filtration_eq_self_of_bounded R ((Λ • S.L').represents_ultralimit_scalar_action 1)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, truncate_step, truncate_step]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), Mri_100.shift_step,
      Mri_100.smul_step_bounds hΛ, Mri_100.smul_step_bounds hΛ, show (((1 - m : ℤ) : ℝ) - 1) / Λ = -(m / Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def scaled_pair_sum {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : ControlledDifferential M :=
  ⟨filtration_eq_self_of_bounded R (Λ • S.L₀), filtration_eq_self_of_bounded R ((Λ • S.L').represents_ultralimit_scalar_action 1), filtration_eq_self_of_bounded R (Λ • S.L₁), R, bounded_integral_filtration_of_element _ _,
    bounded_integral_filtration_of_element _ _, bounded_integral_filtration_of_element _ _, S.filtration_steps_complementary hΛ R⟩

def Moc_103 (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem bounded_degree_non_cm_reduction {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (h_loc_19809 : 0 < W) (h_le_3994 : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (wed_100 : v ≠ 0) :
    Con_101.rel ((S.L₁.step β).transform_submodule (S.G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (isi_100 (S.scaled_pair_sum hΛ R).x₁ ^ 2 - isi_100 ((S.scaled_pair_sum hΛ R).valuation_estimate_of_local_coordinates.exi_107.exi_113 v) ^ 2) / 2 / W ^ 2 + eta_100 (CoprimeTripleSequence S.G (S.Moc_103 θ) N) := by
  have h_loc_7167 : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have h_le_5924 : 0 ≤ θ := (mul_nonneg_iff_of_pos_left h_loc_7167).1 (hW ▸ W.cast_nonneg)
  have h_le_8152 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast h_le_3994) h_loc_7167
  have h_loc_14497 : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast h_loc_19809.trans_le h_le_3994
  have h_loc_4087 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast h_le_3994
  obtain ⟨hβ₁, h_loc_19997⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.scaled_pair_sum hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.exists_small_gradient_in_window wed_100 (s₀ := s₀) h_loc_19809 (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := step_le_local_contributions p T S.G (Moc_103 := S.Moc_103 θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (step_le_bounded_filtration (Λ • S.L₁) (by omega))
      rw [Mri_100.smul_step_bounds hΛ]
      refine S.L₁.anti ((div_le_iff₀' h_loc_7167).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (truncated_step_le (Λ • S.L₁) (by omega)).trans ?_
      rw [Mri_100.smul_step_bounds hΛ]
      refine S.L₁.anti ((le_div_iff₀' h_loc_7167).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (Con_101.rel_monotone_left (int_102.Sub.transform_submodule_mono _ low) _).trans ((Con_101.rel_antitone_right_1 _ high).trans
      ((ratio_multiplier_add_sub _ (val_le_section _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (truncated_step_le (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [Mri_100.smul_step_bounds hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (truncated_step_le _ (by nlinarith)).trans (le_of_eq ?_)
    rw [Mri_100.shift_step, Mri_100.smul_step_bounds hΛ, Moc_103, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

end LocalMatrixApproximation
end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
