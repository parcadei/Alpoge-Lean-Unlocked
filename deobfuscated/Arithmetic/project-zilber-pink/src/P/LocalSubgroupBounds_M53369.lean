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
  have hQ : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have height_ratio_le : (i : ℤ) / (p ^ q : ℕ) = -H - 1 + (p ^ J * k : ℕ) :=
    le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hQ).2 (by linarith)))
      ((Int.le_ediv_iff_mul_le hQ).2 (by linarith))
  rw [← Int.cast_natCast, ← Ring.choose_natCast, cast_ring_choose_prime_power_mul K p, height_ratio_le, choose_periodic_mod_prime_power K p _ hn]
  simp only [integer_indexed_coefficients]
  ring_nf

variable (T : ControlledDifferential M) (G : SquareSummableGrading M) {Moc_103 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem step_le_local_contributions (h₁ : ∀ i, G.weight_lt_of_boundary_bound i ≤ Moc_103 i) (h₂ : ∀ i, Moc_103 i ≤ G.weight_lt_of_boundary_bound (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (has_independent_restrictions : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.finrank_le_sum_local_contributions (H + 1))
    (h_loc_6854 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ Moc_103 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ CoprimeTripleSequence G Moc_103 N := by
  rw [int_102.Sub.transform_submodule_le_iff]
  intro x hx
  rw [mem_iff_eval_unit_mem] at hx ⊢
  obtain ⟨f, hf, hs⟩ := mem_denominator_iff_exists_section_sum.1 hx
  rw [coefficient_filtration_bound] at hf
  have hR' : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by simp [hR]
  have key := coordinate_mem_or_boundary G h₁ h₂ (f := f) (c := integer_indexed_coefficients K (-1) (-1) n) (T := N)
    (b := fun j : Fin (2 * T.R + d) => (((j : ℕ).choose (p ^ q * n) : ℕ) : K)) fun H hH j => by
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1)) with h | h
      · refine .inl (complexity_bound_mono ((T.x₀.anti ?_).trans (has_independent_restrictions H hH)) (hf.1 j).1)
        exact_mod_cast (by linarith : ((p ^ q : ℕ) * (H + 1) : ℤ) ≤ T.R - ((j : ℕ) : ℤ))
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) with h' | h'
      · exact .inr (.inr (cast_choose_prime_power p hn h h'))
      refine .inr (.inl (complexity_bound_mono ((T.x'.anti ?_).trans (h_loc_6854 H hH)) (hf.1 j).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) := by
        have e : ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) = 2 * T.R + d - 1 - (j : ℕ) := by have := j.isLt; omega
        linarith
      exact_mod_cast this
  rw [← hs, ← add_sub_cancel (co (p ^ q * n) f) ((G.fif_100 _).1 _)]
  exact add_mem (complexity_bound_mono le_sup_left (hf.2 _)) (complexity_bound_mono le_sup_right key)
end Integer

theorem ratio_multiplier_add_sub (f : M.toint_102.admissible_endomorphisms) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.transform_submodule f ≤ P' ⊔ B) :
    Con_101.rel (P.transform_submodule f : M.Sub Unit) P' ≤ eta_100 P - eta_100 Y + eta_100 B := by
  have h_loc_12612 : Y.transform_submodule f ≤ P.transform_submodule f := (int_102.Sub.transform_submodule_galois_connection f).monotone_l hY
  have h₁ : Con_101.rel (P.transform_submodule f : M.Sub Unit) (Y.transform_submodule f) = eta_100 (P.transform_submodule f) - eta_100 (Y.transform_submodule f) := by
    rw [Con_101.rel, inf_eq_right.2 h_loc_12612]; rfl
  have h₂ : Con_101.rel (Y.transform_submodule f : M.Sub Unit) P' ≤ eta_100 B := by
    refine (Con_101.rel_monotone_left h P').trans ?_
    rw [Con_101.rel_eq_val_sup_sub, sup_right_comm, sup_idem, val_eq_ratio_multiplier, val_eq_ratio_multiplier]
    linarith [sup_bound_le_add P' B]
  linarith [Con_101.rel_triangle_1 (P.transform_submodule f : M.Sub Unit) (Y.transform_submodule f) P', endomorphism_ratio_bound_of_le f hY]

theorem truncate_step (R : ℕ) (z : M.F) (m : ℤ) :
    (filtration_eq_self_of_bounded R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  simp [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  norm_cast

theorem truncated_step_le {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (filtration_eq_self_of_bounded R z).step m ≤ z.step m := by
  rw [truncate_step]
  split_ifs <;> simp_all; omega

theorem step_le_bounded_filtration {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (filtration_eq_self_of_bounded R z).step m := by
  rw [truncate_step]
  split_ifs <;> simp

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
  try rw [show (1 : ℝ) - m = ((1 - m : ℤ) : ℝ) by push_cast; ring]
  rw [truncate_step, truncate_step]
  split_ifs <;> first | exact isCompl_top_bot | exact isCompl_bot_top | omega | skip
  rw [Mri_100.smul_step_bounds hΛ, Mri_100.shift_step, Mri_100.smul_step_bounds hΛ]
  convert S.compl ((m : ℝ) / Λ) using 3
  push_cast; ring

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
  set T := S.scaled_pair_sum hΛ R
  have h_le_7423 : (0 : ℝ) < Λ := by positivity
  have hθ : 0 < θ := pos_of_mul_pos_right (by rw [← hW]; exact_mod_cast h_loc_19809) h_le_7423.le
  have h_loc_5006 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast h_le_3994) h_le_7423
  have h_loc_4087 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast h_le_3994
  have h₁ : ∀ i, S.G.weight_lt_of_boundary_bound i ≤ S.Moc_103 θ i := fun i => (S.lt i).le.trans (S.L'.anti (by linarith))
  have h₂ : ∀ i, S.Moc_103 θ i ≤ S.G.weight_lt_of_boundary_bound (i + 1) := fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge
  have has_independent_restrictions : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ S.G.finrank_le_sum_local_contributions (H + 1) := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Finset.mem_Ico.1 hH).1 (Int.natCast_nonneg (p ^ q))
    refine (truncated_step_le (R := R) (Λ • S.L₀) (by linarith)).trans_eq ?_
    rw [Mri_100.smul_step_bounds hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  have h_loc_6854 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ S.Moc_103 θ H := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt (Finset.mem_Ico.1 hH).2) (Int.natCast_nonneg (p ^ q))
    refine (truncated_step_le (R := R) ((Λ • S.L').represents_ultralimit_scalar_action 1) (by linarith)).trans_eq ?_
    rw [Mri_100.shift_step, Mri_100.smul_step_bounds hΛ, LocalMatrixApproximation.Moc_103]
    congr 1
    push_cast
    rw [← Nat.cast_pow, hQ, hW]
    field_simp
    ring
  set F := ⌊(Λ : ℝ) * β⌋
  have h_finite_128 : (F : ℝ) ≤ Λ * β := Int.floor_le _
  have h_mem_1520 : (Λ : ℝ) * β < F + 1 := Int.lt_floor_add_one _
  have := abs_le.1 (le_refl |F|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - F := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨a, ha, u, hu, hc⟩ := T.exists_small_gradient_in_window wed_100 (s₀ := s₀) h_loc_19809 (show s₀ + 2 * W ≤ 4 * R by omega)
  have hl : (T.R : ℤ) - ((s₀ + a : ℕ) : ℤ) = F - a := by show (R : ℤ) - _ = _; push_cast; omega
  rw [ControlledDifferential.homogeneous_gradient_estimate, hl] at hc
  have h_lt_9 : S.L₁.step β ≤ T.P (F - a) := by
    refine (S.L₁.anti ?_).trans ((Mri_100.smul_step_bounds hΛ S.L₁ _).symm.le.trans (step_le_bounded_filtration _ (by omega)))
    rw [div_le_iff₀ h_le_7423]
    push_cast
    linarith [a.cast_nonneg (α := ℝ)]
  have h_loc_18133 : T.P (F - a - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
    refine (truncated_step_le (R := R) (Λ • S.L₁) (by omega)).trans ?_
    rw [Mri_100.smul_step_bounds hΛ]
    refine S.L₁.anti ?_
    rw [le_div_iff₀ h_le_7423, show (β - n * S.h - θ) * Λ = Λ * β - n * (Λ * S.h) - Λ * θ by ring, ← hQ, ← hW]
    have : (a : ℝ) + 1 ≤ W := by exact_mod_cast ha
    push_cast
    linarith
  have hY := step_le_local_contributions p T S.G h₁ h₂ hn hR has_independent_restrictions h_loc_6854 (d := u + 1) (by omega) (F - a)
  have key := ratio_multiplier_add_sub _ (val_le_section _ _) (hY.trans (sup_le_sup_right h_loc_18133 _))
  have mono := Con_101.rel_monotone_left ((int_102.Sub.transform_submodule_galois_connection (S.G.fif_100 (integer_indexed_coefficients K (-1) (-1) n))).monotone_l h_lt_9)
    (S.L₁.step (β - n * S.h - θ))
  have hcol := (le_div_iff₀' (by positivity)).2 hc
  linarith

end LocalMatrixApproximation
end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
