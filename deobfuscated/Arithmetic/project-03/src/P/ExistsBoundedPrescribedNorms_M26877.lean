module
public import P.PrimeTowerComparison_M74425

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField IsDedekindDomain AbcStatement_1 Module

theorem exists_le_of_halving {P : ℝ → Prop} {B : ℝ} (hB : 0 < B) (h₀ : ∃ J, P J)
    (h : ∀ J, P J → B ≤ J → P (J / 2)) : ∃ J ≤ B, P J := by
  obtain ⟨J₀, hJ₀⟩ := h₀
  have key : ∀ k : ℕ, (∃ J ≤ B, P J) ∨ P (J₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using hJ₀)
    | succ k ih =>
      rcases ih with hex | hk
      · exact Or.inl hex
      rcases le_or_gt (J₀ / 2 ^ k) B with hle | hlt
      · exact Or.inl ⟨_, hle, hk⟩
      · right
        have := h _ hk hlt.le
        rwa [div_div, ← pow_succ] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (J₀ / B)
  rcases key k with hex | hP
  · exact hex
  refine ⟨_, ?_, hP⟩
  have h_loc_4741 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hB] at hk
  nlinarith

theorem ApproximateRootTranslations.PrescribedLocalNorms.mono {g d : ℕ} {X : ApproximateRootTranslations g d} {J J' : ℝ} {e : Fin (dimension_degree_bound g d) → X.K}
    (h : X.PrescribedLocalNorms J e) (blo_104 : J ≤ J') : X.PrescribedLocalNorms J' e :=
  ⟨⟨h.span_eq, h.matrix_condition_4.mono blo_104⟩, h.valuation_eq_outside_set⟩

theorem exists_prescribed_local_norms (g d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : ApproximateRootTranslations g d) (B : ℝ), 0 ≤ B →
    X.period_subring_compatibility B → ∃ e, X.PrescribedLocalNorms (C * (B + X.size)) e := by
  obtain ⟨intermediate_field_matrix_condition_8, intermediate_field_matrix_2, hgen⟩ := exists_uniform_lattice_bound d
  obtain ⟨differential_continuity_condition_35, h_le_3236, hcomp⟩ := integral_structure_bound_polynomial (8 * g - 8) (7 * (g - 1))
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨differential_continuity_condition_35 * (2 * m + 8 + intermediate_field_matrix_condition_8 + 1) + 1, by positivity, ?_⟩
  intro X B hB ⟨Λ, Λ', N, N', n', f, lam, f', h_loc_24045, hf, hf', hloc, hΛ, hN, hmul, homogeneous_pred, h_lt_96⟩
  have h_loc_11017 := weighted_lattice_product_bound hB hf hf' hΛ hN hmul homogeneous_pred h_lt_96
  obtain ⟨N₀, hN₀, h_arg_5927, hidx⟩ := hf.index
  obtain ⟨P, hP, hlo_136, h_loc_21547⟩ :=
    hgen X.F X.K X.finrank_eq _ f Λ N₀ hf.linearIndependent hf.mem hN₀ hidx
  have hsize : 1 ≤ X.size := one_le_prime_set_weight _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := log_discr_le_prime_weight _
  have exh_100 : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact h_arg_5927
  set B₁ := (2 * m + 8) * B + intermediate_field_matrix_condition_8 * (B + X.size)
  have h_le_5605 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have h_le_143 : ∀ i a, ht (P i a) ≤ B₁ := fun i a =>
    (hP i a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) intermediate_field_matrix_2])
  have he := hcomp X.F X.K (Fin ((d + 1) * (7 * (g - 1)))) f P B₁ (by positivity)
    (h_loc_11017.mono h_le_5605) h_le_143
  refine ⟨fun i => ∑ a, P i a • f a, ⟨⟨h_loc_21547.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ (2 * m + 8 + intermediate_field_matrix_condition_8 + 1) * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 8) (by linarith : (0 : ℝ) ≤ X.size)]
    calc differential_continuity_condition_35 * (B₁ + 1) ≤ differential_continuity_condition_35 * ((2 * m + 8 + intermediate_field_matrix_condition_8 + 1) * (B + X.size)) := mul_le_mul_of_nonneg_left h1 h_le_3236
      _ ≤ _ := by nlinarith
  · obtain ⟨hle, h_loc_12753⟩ := hloc l hl
    exact lattice_local_membership hlo_136 hle (fun c hc h hh => (X.place l hl).prime_tower_comparison hc hh) h_loc_12753

theorem number_ring_condition.exists_bounded_prescribed_norms (h : number_ring_condition) {g d : ℕ} (hg : 2 ≤ g) : ∃ (c : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : ApproximateRootTranslations g d, X.dedekind_uniform_bound c → (∃ J e, X.PrescribedLocalNorms J e) → ∃ e, X.PrescribedLocalNorms (C * X.size) e := by
  obtain ⟨C₀, hC₀, h_loc_19390⟩ := exists_prescribed_local_norms g d
  obtain ⟨c, ρ, hρ, hc⟩ := h g d hg (1 / (4 * C₀)) (by positivity)
  refine ⟨c, max (1 / ρ) (4 * C₀), by positivity, fun X hX ⟨J, e, he⟩ => ?_⟩
  have hsize : 1 ≤ X.size := one_le_prime_set_weight _
  obtain ⟨J', hJ', e', lie_bracket_eq_zero_of_ne⟩ := exists_le_of_halving (P := fun J => ∃ e, X.PrescribedLocalNorms J e)
    (B := max (1 / ρ) (4 * C₀) * X.size) (by positivity) ⟨J, e, he⟩ fun J ⟨e, he⟩ blo_104 => by
      have h1 : 1 / ρ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans blo_104
      have h2 : 4 * C₀ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans blo_104
      have h_loc_16021 : 0 ≤ J := le_trans (by positivity) h2
      have h_le_3003 : X.size ≤ ρ * J := by
        rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hρ] at h1
        linarith
      obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h_loc_19390 X _ (by positivity) (hc X hX J e he h_le_3003)
      refine ⟨e', lie_bracket_eq_zero_of_ne.mono ?_⟩
      have : C₀ * (1 / (4 * C₀) * J) = J / 4 := by field_simp
      nlinarith
  exact ⟨e', lie_bracket_eq_zero_of_ne.mono hJ'⟩

end w_arith.scalar_extension_condition_1
