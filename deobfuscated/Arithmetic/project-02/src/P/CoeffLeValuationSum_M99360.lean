import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace analytic_pairing_condition_holds

lemma vector_bound_nonneg {m : ℕ} (ξ : Space_1 m) : 0 ≤ exists_bounded_radical_certificate ξ :=
  Finset.sum_nonneg fun j _ => by positivity

lemma coeff_le_valuation_sum {m : ℕ} (ξ : Space_1 m) (i : Fin m) : ‖ξ i‖ ≤ 1 + exists_bounded_radical_certificate ξ := by
  have h1 : ‖ξ i‖ ^ 2 ≤ exists_bounded_radical_certificate ξ :=
    Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ξ i), sq_nonneg (‖ξ i‖ - 1)]

lemma exists_eval_growth_and_lipschitz {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) : ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧
    ∀ (ξ ζ : Space_1 m) (d : ℝ), 0 ≤ d → d ≤ 1 → (∀ i, ‖ζ i - ξ i‖ ≤ d) →
      ‖MvPolynomial.eval ζ Q‖ ≤ K * (1 + exists_bounded_radical_certificate ξ) ^ N ∧
      ‖MvPolynomial.eval ζ Q - MvPolynomial.eval ξ Q‖ ≤ K * (1 + exists_bounded_radical_certificate ξ) ^ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖ + 1, 0, by linarith [norm_nonneg a], fun ξ ζ d hd _ _ => ?_⟩
    simp only [MvPolynomial.eval_C, sub_self, norm_zero, pow_zero, mul_one]
    exact ⟨by linarith, by positivity⟩
  | add p q hp hq =>
    obtain ⟨K1, exists_symplectic_action_with_shift, hK1, h1⟩ := hp
    obtain ⟨K2, N2, hK2, h2⟩ := hq
    refine ⟨K1 + K2, exists_symplectic_action_with_shift + N2, by linarith, fun ξ ζ d hd exists_normalized_moment_derivative hζ => ?_⟩
    obtain ⟨a1, evr_100⟩ := h1 ξ ζ d hd exists_normalized_moment_derivative hζ
    obtain ⟨a2, blm_100⟩ := h2 ξ ζ d hd exists_normalized_moment_derivative hζ
    have ht : 1 ≤ 1 + exists_bounded_radical_certificate ξ := by linarith [vector_bound_nonneg ξ]
    have e1 : (1 + exists_bounded_radical_certificate ξ) ^ exists_symplectic_action_with_shift ≤ (1 + exists_bounded_radical_certificate ξ) ^ (exists_symplectic_action_with_shift + N2) := pow_le_pow_right₀ ht (by omega)
    have e2 : (1 + exists_bounded_radical_certificate ξ) ^ N2 ≤ (1 + exists_bounded_radical_certificate ξ) ^ (exists_symplectic_action_with_shift + N2) := pow_le_pow_right₀ ht (by omega)
    have n1 : 0 ≤ (1 + exists_bounded_radical_certificate ξ) ^ exists_symplectic_action_with_shift := by positivity
    have power_growth_estimate_of_le_pow : 0 ≤ (1 + exists_bounded_radical_certificate ξ) ^ N2 := by positivity
    simp only [map_add]
    constructor
    · calc _ ≤ ‖MvPolynomial.eval ζ p‖ + ‖MvPolynomial.eval ζ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + exists_bounded_radical_certificate ξ) ^ (exists_symplectic_action_with_shift + N2) + K2 * (1 + exists_bounded_radical_certificate ξ) ^ (exists_symplectic_action_with_shift + N2) := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
        _ = _ := by ring
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) +
            (MvPolynomial.eval ζ q - MvPolynomial.eval ξ q)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ +
            ‖MvPolynomial.eval ζ q - MvPolynomial.eval ξ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + exists_bounded_radical_certificate ξ) ^ (exists_symplectic_action_with_shift + N2) * d + K2 * (1 + exists_bounded_radical_certificate ξ) ^ (exists_symplectic_action_with_shift + N2) * d := by
          gcongr
          · exact evr_100.trans (by gcongr)
          · exact blm_100.trans (by gcongr)
        _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨K1, exists_symplectic_action_with_shift, hK1, h1⟩ := hp
    refine ⟨3 * K1, exists_symplectic_action_with_shift + 1, by linarith, fun ξ ζ d hd exists_normalized_moment_derivative hζ => ?_⟩
    obtain ⟨a1, evr_100⟩ := h1 ξ ζ d hd exists_normalized_moment_derivative hζ
    obtain ⟨a0, -⟩ := h1 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)
    have ht : 1 ≤ 1 + exists_bounded_radical_certificate ξ := by linarith [vector_bound_nonneg ξ]
    have hi : ‖ζ i‖ ≤ 2 * (1 + exists_bounded_radical_certificate ξ) := by
      have := norm_sub_norm_le (ζ i) (ξ i)
      linarith [coeff_le_valuation_sum ξ i, hζ i]
    have hu : 0 ≤ (1 + exists_bounded_radical_certificate ξ) ^ exists_symplectic_action_with_shift := by positivity
    simp only [map_mul, MvPolynomial.eval_X, pow_succ]
    constructor
    · rw [norm_mul]
      calc _ ≤ (K1 * (1 + exists_bounded_radical_certificate ξ) ^ exists_symplectic_action_with_shift) * (2 * (1 + exists_bounded_radical_certificate ξ)) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + exists_bounded_radical_certificate ξ) ^ exists_symplectic_action_with_shift * (1 + exists_bounded_radical_certificate ξ) := by positivity
          nlinarith
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) * ζ i +
            MvPolynomial.eval ξ p * (ζ i - ξ i)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ * ‖ζ i‖ +
            ‖MvPolynomial.eval ξ p‖ * ‖ζ i - ξ i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
        _ ≤ (K1 * (1 + exists_bounded_radical_certificate ξ) ^ exists_symplectic_action_with_shift * d) * (2 * (1 + exists_bounded_radical_certificate ξ)) +
            (K1 * (1 + exists_bounded_radical_certificate ξ) ^ exists_symplectic_action_with_shift) * d := by
          gcongr
          exact hζ i
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + exists_bounded_radical_certificate ξ) ^ exists_symplectic_action_with_shift * d := by positivity
          nlinarith

def shift {n : ℕ} (ξ : Space_1 (n + 1)) (w : ℂ) : Space_1 (n + 1) := ξ + w • Pi.single 0 1

lemma shift_apply_zero {n : ℕ} (ξ : Space_1 (n + 1)) (w : ℂ) : shift ξ w 0 = ξ 0 + w := by
  simp [shift]

lemma shift_succ {n : ℕ} (ξ : Space_1 (n + 1)) (w : ℂ) (j : Fin n) : shift ξ w j.succ = ξ j.succ := by
  simp [shift, Fin.succ_ne_zero]

lemma shift_zero_2 {n : ℕ} (ξ : Space_1 (n + 1)) : shift ξ 0 = ξ := by
  simp [shift]

lemma norm_shift_sub {n : ℕ} (ξ : Space_1 (n + 1)) (w : ℂ) : ‖shift ξ w - ξ‖ = ‖w‖ := by
  simp [shift, norm_smul, Pi.norm_single]

lemma differentiable_shift {n : ℕ} (ξ : Space_1 (n + 1)) : Differentiable ℂ (shift ξ) :=
  (differentiable_id.smul_const _).const_add ξ

lemma shift_growth_le {n : ℕ} (ξ : Space_1 (n + 1)) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 + exists_bounded_radical_certificate (shift ξ w) ≤ 3 * (1 + exists_bounded_radical_certificate ξ) := by
  unfold exists_bounded_radical_certificate
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [shift_apply_zero, shift_succ]
  have hs : 0 ≤ ∑ j : Fin n, ‖ξ j.succ‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have h1 := norm_add_le (ξ 0) w
  have h2 : ‖ξ 0 + w‖ ^ 2 ≤ 2 * ‖ξ 0‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg (ξ 0 + w), norm_nonneg (ξ 0), norm_nonneg w, sq_nonneg (‖ξ 0‖ - ‖w‖)]
  nlinarith

def boundary_weight {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) (x : X) : ℝ :=
  Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (fun (_ : Fin 1) (y : X) => MvPolynomial.eval (U.p y) U.Δ) x)

lemma log_discriminant_eq {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) (x : X) :
    boundary_weight U x = 2 * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  simp only [boundary_weight, w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, Finset.univ_unique, Finset.sum_singleton,
    Real.log_pow]
  push_cast
  ring

lemma separated_basis_log_discriminant {X : Type} [TopologicalSpace X] {n : ℕ} (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition)
    (hQ : U.is_differentiable_function fun x => MvPolynomial.eval (U.p x) U.Δ) : U.SeparatedBasisData (boundary_weight U) := by
  refine ⟨1, fun _ y => MvPolynomial.eval (U.p y) U.Δ, fun _ => hQ, fun x hx => ⟨?_, rfl⟩⟩
  simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, Finset.univ_unique, Finset.sum_singleton]
  exact pow_pos (norm_pos_iff.2 (hU.2.1 x hx)) 2

end analytic_pairing_condition_holds

theorem analytic_pairing_condition_holds : analytic_pairing_condition := by
  intro L n X _ U φ hU hφ
  obtain ⟨E, c, hE⟩ := L.pointwise (n + 1) X U Unit (fun _ => φ) hU (fun _ => hφ)
  have h_surj_15 : φ ∈ Submodule.span ℝ (range fun _ : Unit => φ) := Submodule.subset_span ⟨(), rfl⟩
  obtain ⟨hQ, -, -, -, -, -, hα, -, hT⟩ := L.germ_control_of_bounded_norm (n + 1) X U hU
  obtain ⟨-, A, card_common_zeros_le_of_not_dvd, hA⟩ := hT φ hφ
  obtain ⟨-, -, h_exists_69, -⟩ := L.analytic_family_specialization_1 (n + 1) X U hU
  obtain ⟨K, N, hK, exists_mvpolynomial_of_bivariate⟩ := analytic_pairing_condition_holds.exists_eval_growth_and_lipschitz U.Δ
  have h_loc_13761 : 0 < K := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (U.Δ.totalDegree : ℝ) + 1 := ⟨_, rfl⟩
  have h_le_504 : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * N + A * K0 + c := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = A + 2 * E + 2 := ⟨_, rfl⟩
  refine ⟨M • U.α + (-Lr / 2) • analytic_pairing_condition_holds.boundary_weight U, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
      (Submodule.smul_mem _ _ (Submodule.subset_span (analytic_pairing_condition_holds.separated_basis_log_discriminant U hU (hQ U.Δ))))
  intro a g hg hg0 hfg
  obtain ⟨-, -, C1, integral_finset⟩ := hE φ h_surj_15 (U.gram_form_eq_quadratic_of_sum a * g) hfg
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (A * K0 + c) * Real.log 3 + (A + 2 * E) * Real.log 2 + card_common_zeros_le_of_not_dvd +
      2 * Real.log 16 + 2 * Real.log K := ⟨_, rfl⟩
  refine ⟨hg, hg0, max C1 1 * Real.exp K1, fun x hx => ?_⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = U.p x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + exists_bounded_radical_certificate ξ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖MvPolynomial.eval ξ U.Δ‖ := ⟨_, rfl⟩
  have h_lt_109 : 0 < δ := by rw [hδ, hξ]; exact norm_pos_iff.2 (hU.2.1 x hx)
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by rw [ht]; linarith [analytic_pairing_condition_holds.vector_bound_nonneg ξ]
  have h_lt_269 : 0 < t := by linarith
  have h_loc_4764 : 1 ≤ t ^ N := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have h_le_5794 : δ ≤ K * t ^ N := by
    rw [hδ, ht]; exact (exists_mvpolynomial_of_bivariate ξ ξ 0 le_rfl zero_le_one (fun j => by simp)).1
  obtain ⟨R, hR⟩ : ∃ R, R = δ / (2 * K * t ^ N) := ⟨_, rfl⟩
  have h_lt_205 : 0 < R := by rw [hR]; positivity
  have h_loc_14013 : R ≤ 1 / 2 := by
    rw [hR, div_le_iff₀ (by positivity)]; nlinarith
  have derivation_mem_2 : ∀ ζ ∈ ball ξ R, δ / 2 ≤ ‖MvPolynomial.eval ζ U.Δ‖ := by
    intro ζ hζ
    have hd : ∀ i, ‖ζ i - ξ i‖ ≤ R := fun i => by
      have := norm_le_pi_norm (ζ - ξ) i
      rw [mem_ball, dist_eq_norm] at hζ
      simp only [Pi.sub_apply] at this
      linarith
    have h1 := (exists_mvpolynomial_of_bivariate ξ ζ R h_lt_205.le (by linarith) hd).2
    have h_loc_5254 : K * (1 + exists_bounded_radical_certificate ξ) ^ N * R = δ / 2 := by
      rw [hR, ← ht]; field_simp
    have h2 := norm_sub_norm_le (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    have h3 := norm_sub_rev (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    rw [← hδ] at h2
    linarith
  obtain ⟨σ, hσ, hbij⟩ := h_exists_69 (ball ξ R) isOpen_ball (convex_ball ξ R)
    (fun ζ hζ => norm_pos_iff.1 (by linarith [derivation_mem_2 ζ hζ]))
  have hxf : x ∈ U.exists_nearby_value_with_bounded_finset ξ := ⟨hx, hξ.symm⟩
  obtain ⟨i, -, hi⟩ := (hbij ξ (mem_ball_self h_lt_205)).surjOn hxf
  have hs := hσ i
  have hgd : DifferentiableOn ℂ (g ∘ σ i) (ball ξ R) := hg _ _ hs
  have hmaps : ∀ w : ℂ, ‖w‖ < R → analytic_pairing_condition_holds.shift ξ w ∈ ball ξ R := fun w hw => by
    rw [mem_ball, dist_eq_norm, analytic_pairing_condition_holds.norm_shift_sub]; exact hw
  have hdiff : DifferentiableOn ℂ (fun w => g (σ i (analytic_pairing_condition_holds.shift ξ w))) (ball 0 R) := by
    refine hgd.comp (analytic_pairing_condition_holds.differentiable_shift ξ).differentiableOn ?_
    intro w hw; exact hmaps w (by simpa using hw)
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = a 0 + ∑ j : Fin n, a j.succ * ξ j.succ - ξ 0 := ⟨_, rfl⟩
  obtain ⟨ρ, h_lt_112, h_le_7878, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∀ w : ℂ, ‖w‖ = ρ → R / 8 ≤ ‖w - cc‖ := by
    by_cases hc : ‖cc‖ ≤ 3 * R / 8
    · refine ⟨R / 2, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le w cc; linarith
    · refine ⟨R / 4, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le cc w; rw [norm_sub_rev] at this; linarith
  obtain ⟨h_arg_13649, h_loc_13866⟩ : ∃ h_arg_13649 : ℝ, h_arg_13649 = M * Real.log t - Lr * Real.log δ := ⟨_, rfl⟩
  have h_le_2249 : 0 < max C1 1 * Real.exp (K1 + h_arg_13649) :=
    mul_pos (lt_max_of_lt_right one_pos) (Real.exp_pos _)
  have h_loc_20819 : ∀ w : ℂ, ‖w‖ = ρ →
      ‖g (σ i (analytic_pairing_condition_holds.shift ξ w))‖ ^ 2 ≤ max C1 1 * Real.exp (K1 + h_arg_13649) := by
    intro w hw
    have h_mem_2122 : analytic_pairing_condition_holds.shift ξ w ∈ ball ξ R := hmaps w (by linarith)
    obtain ⟨h_mem_1621, hpy⟩ := hs.2.2 _ h_mem_2122
    have complex_function_pairing : U.gram_form_eq_quadratic_of_sum a (σ i (analytic_pairing_condition_holds.shift ξ w)) = w - cc := by
      simp only [BoundaryClosedFlags.gram_form_eq_quadratic_of_sum, hpy, analytic_pairing_condition_holds.shift_apply_zero, analytic_pairing_condition_holds.shift_succ, hcc]
      ring
    have hDz := derivation_mem_2 _ h_mem_2122
    have h_loc_4150 : R / 8 ≤ ‖U.gram_form_eq_quadratic_of_sum a (σ i (analytic_pairing_condition_holds.shift ξ w))‖ := by rw [complex_function_pairing]; exact hρ w hw
    have h_loc_5750 : U.α (σ i (analytic_pairing_condition_holds.shift ξ w)) ≤ Real.log 3 + Real.log t := by
      have h3 := analytic_pairing_condition_holds.shift_growth_le ξ w (by linarith)
      rw [← Real.log_mul (by norm_num) (by linarith)]
      show Real.log (1 + exists_bounded_radical_certificate (U.p (σ i (analytic_pairing_condition_holds.shift ξ w)))) ≤ _
      rw [hpy, ht]
      exact Real.log_le_log
        (by linarith [analytic_pairing_condition_holds.vector_bound_nonneg (analytic_pairing_condition_holds.shift ξ w)]) h3
    have h_loc_4094 := hA _ h_mem_1621
    simp only at h_loc_4094
    rw [hpy, ← hK0] at h_loc_4094
    have h_loc_2486 := integral_finset _ h_mem_1621
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, norm_mul, norm_pow,
      hpy] at h_loc_2486
    set ReductionBounds := ‖MvPolynomial.eval (analytic_pairing_condition_holds.shift ξ w) U.Δ‖ with h_arg_3596
    set F := ‖U.gram_form_eq_quadratic_of_sum a (σ i (analytic_pairing_condition_holds.shift ξ w))‖ with h_loc_13165
    set G := ‖g (σ i (analytic_pairing_condition_holds.shift ξ w))‖ with h_loc_7129
    set h_loc_2203 := U.α (σ i (analytic_pairing_condition_holds.shift ξ w)) with h_arg_8404
    set h_loc_10192 := φ (σ i (analytic_pairing_condition_holds.shift ξ w)) with h_arg_12792
    have level_ne_one : Real.log (δ / 2) ≤ Real.log ReductionBounds := Real.log_le_log (by positivity) hDz
    have exc_100 : Real.log (δ / 2) = Real.log δ - Real.log 2 := Real.log_div h_lt_109.ne' two_ne_zero
    have h_loc_12444 : Real.log (R / 8) = Real.log δ - Real.log 16 - Real.log K - N * Real.log t := by
      have : R / 8 = δ / (16 * K * t ^ N) := by rw [hR]; field_simp; ring
      rw [this, Real.log_div h_lt_109.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) h_loc_13761.ne', Real.log_pow]
      ring
    have hp1 : (A : ℝ) * (K0 * h_loc_2203) ≤ A * (K0 * (Real.log 3 + Real.log t)) := by gcongr
    have hp2 : (c : ℝ) * h_loc_2203 ≤ c * (Real.log 3 + Real.log t) := by gcongr
    have hp3 : (A : ℝ) * Real.log (δ / 2) ≤ A * Real.log ReductionBounds := by gcongr
    have key : h_loc_10192 + c * h_loc_2203 ≤ K1 + h_arg_13649 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) := by
      rw [hK1, h_loc_13866, hM, hLr, h_loc_12444]
      rw [exc_100] at hp3 ⊢
      nlinarith
    have e1 : Real.exp (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) =
        (δ / 2) ^ (2 * E) * (R / 8) ^ 2 := by
      rw [Real.exp_add,
        show (2 : ℝ) * E * Real.log (δ / 2) = ((2 * E : ℕ) : ℝ) * Real.log (δ / 2) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity),
        show (2 : ℝ) * Real.log (R / 8) = ((2 : ℕ) : ℝ) * Real.log (R / 8) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (δ / 2) ^ (2 * E) * (R / 8) ^ 2 ≤ ReductionBounds ^ (2 * E) * F ^ 2 := by gcongr
    have spe_100 : C1 * Real.exp (h_loc_10192 + c * h_loc_2203) ≤
        max C1 1 * Real.exp (K1 + h_arg_13649 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 key) (Real.exp_pos _).le
        (lt_max_of_lt_right one_pos).le
    rw [Real.exp_add (K1 + h_arg_13649), e1] at spe_100
    have hP : 0 < ReductionBounds ^ (2 * E) * F ^ 2 := by
      have : 0 < F := by linarith
      have : 0 < ReductionBounds := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hP
    calc G ^ 2 * (ReductionBounds ^ (2 * E) * F ^ 2) = (ReductionBounds ^ E * (F * G)) ^ 2 := by ring
      _ ≤ C1 * Real.exp (h_loc_10192 + c * h_loc_2203) := h_loc_2486
      _ ≤ _ := spe_100
      _ ≤ max C1 1 * Real.exp (K1 + h_arg_13649) * (ReductionBounds ^ (2 * E) * F ^ 2) := by
        rw [mul_assoc]; gcongr
  have h_lt_505 : ρ ≠ 0 := h_lt_112.ne'
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => g (σ i (analytic_pairing_condition_holds.shift ξ w)))
    (U := ball (0 : ℂ) ρ) isBounded_ball
    (DifferentiableOn.diffContOnCl (hdiff.mono (by
      rw [closure_ball _ h_lt_505]; exact closedBall_subset_ball h_le_7878)))
    (C := Real.sqrt (max C1 1 * Real.exp (K1 + h_arg_13649))) (fun z hz => by
      rw [frontier_ball _ h_lt_505, mem_sphere_zero_iff_norm] at hz
      exact (Real.le_sqrt (norm_nonneg _) h_le_2249.le).2 (h_loc_20819 z hz))
    (subset_closure (mem_ball_self h_lt_112))
  simp only [analytic_pairing_condition_holds.shift_zero_2, hi] at hm
  have hfin := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [Real.sq_sqrt h_le_2249.le] at hfin
  have hχ : (M • U.α + (-Lr / 2) • analytic_pairing_condition_holds.boundary_weight U) x = h_arg_13649 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, analytic_pairing_condition_holds.log_discriminant_eq, h_loc_13866, ht, hδ,
      hξ]
    unfold BoundaryClosedFlags.α
    ring
  rw [hχ, mul_assoc, ← Real.exp_add]
  exact hfin

end w_arith.PolynomialLinearAlgebra_1.Count_1
