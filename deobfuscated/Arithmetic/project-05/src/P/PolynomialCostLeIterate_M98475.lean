module
public import P.PairedIntegralsEqDiagonal_M72369
import P.Jump_M35996
import P.EffectiveFormBoundMono_M06258
import P.EffectiveFormBoundMono_M13607

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds
open w_arith.V.EffectiveForm_1 w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.AnalyticLocalSection

private theorem algebraic_size_indicator {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) (p : Prop) [Decidable p] :
    Alg_102 g y (if p then 1 else 0) := by
  split_ifs
  · refine ⟨MvPolynomial.X none + MvPolynomial.C (-1), fun h => ?_, ?_, by simp⟩
    · have := congrArg (MvPolynomial.eval 0) h
      simp at this
    · exact bombieri_lang_height_conjecture_1.effective_form_bound_mono hg (bombieri_lang_height_conjecture_1.bounded_add_2 (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
        (bombieri_lang_height_conjecture_1.bounded_int_const (by norm_num)))
  · exact ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _,
      bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _), by simp⟩

private theorem linear_independent_of_dual_derivations (X : AnalyticLocalSection) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ X.K X.K => d (X.T j)) hc
  simpa [X.dual] using h

private theorem derivation_family_of_genus (expansion : weighted_order_bound.directional_derivative_nonneg_criterion.arithmetic_field_extension_condition) (X : AnalyticLocalSection) {g : ℕ} (hg : 2 ≤ g) :
    X.rational_derivation_family_condition g X.D := by
  refine ⟨⟨X.vertical, linear_independent_of_dual_derivations X, fun a i => ?_⟩, fun a b => ?_⟩
  · rw [X.dual]
    exact algebraic_size_indicator _ hg _
  · have h0 : ⁅X.D a, X.D b⁆ = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ ⁅X.D a, X.D b⁆ fun x hx => by
        simp [Derivation.commutator_apply, X.vertical _ x hx]]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Derivation.commutator_apply, X.dual, apply_ite]
    rw [h0]
    exact Submodule.zero_mem _

private theorem paired_integrals_nonneg (E : Finset Nat.Primes) : 0 ≤ paired_integrals_eq_diagonal E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)

private theorem polynomial_cost_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : 8 * (g + 1) ≤ G^[3] g :=
  hG.mat_101 (i := 2) (by have := hG.thousand_le_majorant g; omega) (by have := hG.add_le_iterate_succ_of_le_iterate_2 2 g; omega)

private theorem local_log_height_sum_bound {G H G' : ℕ → ℕ} (hG : Num_100 G) (hH : Num_100 H) (hGH : ∀ b, G^[99] b ≤ H b)
    (h_loc_3050 : ∀ b, H^[99] b ≤ G' b) (g : ℕ) : 2 * (g + 1) * G (8 * (g + 1)) ≤ G' g := by
  have h3 := polynomial_cost_le_iterate hG g
  have h4 : G (8 * (g + 1)) ≤ G^[4] g := hG.apply_le_iterate_succ h3
  have h_loc_2751 : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 3) (by omega) (by norm_num)
  have h5 := hG.mat_101 h_loc_2751 h4
  calc 2 * (g + 1) * G (8 * (g + 1)) ≤ G^[99] g := hG.up h5 (by norm_num)
    _ ≤ H g := hGH g
    _ ≤ H^[99] g := hH.up (i := 1) le_rfl (by norm_num)
    _ ≤ G' g := h_loc_3050 g

theorem number_field_polynomial_criterion_41 : height_growth_condition_4 := by
  intro mono expansion n G G₁ H G' hA values dichotomy step below X E Φ g J hs hle_126 hΦ
  have hs : X.s ≤ n := hs
  have hG : Num_100 G := hA.1.1
  have hH : Num_100 H := hA.2.2.1
  have hGH : ∀ b, G^[99] b ≤ H b := fun b => (hA.1.2 b).trans (hA.2.1 b)
  have h_loc_3050 : ∀ b, H^[99] b ≤ G' b := hA.2.2.2
  obtain ⟨-, -, g', hg', h_loc_11949, -⟩ := id hle_126
  have hg₂ : g ≤ 8 * (g + 1) := by omega
  have h_le_2285 : X.ArithmeticScaleConditions (8 * (g + 1)) (G (8 * (g + 1))) J :=
    iterated_growth_comparison X mono values hG hg₂ (polynomial_cost_le_iterate hG g)
      (fun b _ => (hG.iterate_le_size_add_mul (by norm_num) le_rfl).trans
        ((hGH b).trans ((hH.up (i := 1) le_rfl (by norm_num)).trans (h_loc_3050 b)))) hle_126
  have hΦ₂ := prime_power_fiber_scaling_mono X hΦ hg₂
  have hD := derivation_family_of_genus expansion X (g := 8 * (g + 1)) (by omega)
  have h_le_3117 : (2 * (g + 1) * G (8 * (g + 1)) : ℝ) ≤ J := by
    have h1 : 2 * (g + 1) * G (8 * (g + 1)) ≤ 2 * (g' + 1) * G (8 * (g' + 1)) :=
      Nat.mul_le_mul (by omega) (hG.1 (by omega))
    have h2 := (h1.trans (local_log_height_sum_bound hG hH hGH h_loc_3050 g'))
    exact (by exact_mod_cast h2 : ((2 * (g + 1) * G (8 * (g + 1)) : ℕ) : ℝ) ≤ G' g').trans h_loc_11949.1 |>.trans_eq'
      (by push_cast; ring)
  have differential_eq : (2 : ℝ) ≤ G (8 * (g + 1)) := by exact_mod_cast (hG.add_two_le_majorant_1 _).trans' (by omega)
  have blo_104 : 0 < J := by nlinarith
  have h_loc_18941 := paired_integrals_nonneg E
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rcases dichotomy X E Φ X.s (8 * (g + 1)) X.D (paired_integrals_eq_diagonal E + J / (2 * (g + 1))) J h_le_2285 hΦ₂ hD.1 with complex_function_pairing | hbasis
  · exfalso
    have h_loc_18751 : X.Wro_100 H (8 * (g + 1)) J :=
      mono H G' X g (8 * (g + 1)) 3 J hH hg₂ (polynomial_cost_le_iterate hH g)
        (fun b _ => (hH.iterate_le_size_add_mul (by norm_num) le_rfl).trans (h_loc_3050 b)) hle_126
    obtain ⟨X', Φ', r', g₁, v', hr', hg₁, h_lt_575, h_analytic_55, hv', hex⟩ :=
      step X E Φ X.s (8 * (g + 1)) X.D (paired_integrals_eq_diagonal E + J / (2 * (g + 1))) J h_loc_18751 hΦ₂ hD
        (by have : 0 ≤ J / (2 * (g + 1)) := by positivity
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (g + 1)) blo_104.le]) complex_function_pairing
    have h1 := below X' E Φ' r' g₁ v' J (by omega) h_lt_575 h_analytic_55 hv'
    have h0 : X.exists_large_parameter_threshold E Φ X.D = 0 := sub_self _
    have hs1 : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have hΛ : 0 ≤ paired_integrals_eq_diagonal E + J / (2 * (g + 1)) := by positivity
    rw [h0, min_eq_left (by nlinarith)] at hex
    have h_mem_1959 : (8 * (g + 1) : ℝ) ≤ g₁ := by exact_mod_cast hg₁
    have ha : J / (g₁ + 1) ≤ J / (8 * (g + 1)) := div_le_div_of_nonneg_left blo_104.le (by positivity) (by linarith)
    have hb : J / ((8 * (g + 1) : ℕ) + 1) ≤ J / (8 * (g + 1)) :=
      div_le_div_of_nonneg_left blo_104.le (by positivity) (by push_cast; linarith)
    have hc : J / (2 * (g + 1)) = 4 * (J / (8 * (g + 1))) := by field_simp; ring
    have hd : 0 < J / (8 * (g + 1)) := by positivity
    linarith
  · refine derivation_bound_condition_mono X hbasis ?_
    have hc : J / (g + 1) = 2 * (J / (2 * (g + 1))) := by field_simp
    have hl : (G (8 * (g + 1)) : ℝ) ≤ J / (2 * (g + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

end w_arith.V.EffectiveHeightBounds
