module
public import P.IntegralMatrixWitness_M46906

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveForm_1.FiniteIndexData
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

private theorem is_monotone_majorant.quartic_le_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

private theorem is_monotone_majorant.mul_four_le_mul_of_zero_or_le {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := hG.quartic_le_majorant x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

private theorem effective_form_bound_mono {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem weight_filtration_mono_nat {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    weight_filtration_1 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_filtration_1 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem witt_associated_submodule_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (h : k ≤ k') :
    associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_filtration_mono_nat h))

private theorem witt_polynomial_comparison {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α}
    {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_173, h_le_5420, hH⟩ := h
  refine ⟨𝒳, h1.trans (weight_filtration_mono_nat hk), h2, fun Q hQ => ?_, H, h_ne_zero_173, h_le_5420,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_associated_submodule_mono _ hk) _) (weight_filtration_mono_nat hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weight_filtration_mono_nat hk hB,
    SetLike.le_def.1 (mul_le_mul' (witt_associated_submodule_mono _ hk) (weight_filtration_mono_nat hk)) hB'⟩

private theorem estimate_of_arithmetic_coordinate_bounds {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : ArithmeticCoordinateBounds den num k ρ J c z τ M) (hk : k ≤ k') (blo_104 : 0 ≤ J) :
    ArithmeticCoordinateBounds den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  det_den_ne_zero := h.det_den_ne_zero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) blo_104)⟩

private theorem one_le_number_field_log_bound_2 (F : Type) [Field F] [NumberField F] : 1 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [w_arith.translated_modular_norm.number_field_log_bound]
  linarith

theorem prime_bound_of_siegel_step : prime_bound_of_siegel_step_1 := by
  intro a G G' exists_square_parameter_configuration witt_bound_of_growth_duality bound model_lifting_principles_1 γ α β σ _ _ _ _ den num e u n k d κ g Q r hσ hn hk hg
    hden hnum hr
  classical
  have hG := exists_square_parameter_configuration.1
  have hmono := hG.1
  have h_loc_1758 := (bound γ α den g hden).1
  have h_loc_6076 := fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_loc_5765⟩ := witt_bound_of_growth_duality n g hn
  set A : ℕ := k * (d * k * t + 1) with hA
  obtain ⟨E, k', h_loc_8860, hk'⟩ := h_loc_5765 k κ A
  set integral_and_residue_independent : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + d + A + A + κ + E + card γ + card α + card β + card σ ≤ integral_and_residue_independent := by
    omega
  obtain ⟨ρ, hρ, h_loc_3471⟩ := model_lifting_principles_1 γ α β σ den num e u n (max k k') d A A κ E integral_and_residue_independent Q r hσ hn hsize
    (effective_form_bound_mono hden (by omega)) (fun l => effective_form_bound_mono (hnum l) (by omega)) hr
  have hg1 : 2 * g ≤ G g := by have := hG.mul_four_le_mul_of_zero_or_le g; omega
  have height_pair_one : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hg2 : g ≤ G (G g) := by
    have h1 := hG.mul_four_le_mul_of_zero_or_le g
    have h2 := hG.mul_four_le_mul_of_zero_or_le (G g)
    omega
  have complex_derivative_eq : A ≤ G (G (G g)) := by
    refine le_trans ?_ (hG.quartic_le_majorant _)
    have valuation_condition_of_analytic_hypotheses : k ≤ G (G g) := by omega
    have has_deriv_at_linear_mul_difference : d ≤ G (G g) := by omega
    have h1 : d * k * t ≤ G (G g) * G (G g) * G (G g) :=
      Nat.mul_le_mul (Nat.mul_le_mul has_deriv_at_linear_mul_difference valuation_condition_of_analytic_hypotheses) height_pair_one
    have h2 : A ≤ G (G g) * (G (G g) * G (G g) * G (G g) + 1) :=
      Nat.mul_le_mul valuation_condition_of_analytic_hypotheses (by omega)
    refine h2.trans ?_
    set y := G (G g)
    nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
  have hg3 : g ≤ G (G (G g)) := hg2.trans (by have := hG.mul_four_le_mul_of_zero_or_le (G (G g)); omega)
  have h_le_1526 : E + k' ≤ G (G (G (G (G g)))) := by
    refine h_loc_8860.trans (hmono ?_)
    have := hG.mul_four_le_mul_of_zero_or_le (G (G (G g)))
    omega
  have h_le_2200 : integral_and_residue_independent ≤ G (G (G (G (G (G g))))) := by
    have h4 := hG.mul_four_le_mul_of_zero_or_le (G (G (G g)))
    have h5 := hG.mul_four_le_mul_of_zero_or_le (G (G (G (G g))))
    have abv_100 := hG.mul_four_le_mul_of_zero_or_le (G (G (G (G (G g)))))
    omega
  have polynomial_matrix_identity_2 : G integral_and_residue_independent ≤ G' g := by
    refine (hmono h_le_2200).trans ?_
    refine le_trans ?_ (exists_square_parameter_configuration.2 g)
    have h_loc_9582 := hG.mul_four_le_mul_of_zero_or_le (G (G (G (G (G (G (G g)))))))
    have h7 := hG.mul_four_le_mul_of_zero_or_le (G (G (G (G (G (G g))))))
    have h_loc_102 := hG.mul_four_le_mul_of_zero_or_le (G (G (G (G (G (G (G (G g))))))))
    have field_condition_of_matrix_valuation : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [field_condition_of_matrix_valuation]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G integral_and_residue_independent := by positivity
  have h_lt_505 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) polynomial_matrix_identity_2) h_lt_505.le), ?_⟩
  intro F _ _ hd J γ' c z τ M hP hγ hnorm extended_function_family
  have blo_104 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((one_le_number_field_log_bound_2 F).trans hP.discr)) h_lt_505.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (Real.log_nonneg (le_max_left _ _)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_loc_3471 F hd J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (estimate_of_arithmetic_coordinate_bounds hP (le_max_left _ _) blo_104.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (A : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_loc_18412 s h_loc_15074
    exact witt_polynomial_comparison (hk' p (PrimeLocalAnalysis.padic_matrix_set_transform p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (h_loc_1758 _ _) (fun l => h_loc_6076 l _ _) h_loc_15074
      hτ (extended_function_family p (lt_of_le_of_lt (le_max_left _ _) hp) h_loc_18412 s)) (le_max_right _ _)

end w_arith.V.CoprimeSumHypotheses
