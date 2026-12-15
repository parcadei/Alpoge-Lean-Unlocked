import P.BihomogeneousComplexityBounds_M40798
import P.LogResidueNormLe_M20621
import P.PolynomialHeightCondition_M25800

noncomputable section
namespace w_arith.RelativeForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open Fintype (card)

private theorem add_two_le_majorant_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem mul_sq_mul_le_fourth_pow {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem uni_113 {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := add_two_le_majorant_1 hS.1 y
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (add_two_le_majorant_1 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (mul_sq_mul_le_fourth_pow hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem le_of_siegel_generator_step {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G') (y : ℕ) : G y ≤ G' y := by
  have h := uni_113 hS y
  nlinarith

private theorem auxiliary_index_card_le {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have prime_measure_eq_4 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have spe_100 : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [spe_100]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have finite_prime_condition_of_max_valuation_diff : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [finite_prime_condition_of_max_valuation_diff, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem packing_bound_le_pow_two {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (auxiliary_index_card_le hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (uni_113 hS y)))

private theorem log_residue_norm_zero (F : Type) [Field F] [NumberField F] : log_residue_norm (0 : 𝓞 F) = 0 := by
  simp [log_residue_norm, w_arith.derivation_finset_prod]

theorem number_field_polynomial_condition_proof : bihomogeneous_number_field_polynomial_condition := by
  intro h_loc_23921 a G G' hS h_loc_14243 ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_arg_14383
  set b := y + k with h_arg_11181
  set c := 4 * k with h_arg_3144
  have hc : 0 < c := by omega
  have residue_matrix_finset_property : k ≤ b := by omega
  have h_le_8571 : k ≤ c * b := residue_matrix_finset_property.trans (Nat.le_mul_of_pos_left b hc)
  have hlo_123 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := packing_bound_le_pow_two hS hk
  set Q : ℕ := (c * b + 2) ^ G y with h_arg_4172
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M exists_bounded_automorphy_factor_1 hz hr hg hM h_loc_9014
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, h_loc_11455⟩ := h_loc_23921 F
  have coefficient_norm_4 : 1 ≤ number_field_bound (G y) F := (h_loc_11455 (G y)).1
  have hmono : number_field_bound (G y) F ≤ number_field_bound (G' y) F := (h_loc_11455 (G y)).2.2 _ (le_of_siegel_generator_step hS y)
  have h_loc_11438 := scale _ exists_bounded_automorphy_factor_1
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have h_loc_16021 : 0 < J := by linarith
  have val_151 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [h_arg_3144]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_le_2654 : J ≤ c * J := by nlinarith
  have h_loc_1268 : (k : ℝ) ≤ b := by exact_mod_cast residue_matrix_finset_property
  have h_loc_5254 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have h_le_2507 : ((c * b + 2 : ℕ) : ℝ) ^ G y * number_field_bound (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [h_arg_4172]; push_cast; ring
    rw [e]
    nlinarith
  have hC := h_loc_14243 F ι κ n s y (c * b) (c * J) le_rfl hlo_123 hn (by exact_mod_cast h_le_2507)
  obtain ⟨p, hp, σ, h_loc_18412, hkp, h_loc_13536⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_le_8571, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ lie_hom_of_commutator ((r i).coeff a) := w_arith.translated_modular_norm.integer_invariant_nonneg _
      have h2 : (Q : ℝ) * lie_hom_of_commutator ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans h_le_2654)
    (fun j hj => by
      obtain ⟨hg1, h_ne_zero_669, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_le_8571, fun h0 => ?_, div_nonneg h_ne_zero_669 hcpos.le, ?_⟩
      · rw [h0, log_residue_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (log_residue_norm (z (u j)) / (c * J)) =
            (g j * (log_residue_norm (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [h_loc_5254]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_loc_1268 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_loc_5254]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_le_2654 h_loc_16021.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_loc_18412, lt_of_le_of_lt h_le_8571 hkp, fun P hP =>
    h_loc_13536 P (w_arith.exists_symplectic_action_with_shift.Core.polynomial_atlas_estimate p _ n h_le_8571 hcpos _ _ γ _ s hP)⟩

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses
  w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.is_adapted_family (specialize weighted_witt_fraction_bound witt_homogeneous_certificate TwistedHolomorphicRepresentation)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open Fintype (card)

namespace prime_bound_of_siegel_step_1

theorem quartic_le_majorant_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
        (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem four_mul_le_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := quartic_le_majorant_1 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem degree_mul_scale_add_one_le_sq {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤
    (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end prime_bound_of_siegel_step_1

open prime_bound_of_siegel_step_1 w_arith.V.EffectiveForm_1.FiniteIndexData.polynomial_lift_condition in
theorem siegel_prime_bound : prime_bound_of_siegel_step_1 := by
  intro hL a G G' exists_square_parameter_configuration witt_bound_of_growth_duality bound model_lifting_principles_1 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg
      hden hnum hr
  classical
  have hG := exists_square_parameter_configuration.1
  have hmono := hG.1
  have exists_weighted_homogeneous_monic_relation : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_le_2070 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_loc_5765⟩ := witt_bound_of_growth_duality n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', h_loc_8860, hk'⟩ := h_loc_5765 k κ A
  set integral_and_residue_independent : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ integral_and_residue_independent := by omega
  obtain ⟨ρ, hρ, h_loc_3471⟩ := model_lifting_principles_1 γ α β σ den num e u n (max k k') A A κ E integral_and_residue_independent Q r hσ hn hsize
    (effective_form_bound_mono hden (by omega)) (fun l => effective_form_bound_mono (hnum l) (by omega)) hr
  have h1 := four_mul_le_majorant hG g
  have h2 := four_mul_le_majorant hG (G g)
  have h3 := four_mul_le_majorant hG (G (G g))
  have h4 := four_mul_le_majorant hG (G (G (G g)))
  have h5 := four_mul_le_majorant hG (G (G (G (G g))))
  have abv_100 := four_mul_le_majorant hG (G (G (G (G (G g)))))
  have h7 := four_mul_le_majorant hG (G (G (G (G (G (G g))))))
  have h_loc_9582 := four_mul_le_majorant hG (G (G (G (G (G (G (G g)))))))
  have h_loc_102 := four_mul_le_majorant hG (G (G (G (G (G (G (G (G g))))))))
  have height_pair_one : t ≤ G (G g) := ht.trans (hmono (by omega))
  have complex_derivative_eq : A ≤ G (G (G g)) := (degree_mul_scale_add_one_le_sq (by omega) height_pair_one).trans (quartic_le_majorant_1 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have h_le_1526 : E + k' ≤ G (G (G (G (G g)))) := h_loc_8860.trans (hmono hsum)
  have h_le_2200 : integral_and_residue_independent ≤ G (G (G (G (G (G g))))) := by omega
  have polynomial_matrix_identity_2 : G integral_and_residue_independent ≤ G' g := by
    refine (hmono h_le_2200).trans (le_trans ?_ (exists_square_parameter_configuration.2 g))
    have field_condition_of_matrix_valuation : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [field_condition_of_matrix_valuation]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G integral_and_residue_independent := by positivity
  have h_lt_505 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) polynomial_matrix_identity_2) h_lt_505.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm extended_function_family
  have blo_104 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.local_log_height)) h_lt_505.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (translated_modular_norm.integer_invariant_nonneg (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_loc_3471 F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.height_bound_composition.integral_coordinate_height_estimate hL hP (le_max_left _ _) polynomial_matrix_identity_2 blo_104.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_loc_18412 h_loc_15074
    exact witt_polynomial_comparison (hk' p (PrimeLocalAnalysis.padic_matrix_set_transform p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (exists_weighted_homogeneous_monic_relation _ _)
          (fun l => h_le_2070 l _ _) h_loc_15074 hτ
      (extended_function_family p s (lt_of_le_of_lt (le_max_left _ _) hp) h_loc_18412)) (le_max_right _ _)

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (ht)
open w_arith.V.is_adapted_family (specialize witt_homogeneous_certificate TwistedHolomorphicRepresentation IndependentTriple pol_104 CompatiblePolynomialPresentation)
open w_arith.V.EffectiveForm_1 (Bounded_1 quot_of_size_height_bound)
open w_arith.V.EffectiveForm_1.FiniteIndexData.polynomial_specialization_condition_4 (polynomial_complexity_bound_3 effective_form_bound_mono genus_condition_mono effective_coset_polynomial_bound_1)
open Fintype (card)

private theorem quadratic_le_successor_fourth_power {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem quadratic_le_eight_mul_successor_square (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem nat_cast_le_pow_of_two_le {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem power_mul_min_ge_one {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (h_loc_17569 : 1 ≤ P ^ E * ρ') (h_le_1418 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have h_ne_zero_828 : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have h_le_7061 : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (nat_cast_le_pow_of_two_le hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have h_lt_1294 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have adj_101 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ adj_101, mul_min_of_nonneg _ _ adj_101, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right h_le_7061 h_lt_1294.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left h_loc_17569 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right h_le_7061 hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right h_ne_zero_828 (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left h_le_1418 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem siegel_generator_step_of_factorization : polynomial_generation_condition := by
  intro levels conclusion scale denominator a G G' hS bounded_representation_of_valuation_tests merge presentation_relation input h_arg_12558 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn h_le_508 h_arg_10366 h_loc_17562 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have prime_bound_le : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := quadratic_le_successor_fourth_power (s := g + a) (by omega)
  obtain ⟨den, cof, num, h_arg_1545, h_loc_12969, h_loc_16654, hpres⟩ :=
    presentation_relation γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (genus_condition_mono hcover (by omega))
  obtain ⟨h_loc_384, h_loc_6318⟩ : ∃ h_loc_384 : ℕ, h_loc_384 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = polynomial_complexity_bound_3 G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, h_loc_18399, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G h_loc_384 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨polynomial_size_bound_5, h_le_8841⟩ : ∃ polynomial_size_bound_5 : ℕ, polynomial_size_bound_5 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have h_loc_9611 := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ h_loc_18399)
  rw [← h_loc_6318, ← hk', ← h_le_8841] at h_loc_9611
  have h_loc_8490 : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h_loc_9582 := quadratic_le_eight_mul_successor_square (g + a)
  obtain ⟨ρ', h_loc_21368, h_arg_723⟩ := bounded_representation_of_valuation_tests (Option γ) (IndependentTriple (σ ⊕ ν) φ) (pol_104 ζ φ) (Option σ)
    den num IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) n k' e polynomial_size_bound_5 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (effective_form_bound_mono h_arg_1545 (by omega)) (fun l => effective_form_bound_mono (h_loc_16654 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have h_le_3600 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact power_mul_min_ge_one (by linarith [Nat.cast_nonneg (α := ℝ) Q]) h_loc_21368 hδ h_loc_9611
  have h_lt_1294 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G polynomial_size_bound_5 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have h_ne_zero_1198 : (0 : ℝ) < card γ + 3 := by positivity
  have h_lt_849 : (0 : ℝ) < 4 * N + 1 := by positivity
  have h_lt_505 : 0 < ρ := by rw [hρ]; positivity
  have h_le_5827 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have h_loc_11195 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ h_ne_zero_1198).mp h1
    linarith
  have h_loc_320 : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ h_lt_849).mp h1
    linarith
  have h_le_7483 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have h_le_3772 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 prime_bound_le.le]
  refine ⟨ρ, h_le_3600, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G h_loc_384) (G polynomial_size_bound_5) (G' g) N den
    cof num δ C H r ρ ρ' hpres h_loc_17562 ?_ hN h_arg_723 ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) h_le_7483 (by omega) h_le_3772 h_lt_505 h_le_5827 h_loc_11195 h_loc_320⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e h_loc_384 den cof num hn hW hpres (by omega)
      (genus_condition_mono hcover (by omega)) (effective_form_bound_mono h_arg_1545 (by omega))
      (effective_form_bound_mono h_loc_12969 (by omega)) (fun l => effective_form_bound_mono (h_loc_16654 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ blo_104 hc ht' theta_pos_1
    have hcov := genus_condition_mono hcover (show g ≤ g + a by omega)
    have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left h_loc_16021 (by linarith)
    have h_le_3681 : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this h_loc_16021
    rw [hH]
    exact ⟨fun f i => effective_coset_polynomial_bound_1 quot (hcov.2.2.1 f i) hcov.1 hcard blo_104 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_le_3681) (theta_pos_1.trans h_le_3681),
      fun f => effective_coset_polynomial_bound_1 quot (hcov.2.2.2 f) hcov.1 hcard blo_104 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_le_3681) (theta_pos_1.trans h_le_3681)⟩

end w_arith.RelativeForm_1

end
