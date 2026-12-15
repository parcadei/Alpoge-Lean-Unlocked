import P.ArithmeticPolynomialConditionOfParts_M50774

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
