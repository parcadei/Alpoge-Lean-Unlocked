module

public import P.MaxEntryValuationLtInverseBound_M66888
public import P.BoundedPowerSeriesSubring_M72769

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop} {D OrthogonalMatrixSplitting X : Type} [Fintype D] [Fintype OrthogonalMatrixSplitting] [Fintype X]

lemma card_compatibility_indices : card (ArithmeticCompatibility D OrthogonalMatrixSplitting) = 2 * (card D * card D) + card OrthogonalMatrixSplitting := by
  simp [ArithmeticCompatibility]

lemma presentation_card_le_subring_card : card (bounded_power_series_subring D OrthogonalMatrixSplitting) + card (PairedRepresentationBounds D OrthogonalMatrixSplitting) = 640 * card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) ∧
    card (PairedRepresentationBounds D OrthogonalMatrixSplitting) ≤ card (bounded_power_series_subring D OrthogonalMatrixSplitting) := by
  have h := Fintype.card_of_bijective (compatibility_map_bijective (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting))
  rw [Fintype.card_sum, Fintype.card_sum] at h
  have e : card (bounded_power_series_subring D OrthogonalMatrixSplitting) = card (finite_pair_index_1 D OrthogonalMatrixSplitting) * 640 + card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * 1279 := by
    rw [Fintype.card_congr ((Equiv.sumSigmaDistrib fun q : finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting =>
      Fin (q.elim (fun _ => 640) fun _ => 1279)).trans
      ((Equiv.sigmaEquivProd (finite_pair_index_1 D OrthogonalMatrixSplitting) (Fin 640)).sumCongr
        (Equiv.sigmaEquivProd (PairedRepresentationBounds D OrthogonalMatrixSplitting) (Fin 1279)))),
      Fintype.card_sum, Fintype.card_prod (finite_pair_index_1 D OrthogonalMatrixSplitting), Fintype.card_prod (PairedRepresentationBounds D OrthogonalMatrixSplitting), Fintype.card_fin,
      Fintype.card_fin]
  omega

private lemma eventually_residue_bound_five {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  obtain ⟨q, hq⟩ : ∃ q, q = d * d := ⟨_, rfl⟩
  have tan_101 : 0 < q := hq ▸ Nat.mul_pos hd hd
  have h1 : 4 * q < 2 ^ (Nat.log 2 (4 * q) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 := Nat.pow_log_le_self 2 (by omega : 4 * q ≠ 0)
  rw [pow_succ] at h1
  rw [← hq]
  refine ⟨Nat.log 2 (4 * q) + 1, 2 ^ Nat.log 2 (4 * q) * 2 - 2 * q, ?_⟩
  rw [pow_succ]
  omega

section Count
variable (h_loc_9582 : card (ArithmeticCompatibility D OrthogonalMatrixSplitting) ≤ 8 * (card D * card D)) (h2 : card (ArithmeticCompatibility D OrthogonalMatrixSplitting) ≤ 2 * card OrthogonalMatrixSplitting)

include h_loc_9582 in
lemma scaled_card_subring_le_pow : 40960 * card (bounded_power_series_subring D OrthogonalMatrixSplitting) ≤ (40960 * card D) ^ 5 := by
  have h := (presentation_card_le_subring_card (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting)).1
  have : card (bounded_power_series_subring D OrthogonalMatrixSplitting) ≤ 640 * card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) := by omega
  simp only [Fintype.card_prod] at this
  nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul h_loc_9582 h_loc_9582), Nat.zero_le (card D ^ 5)]

include h_loc_9582 h2 in
lemma card_compatibility_pair_bound :
    (card (bounded_power_series_subring D OrthogonalMatrixSplitting) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) := by
  have h := (presentation_card_le_subring_card (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting)).1
  have hk : card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) ≤ 16 * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) := by
    simp only [Fintype.card_prod]
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul h_loc_9582 h2)]
  rify at h hk
  rw [show (1 - 4 * (40960 : ℝ)⁻¹) * 640 = 640 - 1 / 16 by norm_num]
  linarith

end Count

private lemma paired_weight_ratio {log_growth_bound_1 s : ℕ} {π : D → Equiv.Perm X} (h : mem_valuation_relation_of_basis_power log_growth_bound_1 s π) :
    mem_valuation_relation_of_basis_power log_growth_bound_1 s fun k : bounded_power_series_subring D OrthogonalMatrixSplitting => abs_sum_le_of_forall_le π k.1 true * (abs_sum_le_of_forall_le π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  have polynomial_growth_of_matrix_bounds : ∀ l : ArithmeticCompatibility D OrthogonalMatrixSplitting, exists_product_coeff_of_bounded_degree π l ∈ FilteredCoefficientConditions e := by
    rintro (l | l)
    exacts [hπ _, one_mem _]
  have hvs : ∀ (q : finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting) b, abs_sum_le_of_forall_le π q b ∈ FilteredCoefficientConditions e := by
    rintro (k | g) (_ | _)
    exacts [polynomial_growth_of_matrix_bounds _, mul_mem (polynomial_growth_of_matrix_bounds _) (hπ _), hπ _, hπ _]
  exact ⟨Y, _, e, hY, fun k => mul_mem (hvs _ _) (inv_mem (hvs _ _))⟩

private lemma scaled_quadratic_estimate {x x' d L c : ℕ} {δ Ψ h_loc_7724 Φ measure_element : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ measure_element)
    (hΦ : x * d * Ψ ≤ Φ) (h : x' * L ^ 2 * h_loc_7724 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * h_loc_7724 ≤ (1 + δ) * Φ + (d * c : ℕ) * measure_element ^ 2 := by
  push_cast
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 := mul_le_mul_of_nonneg_left h hd
  have h2 : (1 + δ) * (x * d * Ψ) ≤ (1 + δ) * Φ := mul_le_mul_of_nonneg_left hΦ (by linarith)
  have h3 : (x' : ℝ) ^ 2 ≤ measure_element ^ 2 := pow_le_pow_left₀ x'.cast_nonneg hx 2
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd c.cast_nonneg)
  linarith

private lemma quadratic_sum_le_square {u B : ℕ} {δ Φ measure_element : ℝ} (prime_bound_le : 0 ≤ δ) (hδ : δ ≤ 1) (h_loc_24386 : 0 ≤ measure_element)
    (hX : measure_element ≤ B) (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * measure_element ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 := by
  push_cast
  have hB : (0 : ℝ) ≤ B := h_loc_24386.trans hX
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have h1 : (1 + δ) * Φ ≤ 2 * B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) (sq_nonneg (B : ℝ))]
  have h2 : (u : ℝ) * measure_element ^ 2 ≤ u * B ^ 2 := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hu (by linarith : (0 : ℝ) ≤ u + 3)) (sq_nonneg (B : ℝ)),
    sq_nonneg (B : ℝ)]

private lemma weighted_quadratic_bound {x A m u c t : ℕ} {δ y Ψ Φ measure_element : ℝ} (prime_bound_le : 0 ≤ δ) (hδ : 4 * δ ≤ 1)
    (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ) (hx : x ≤ measure_element) (hy0 : 0 ≤ y) (hy : y ≤ measure_element)
    (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * measure_element ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * measure_element ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have parabolic_automorphism_and_mul_inv : (0 : ℝ) ≤ m * c := mul_nonneg m.cast_nonneg c.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have ht' : ((u + 2 * (m * c) : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
  push_cast at ht'
  have e1 : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have e2 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [mul_nonneg prime_bound_le (mul_nonneg prime_bound_le prime_bound_le)]
  have s1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hx0 hΨ)
  have s2 := mul_le_mul_of_nonneg_left h (by nlinarith : 0 ≤ (1 + δ) * (1 - 4 * δ))
  have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul_of_nonneg_right e2 hΦ
  have determinant_product_equations_of_pos := mul_le_mul_of_nonneg_right e1 (mul_nonneg hu0 (sq_nonneg measure_element))
  have det_102 := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx0 hx) parabolic_automorphism_and_mul_inv
  have dominates_ackermann_of_graded_generators := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hy0 (hx0.trans hx)) parabolic_automorphism_and_mul_inv
  have inv_seven_mem_valuation_subring := mul_le_mul_of_nonneg_right ht' (sq_nonneg measure_element)
  have h_loc_5823 := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
  linarith

private lemma twice_card_le_of_equiv {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma scaled_card_splitting_le (hh : ∀ 𝓕 p j, hyp 𝓕 p j → commutator_eq_pairing_smul 𝓕 p j) {a : ℕ} (hL : card (ArithmeticCompatibility D OrthogonalMatrixSplitting) = 2 ^ a)
    (hL2 : 2 ≤ card (ArithmeticCompatibility D OrthogonalMatrixSplitting))
    (local_exponent_sum_sub_correction : (card (bounded_power_series_subring D OrthogonalMatrixSplitting) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting)) (c : ℕ) :
    ∃ t f, finite_pair_substitution_estimate hyp D (bounded_power_series_subring D OrthogonalMatrixSplitting) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have h_loc_2163 : card (modular_matrix_space a) = card (ArithmeticCompatibility D OrthogonalMatrixSplitting) := by rw [hL]; simp
  obtain ⟨c₁, h₁⟩ := exists_uniform_period_bound D (modular_matrix_space a) (ArithmeticCompatibility D OrthogonalMatrixSplitting) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq h_loc_2163) c hδ
  obtain ⟨c₂, h₂⟩ := star D OrthogonalMatrixSplitting c₁ hδ
  obtain ⟨t, ht⟩ : ∃ t, t = c₁ + (c₁ * c₂ + c₂) + (card D + 1) +
    (card D * c₁ + 2 * (card (bounded_power_series_subring D OrthogonalMatrixSplitting) * c₂)) + (6 + c₂ * (card D * c₁ + 3)) := ⟨_, rfl⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → modular_matrix_space a), ?_⟩
  rintro 𝒜 nR N K log_growth_bound_1 s B measure_element Φ ok hy hk sd hΦ ⟨X, _, _, π, Ψ, h_arg_4041, sym, exists_bezout_on_zero_locus, wedge_derivative_formula⟩
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    FiniteCombinatorics_1.unfold (F := Fin (2 * card D + 1) → modular_matrix_space a) sym (sd.mul_log_growth_lt_pow (c := card D) (by omega))
  have mat_110 := twice_card_le_of_equiv (by rwa [h_loc_2163]) ε
  have h_loc_24386 : (0 : ℝ) ≤ card X := (card X).cast_nonneg
  have hX' : (card X' : ℝ) * 2 ≤ card X := by exact_mod_cast mat_110
  have h_loc_22134 : (card X' : ℝ) ≤ measure_element := by linarith [(card X').cast_nonneg (α := ℝ)]
  have h_le_3836 : card X' ≤ B := by exact_mod_cast h_loc_22134.trans sd.nodes
  have h_le_1872 : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) :=
    calc c₂ * (c₁ * (K + 1) + 1) ≤ (c₁ * c₂ + c₂) * (K + 1) := by nlinarith [Nat.zero_le (c₂ * K)]
      _ ≤ t * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h_loc_7724, ns', h_arg_4487⟩ :=
    h₁ 𝒜 X X' π π' ε v nR N K B Ψ lift exists_bezout_on_zero_locus (sd.mul_succ_lt_capacity (by omega)) (wedge_derivative_formula.trans hΦ)
  have hA : card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) = card D * (card (ArithmeticCompatibility D OrthogonalMatrixSplitting) * card (ArithmeticCompatibility D OrthogonalMatrixSplitting)) := by
    simp only [Fintype.card_prod]
  have sum_vanishes_iff_on_uniqueness_sets := scaled_quadratic_estimate (d := card D) hδ.le h_loc_22134 wedge_derivative_formula h_arg_4487
  have tb := quadratic_sum_le_square (u := card D * c₁) hδ.le (by norm_num) (by linarith) sd.nodes hΦ
  have s₁ := h₂ 𝒜 X' π' nR (N + 6 * B) (c₁ * (K + 1)) ((card D * c₁ + 2) * B) h_loc_7724 ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) ns' (lt_of_le_of_lt h_le_1872 sd.load)
    (by rw [hA]; exact sum_vanishes_iff_on_uniqueness_sets.trans tb)
    sd.witt_substitution_bound (sd.mul_vanishing_bound_le_capacity (Nat.mul_le_mul (by omega) h_le_3836) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := paired_weight_ratio (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), hc⟩,
    (s₁.valuation_bound_polynomial_eval (Equiv.refl _)).mono (by omega) ?_ ?_ h_le_1872 le_rfl, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h_le_3836)) _
  · have h1 : c₂ * ((card D * c₁ + 2) * B + card X') ≤ c₂ * (card D * c₁ + 3) * B :=
      calc _ ≤ c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
        _ = _ := by ring
    have h2 : (6 + c₂ * (card D * c₁ + 3)) * B ≤ t * B := Nat.mul_le_mul_right _ (by omega)
    have h3 : (6 + c₂ * (card D * c₁ + 3)) * B = 6 * B + c₂ * (card D * c₁ + 3) * B := by ring
    omega
  · exact weighted_quadratic_bound (u := card D * c₁) hδ.le (by norm_num) ns'.nonneg_of_invariant_approximation
      (le_trans (mul_nonneg (by positivity) exists_bezout_on_zero_locus.nonneg_of_invariant_approximation) wedge_derivative_formula) h_loc_22134 (by positivity)
      (sd.sum_lattice_height_sq_le (by omega)) local_exponent_sum_sub_correction (by omega) (by rw [hA]; exact sum_vanishes_iff_on_uniqueness_sets)

lemma exists_bounded_finite_model (hh : ∀ 𝓕 p j, hyp 𝓕 p j → commutator_eq_pairing_smul 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) :
    ∃ σ, 0 < card (bounded_power_series_subring D (Fin σ)) ∧ 40960 * card (bounded_power_series_subring D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, finite_pair_substitution_estimate hyp D (bounded_power_series_subring D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, h1, h2, h3⟩ := eventually_residue_bound_five hD
  have hL : card (ArithmeticCompatibility D (Fin σ)) = 2 ^ a := by rw [card_compatibility_indices, Fintype.card_fin, h1]
  have h_loc_9582 : card (ArithmeticCompatibility D (Fin σ)) ≤ 8 * (card D * card D) := hL ▸ h2
  have h2' : card (ArithmeticCompatibility D (Fin σ)) ≤ 2 * card (Fin σ) := by rw [hL, Fintype.card_fin]; exact h3
  have hL2 : 2 ≤ card (ArithmeticCompatibility D (Fin σ)) := by
    have := Nat.mul_pos hD hD
    rw [card_compatibility_indices]; omega
  have hP : 0 < card (D × ArithmeticCompatibility D (Fin σ) × ArithmeticCompatibility D (Fin σ)) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_pos hD (Nat.mul_pos (by omega) (by omega))
  obtain ⟨h4, h5⟩ := presentation_card_le_subring_card (D := D) (OrthogonalMatrixSplitting := Fin σ)
  exact ⟨σ, by omega, scaled_card_subring_le_pow h_loc_9582, fun c => scaled_card_splitting_le hh hL hL2 (card_compatibility_pair_bound h_loc_9582 h2') c⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
