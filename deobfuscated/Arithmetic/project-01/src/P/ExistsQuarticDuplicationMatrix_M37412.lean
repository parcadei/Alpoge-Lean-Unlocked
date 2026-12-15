import P.RadicalModuleHypotheses_M20782
import P.ExistsQuarticDuplicationMatrix_M01800

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1
open MvPolynomial NumberField Module
open SmoothHypersurfaces_1 (arithmetic_point_condition Pol_100)
open SmoothHypersurfaces_1.PolynomialGrowth (weighted_norm_bound valuation_comap_eq_one valuation_factors_eq_one)

namespace NumberFieldValuation
variable {L : Type} [Field L] {H H' : ℝ} {x : L}

theorem mono (h : arithmetic_point_condition H x) (l : H ≤ H') : arithmetic_point_condition H' x := ⟨h.1, fun ι => (h.2 ι).trans l⟩
theorem conj (h : arithmetic_point_condition H x) (f : L →+* L) : arithmetic_point_condition H (f x) := ⟨h.1.map f.toIntAlgHom, fun ι => h.2 (ι.comp f)⟩
theorem size (h : arithmetic_point_condition H x) (l : 1 ≤ H) : Pol_100 H x := ⟨⟨1, one_pos, by simpa using l, by simpa using h.1⟩, h.2⟩

theorem den {ι : Type} [Fintype ι] {y : ι → L} {n : ℕ} (c : Fintype.card ι ≤ n) (h0 : 0 ≤ H) (h : ∀ i, Pol_100 H (y i)) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ ((1 : ℕ) + H) ^ n ∧ ∀ i, IsIntegral ℤ ((b : L) * y i) := by
  choose b exi_122 evr_100 blm_100 using fun i => (h i).1
  refine ⟨∏ i, b i, Finset.prod_pos fun i _ => exi_122 i, ?_, fun i => ?_⟩
  · rw [Nat.cast_prod, Nat.cast_one]
    calc ∏ i, (b i : ℝ) ≤ ∏ _i : ι, (1 + H) := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => by linarith [evr_100 i]
      _ = (1 + H) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) c
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    have q := (blm_100 i).nsmul e
    rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm e, ← he] at q

theorem matrix_action_inverse_cancel (combine_algebra_blocks : adjoint_quadratic_local_valuation_hypothesis) {s N : ℕ} (h : GL (Fin N) L) (w : Matrix (Fin N) (Fin N) L) (F : matrix_coordinate_polynomial s N L) :
    matrix_action_on_polynomial ((h⁻¹).val * w) (matrix_action_on_polynomial h.val F) = matrix_action_on_polynomial w F := by
  rw [(combine_algebra_blocks s N L F).2.1, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem exists_quartic_duplication_matrix (combine_algebra_blocks : adjoint_quadratic_local_valuation_hypothesis) (sh : SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition) (de : SmoothHypersurfaces_1.polynomial_relation_condition_1) (admissible_polynomial_family_estimate : number_field_valuation_bound_1) (fl : bounded_sum_intermediate_field_condition) (sf : bounded_sum_dedekind_extension_condition) (conjugate_matrix_action_bound : matrix_entry_size_of_polynomial_action)
    (ta : SublatticeShiftAndTailConditions) (sl : SearchEncodingBounds) {a : ℕ} (ha : 0 < a) (b s N n d r : ℕ) : ∃ c₂ c₃ c₄ h_loc_8047 : ℕ, ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L] (M : ℕ) (H : ℝ) (F : matrix_coordinate_polynomial s N K) (h : GL (Fin N) L), finrank ℚ L ≤ r →
      0 < M → 1 ≤ H → cone_transform_condition n d a b F → (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → valuation_polynomial_bounds n d a b O F) →
      (∀ α, arithmetic_point_condition H ((matrix_action_on_polynomial h.val (map (algebraMap K L) F)).coeff α)) → ∃ g : GL (Fin N) K, ∀ α, arithmetic_point_condition (c₂ * (H + h_loc_8047 *
        ((1 : ℕ) + c₃ * H ^ c₃) ^ (r * (N * N)) * (c₄ * H ^ c₄) * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃)) ^ c₂)
          ((matrix_action_on_polynomial g.val F).coeff α) := by
  obtain ⟨c₂, h2⟩ := sl.2 s N d
  obtain ⟨c₃, h3⟩ := conjugate_matrix_action_bound s N d r
  obtain ⟨c₄, h4⟩ := ta s N n d a b r
  obtain ⟨h_loc_8047, h5⟩ := de N r
  refine ⟨c₂, c₃, c₄, h_loc_8047, ?_⟩
  intro K L _ _ _ _ _ _ M H F h hr hM hH hF hG hT
  have h_ne_zero_173 : (0 : ℝ) ≤ H := by linarith
  have hF' : cone_transform_condition n d a b (map (algebraMap K L) F) := ((admissible_polynomial_family_estimate s N n d a b K F).2 L _).2 hF
  have hF0 : cone_transform_condition n d a b (matrix_action_on_polynomial h.val (map (algebraMap K L) F)) := (((admissible_polynomial_family_estimate s N n d a b L _).1 hF').1 h).1
  have z : ∀ p : (L ≃ₐ[K] L) × Fin N × Fin N, Pol_100 (c₃ * H ^ c₃) (((h⁻¹).val * h.val.map p.1) p.2.1 p.2.2) := by
    rintro ⟨σ, i, j⟩
    let f : L →+* L := (σ : L →+* L)
    have e0 : map f (map (algebraMap K L) F) = map (algebraMap K L) F := by
      rw [map_map]
      congr 2
      ext x
      exact σ.commutes x
    let u : GL (Fin N) L := h⁻¹ * Matrix.GeneralLinearGroup.map f h
    have map_partial_sum : u.val = (h⁻¹).val * h.val.map f := rfl
    have e1 : matrix_action_on_polynomial u.val (matrix_action_on_polynomial h.val (map (algebraMap K L) F)) = map f (matrix_action_on_polynomial h.val (map (algebraMap K L) F)) := by
      rw [map_partial_sum, matrix_action_inverse_cancel combine_algebra_blocks, ((combine_algebra_blocks s N L _).2.2.2.2.2.1 L f).1, e0]
    exact h3 L _ u H hr hH hF0.multiadditive_extension hF0.trans (fun α => ⟨size (hT α) hH, by
      rw [e1, coeff_map]
      exact size (conj (hT α) f) hH⟩) i j
  have : Module.Finite K L := Module.Finite.right ℚ K L
  obtain ⟨t, t0, t1, t2⟩ := den (n := r * (N * N)) (by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul_right _ (AlgEquiv.card_le.trans (le_trans ?_ hr))
    rw [← finrank_mul_finrank ℚ K L]
    exact Nat.le_mul_of_pos_left _ finrank_pos) (by positivity) z
  obtain ⟨D, hD, h_loc_20087, hW⟩ := h4 L _ H hr hH hF0 hT
  obtain ⟨γ, hγ⟩ := h5 K L h t (M * D) (c₃ * H ^ c₃) hr t0 (Nat.mul_pos hM hD) (fun σ i j => ⟨t2 (σ, i, j), (z (σ, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_factors_eq_one O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := sl.1 L O
    exact (sf s N n d a b L O _ 1 h ha hF.pos hF'.multiadditive_extension (((fl s N n d a b K _ F hF.multiadditive_extension).2.2
      (hG _ (valuation_comap_eq_one O _ _ (by rw [map_natCast]; exact v1)))).2.2 L O rfl)
      (by rw [Units.val_one, C_1, one_mul]; exact hW O v2)).2 rfl)
  refine ⟨γ, fun α => ((sh K _).2.2 L _).2.1 ?_⟩
  rw [← coeff_map, ((combine_algebra_blocks s N K F).2.2.2.2.2.1 L (algebraMap K L)).1, ← matrix_action_inverse_cancel combine_algebra_blocks h]
  refine (h2 L _ _ hF0.multiadditive_extension (hH.trans (le_add_of_nonneg_right (by positivity)))).1 _
    (fun α => mono (hT α) (le_add_of_nonneg_right (by positivity))) (fun i j => mono (hγ i j) ?_) α
  have h7 := mul_le_mul t1 h_loc_20087 (Nat.cast_nonneg D) (by positivity)
  have h_loc_9582 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ h_loc_8047 * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃) by positivity)
  rw [Nat.cast_mul]
  generalize (((1 : ℕ) : ℝ) + c₃ * H ^ c₃) ^ (r * (N * N)) = A at h_loc_9582 ⊢
  linarith

end NumberFieldValuation

theorem ideal_parameter_bound_of_valuation : RadicalModuleHypotheses → SmoothHypersurfaces_1.polynomial_size_local_condition → SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition → SmoothHypersurfaces_1.polynomial_relation_condition_1 → SmoothHypersurfaces_1.dedekind_factorization_property → number_field_valuation_bound_1 → bounded_sum_intermediate_field_condition → bounded_sum_dedekind_extension_condition → uniform_iterated_derivative_bound →
    matrix_entry_size_of_polynomial_action → SublatticeShiftAndTailConditions → SearchEncodingBounds → ∀ a b, 0 < a → polynomial_bound_of_iterated_derivative_bounds a b → ideal_parameter_bound a b := by
  intro k _ sh de weierstrass_polynomial admissible_polynomial_family_estimate fl sf fg conjugate_matrix_action_bound ta sl a b ha ge s N n d r
  have combine_algebra_blocks := k.matrix_action_on_polynomial
  obtain ⟨q, q0, hq⟩ := fg s N d
  obtain ⟨c₀, h0⟩ := ge s N n d r
  obtain ⟨c₁, h1⟩ := weierstrass_polynomial c₀
  obtain ⟨c₆, abv_100⟩ := sl.2 s N d
  obtain ⟨c₂, c₃, c₄, h_loc_8047, h3⟩ := NumberFieldValuation.exists_quartic_duplication_matrix combine_algebra_blocks sh de admissible_polynomial_family_estimate fl sf conjugate_matrix_action_bound ta sl ha b s N n d c₁
  have h_loc_20596 : weighted_norm_bound fun X => (c₆ : ℝ) * ((c₀ : ℝ) * ((q : ℝ) * X) ^ c₀) ^ c₆ :=
    (weighted_norm_bound.const c₆).mul (((weighted_norm_bound.const c₀).mul (((weighted_norm_bound.const q).mul weighted_norm_bound.analytic_at_matrix_of).pow c₀)).pow c₆)
  have projection_eq_of_bracket_eq_zero := (weighted_norm_bound.const c₃).mul (h_loc_20596.pow c₃)
  obtain ⟨c, hc⟩ := (weighted_norm_bound.const c₂).mul ((h_loc_20596.add (((((weighted_norm_bound.const h_loc_8047).mul (((weighted_norm_bound.const 1).add projection_eq_of_bracket_eq_zero).pow (c₁ * (N * N)))).mul
    ((weighted_norm_bound.const c₄).mul (h_loc_20596.pow c₄))).mul weighted_norm_bound.analytic_at_matrix_of).mul projection_eq_of_bracket_eq_zero)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ hr M F hM hF hG
  obtain ⟨L, _, _, _, g, hL, hS⟩ := h0 K hr (q * M) F (Nat.mul_pos q0 hM) hF fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_factors_eq_one O _ _ (natCast_mem O q) (natCast_mem O M) hO
    exact hq n a b K O F ha v1 hF (hG O v2)
  rw [Nat.cast_mul, mul_assoc] at hS
  obtain ⟨L', _, _, _, h_loc_22745, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have hX : (1 : ℝ) ≤ (M : ℝ) * |(discr K : ℝ)| := by
    have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have hc0 : (1 : ℝ) ≤ c₀ := by
    have := (finrank_pos (R := ℚ) (M := L)).trans_le hL
    exact_mod_cast this
  have hH : (1 : ℝ) ≤ c₀ * ((q : ℝ) * ((M : ℝ) * |(discr K : ℝ)|)) ^ c₀ :=
    one_le_mul_of_one_le_of_one_le hc0 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q0) hX))
  have hF' : matrix_polynomial_degree_bound d (map (algebraMap K L') F) := ((combine_algebra_blocks s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.multiadditive_extension
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : matrix_action_on_polynomial g'.val (map (algebraMap K L') F) = map (algebraMap L L') (matrix_action_on_polynomial g.val (map (algebraMap K L) F)) := by
    rw [((combine_algebra_blocks s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, h_le_1525, hT⟩ := (abv_100 L' (matrix_action_on_polynomial g'.val (map (algebraMap K L') F)) _ (((combine_algebra_blocks s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((combine_algebra_blocks s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) h_le_1525) hF hG hT
  exact ⟨γ, fun α => NumberFieldValuation.mono (hγ α) (hc _ hX).2⟩

end ProjectiveVarieties_1
