import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

private theorem exists_right_inverse_matrix {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : matrix_row_condition φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have wed_100 : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [wed_100]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem weight_eq_sum_mul_matrix {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : weight_map_compatible φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [gram_form_eq_quadratic_of_sum, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem lifted_basis_of_mul_left {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (witt_vector_ring p)) (N : Matrix 𝒜 𝒜' (witt_vector_ring p)) (h : IntegralDifferentialBasis (M * N)) : IntegralDifferentialBasis M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold IntegralDifferentialBasis at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem map_int_mul_eq_one {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have is_unit_of_matrix_base_change := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at is_unit_of_matrix_base_change
  rw [← is_unit_of_matrix_base_change, h]
  simp

private def valuation_model_of_spanning_family (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem surjective_of_matrix_right_inverse (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (valuation_model_of_spanning_family q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, map_int_mul_eq_one h, Matrix.one_mulVec]

private theorem residue_series_coe (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    valuation_model_of_spanning_family q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [valuation_model_of_spanning_family, Matrix.mulVec, dotProduct]

private theorem valuation_model_apply (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : valuation_model_of_spanning_family q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [valuation_model_of_spanning_family, Matrix.mulVec, dotProduct]

private theorem weight_compatible_matrix {A : MaskedCoefficientBounds} (P : A.IntegralFieldRealization) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.Pol_101} {w' : σ → 𝒜' → A.Pol_101} (h : weight_map_compatible φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → witt_vector_ring P.1) := by
  ext α l'
  simp [Matrix.mul_apply, weight_eq_sum_mul_matrix h hL α l', map_sum]

theorem number_field_measure_bound : prime_arithmetic_hypothesis_1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_arg_12682, -, -, -, -, -, -, residue_pair_value_1, h_loc_24619, h_loc_18302, -, -, h_arg_5134,
    h_loc_15387, -, h_loc_13884, -, -, -, -⟩ := w_arith.E.residue_measure_theorem
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have h_loc_10644 : ∀ (g : configuration_permutation_subgroup) (x : A.M.F), A.map_105 P (g • x) = g • A.map_105 P x :=
    fun g x => MaskedCoefficientBounds.residue_map_permute P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (h_loc_13884 _ Z E p' p hE hp')
    have h2 : dist (A.map_105 P y') (A.map_105 P y) ≤ dist y' y := by
      simpa using (MaskedCoefficientBounds.dist_map_to_residue_field_le P).dist_le_mul y' y
    linarith [dist_triangle (A.map_105 P y') (A.map_105 P y) (S.field_range_le_of_ratios_generate w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.map_105 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.map_105 P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [MaskedCoefficientBounds.map_to_residue_field_smul_2, hc.exists_nonsingular_derivative_matrix.smul _ _ _ _ hE.1 hF, MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.map_105 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.map_105 P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.map_105 P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.exists_nonsingular_derivative_matrix.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := dist_translate_scaled_sum (A.map_105 P y) (A.map_105 P y') u v
    linarith [dist_triangle (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' int_109 hoff positive_matrix_family_data
    obtain ⟨L, R, h_loc_16342, hL⟩ := exists_right_inverse_matrix positive_matrix_family_data.1
    have hW := weight_compatible_matrix P positive_matrix_family_data hL
    have hF' : projective_direction_relation P w' := by
      refine lifted_basis_of_mul_left _ (R.map (Int.cast : ℤ → witt_vector_ring P.1)) ?_
      rw [hW, Matrix.mul_assoc, map_int_mul_eq_one h_loc_16342, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' hle_121 => ?_⟩
    have hq : ∀ ω, valuation_model_of_spanning_family _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (cont_diff_at_complex_linear_apply φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [residue_series_coe]
      ext β
      simp [cont_diff_at_complex_linear_apply, hL]
    have h1 := h_loc_18302 _ Z' E' (p - p') (cont_diff_at_complex_linear_apply φ Z') (valuation_model_of_spanning_family _ L) hle_121 (surjective_of_matrix_right_inverse _ h_loc_16342) hq
    have h2 := residue_pair_value_1 _ _ _ _ _ _ h1 (h_loc_15387 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := h_loc_24619 _ _ _ _ h2 (fun α => (int_109 α).prime_power_lift_condition_reindex g) g⁻¹
    have h_loc_13196 : permute_configuration g⁻¹ (permute_configuration g Z) = Z := by
      rw [← h_arg_12682, inv_mul_cancel]
      rfl
    rw [h_loc_13196] at h3
    have h4 : dist (A.map_105 P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => valuation_model_of_spanning_family _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact valuation_model_apply _ L _ α
    have hlo_120 : (fun α => PrimeLocalAnalysis.prime_power_lift_condition_reindex g (PrimeLocalAnalysis.prime_power_lift_condition_reindex g⁻¹
        (fun ω => valuation_model_of_spanning_family ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => valuation_model_of_spanning_family _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => valuation_model_of_spanning_family ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : PrimeLocalAnalysis.siegel_uniformization_1 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [valuation_model_apply] using h1.1
    change dist (A.map_105 P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.exists_nonsingular_derivative_matrix.pull E' L _ a hle_121.1 hU hF, ← hΦ, ← hlo_120, ← hc.exists_nonsingular_derivative_matrix.modular_action_equivariance _ _ a g h3.1 hF,
      h_loc_10644, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' int_109 ⟨E₀, h_loc_16118⟩ hoff positive_matrix_family_data hs
    obtain ⟨L, R, h_loc_16342, hL⟩ := exists_right_inverse_matrix positive_matrix_family_data.1
    have hW := weight_compatible_matrix P positive_matrix_family_data hL
    have hF' : projective_direction_relation P w' := lifted_basis_of_mul_left _ (L.map (Int.cast : ℤ → witt_vector_ring P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' hle_121 => ?_⟩
    have hq : ∀ ω, valuation_model_of_spanning_family _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (cont_diff_at_complex_linear_apply φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [residue_series_coe]
      ext β
      simp [cont_diff_at_complex_linear_apply, hL]
    have h1 := h_loc_18302 _ Z E₀ p (cont_diff_at_complex_linear_apply φ Z) (valuation_model_of_spanning_family _ L) h_loc_16118 (surjective_of_matrix_right_inverse _ h_loc_16342) hq
    have h2 := h_loc_24619 _ _ _ _ h1 (fun β => (PrimeLocalAnalysis.Loc.wei_100 int_109).comp fun v => φ v β) g
    have h3 := residue_pair_value_1 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => valuation_model_of_spanning_family _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact valuation_model_apply _ L _ α
    have hU : PrimeLocalAnalysis.siegel_uniformization_1 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [valuation_model_apply] using h1.1
    have h_loc_15793 : dist (A.map_105 P (g • y))
        (S.ξ P.1 (fun α => PrimeLocalAnalysis.prime_power_lift_condition_reindex g fun ω => valuation_model_of_spanning_family _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.exists_nonsingular_derivative_matrix.modular_action_equivariance _ _ a g h1.1 hF', hΦ, hc.exists_nonsingular_derivative_matrix.pull E₀ L _ a h_loc_16118.1 hU hF', ← hW, h_loc_10644,
        _root_.dist_smul]
      exact hR E₀ h_loc_16118
    have orbit_height := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 hle_121.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg hle_121.2
    have exh_100 : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.residue_polynomial_1 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(PrimeLocalAnalysis.H fun ω =>
        PrimeLocalAnalysis.prime_power_lift_condition_reindex g (fun ω => valuation_model_of_spanning_family _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.residue_polynomial_1)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := h_arg_5134 _ Z' _ E' (p + p') p'' h3 hle_121 hs α
      have abv_100 := mul_le_mul_of_nonneg_left exh_100 (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have h_loc_13279 := orbit_height.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.map_105 P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h_loc_15793 h_loc_13279
      _ = _ := by
        rw [SubobjectIntervalQuotient.exists_uniform_approximation_exponent]
        ring

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
