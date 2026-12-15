module
public import P.NumberFieldScalarExtension_M03944
public import P.DomainMul_M02695
public import P.RelativeMeasureFixedSubspaces_M71141
public import P.ExistsMulEqNorm_M87005

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace PrimeDecomposition
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem det_scalar_base_change_ne_zero (ω : Module.Basis D ℤ (𝓞 L)) (a : 𝓞 L) (ha : a ≠ 0) :
    (cast_int_matrix ℚ (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := by
  have hinj : Function.Injective (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))).mulVec := by
    refine base_change_mul_vec_injective ω ?_
    intro x y h
    have e : ∀ z : κ → 𝓞 L, (a • (1 : Matrix κ κ (𝓞 L))).mulVec z = a • z := fun z => by
      rw [Matrix.smul_one_eq_diagonal]
      funext i
      simp [Matrix.mulVec_diagonal]
    have h' : a • x = a • y := by rw [← e, ← e]; exact h
    exact smul_right_injective _ ha h'
  have dif_105 : (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))).det ≠ 0 := by
    intro h0
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact wed_100 (hinj (by rw [height_cons_one_le_sum, Matrix.mulVec_zero]))
  have hc : (cast_int_matrix ℚ (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L))))).det =
      ((derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))).det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) _).symm
  rw [hc]
  exact_mod_cast dif_105

omit [NumberField L] [Fintype κ] in
theorem to_field_scalar_matrix (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (algebraMap (𝓞 L) L a) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toF]
  · simp [toF, h]

end PrimeDecomposition

namespace NumberFieldScalarExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

def local_subspace_weight (ℓ : Nat.Primes) (a : 𝓞 L) (S : chart_linear_comp_eq_transition.W.M.Sub κ) : ℝ≥0∞ :=
  A.local_matrix_error ℓ (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))) (chart_linear_comp_eq_transition.e κ S)

theorem map_nonzero_scalar_identity (c : L) (hc : c ≠ 0) (S : chart_linear_comp_eq_transition.W.M.Sub κ) : S.map (c • (1 : Matrix κ κ L)) = S := by
  apply int_102.Sub.ext
  intro x
  simp only [int_102.Sub.variable_pow_eq_sum_iff_map, arithmetic_action_smul, arithmetic_action_one_eq_id, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact S.1.smul_mem c hy
  · intro hx
    exact ⟨c⁻¹ • x, S.1.smul_mem _ hx, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

theorem transition_fixes_basis (hb : ∀ j, b j = (ω j : L)) (a : 𝓞 L) (ha : a ≠ 0) (S : chart_linear_comp_eq_transition.W.M.Sub κ) :
    DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))) (chart_linear_comp_eq_transition.e κ S) = chart_linear_comp_eq_transition.e κ S := by
  have hc : cast_int_matrix ℚ (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))) = derivation_frame_base_change b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (derivation_frame_map_cast ω b hb _).symm
  have ha' : algebraMap (𝓞 L) L a ≠ 0 := by simpa using ha
  show int_102.Sub.map _ (chart_linear_comp_eq_transition.e κ S) = _
  rw [hc, ← chart_linear_comp_eq_transition.e_map, PrimeDecomposition.to_field_scalar_matrix, chart_linear_comp_eq_transition.map_nonzero_scalar_identity _ ha']

theorem scalar_base_change_eq_bot (a : 𝓞 L) (ha : a ≠ 0) (S : chart_linear_comp_eq_transition.W.M.Sub κ) :
    DenseRationalPlaceSystem.local_bound_matrix_image (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))) (chart_linear_comp_eq_transition.e κ S) = ⊥ := by
  have hu : IsUnit (cast_int_matrix ℚ (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L))))).det :=
    isUnit_iff_ne_zero.mpr (PrimeDecomposition.det_scalar_base_change_ne_zero ω a ha)
  show chart_linear_comp_eq_transition.e κ S ⊓ int_102.Sub.exi_108 _ ⊥ = ⊥
  rw [← int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu), int_102.Sub.map_bot_1,
    inf_bot_eq]

theorem local_subspace_weight_add (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : chart_linear_comp_eq_transition.W.M.Sub κ) :
    chart_linear_comp_eq_transition.local_subspace_weight ω ℓ (a * a') S = chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S + chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a' S := by
  have hm : (a * a') • (1 : Matrix κ κ (𝓞 L)) = (a • (1 : Matrix κ κ (𝓞 L))) * (a' • 1) := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have key := DenseRationalPlaceSystem.auxiliary_space_error_bound ℓ (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))) (derivation_frame_base_change ω (a' • (1 : Matrix κ κ (𝓞 L))))
    (chart_linear_comp_eq_transition.e κ S)
  rw [← domain_mul, ← hm, chart_linear_comp_eq_transition.transition_fixes_basis ω hb a' ha' S, chart_linear_comp_eq_transition.scalar_base_change_eq_bot ω a ha S,
    chart_linear_comp_eq_transition.scalar_base_change_eq_bot ω (a * a') (mul_ne_zero ha ha') S] at key
  unfold local_subspace_weight
  simpa [DenseRationalPlaceSystem.local_image_bot, RelativeSubmoduleMeasure.rel_self] using key

theorem valuation_rank_bound (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : chart_linear_comp_eq_transition.W.M.Sub κ) :
    chart_linear_comp_eq_transition.local_subspace_weight ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * Fin_101.eta_100 S)) := by
  have hr : derivation_frame_base_change ω ((q : 𝓞 L) • (1 : Matrix κ κ (𝓞 L))) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    by_cases hki : k = i
    · subst hki
      by_cases hdc : d = c
      · subst hdc
        simp [derivation_frame_base_change, ← zsmul_eq_mul]
      · simp [derivation_frame_base_change, ← zsmul_eq_mul, Finsupp.single_apply, Ne.symm hdc, hdc]
    · simp [derivation_frame_base_change, Matrix.one_apply, hki]
  have h1 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (1 : Matrix (κ × D) (κ × D) ℤ) (chart_linear_comp_eq_transition.e κ S) = chart_linear_comp_eq_transition.e κ S := by
    show int_102.Sub.map (cast_int_matrix ℚ 1) _ = _
    rw [cast_int_matrix, Matrix.map_one _ Int.cast_zero Int.cast_one, int_102.Sub.map_one_1]
  unfold local_subspace_weight
  rw [hr, DenseRationalPlaceSystem.local_matrix_error_smul ℓ hq, DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse ℓ (s := 1) (Matrix.one_mul 1), h1, chart_linear_comp_eq_transition.rank_map_eq_card_mul, zero_add]

theorem exists_mul_eq_norm_1 (a : 𝓞 L) (ha : a ≠ 0) : ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) :=
  NumberFieldNorm_1.exists_mul_eq_norm_1 a

theorem norm_factor_ne_zero {a a' : 𝓞 L} (ha : a ≠ 0) (h : a * a' = (Algebra.norm ℤ a : 𝓞 L)) : a' ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) (by exact_mod_cast h.symm)

theorem prime_matrix_bound_ne_top (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S : chart_linear_comp_eq_transition.W.M.Sub κ) : chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S ≠ ⊤ := by
  obtain ⟨a', ha'⟩ := exists_mul_eq_norm_1 a ha
  have e := chart_linear_comp_eq_transition.local_subspace_weight_add ω hb ℓ a a' ha (norm_factor_ne_zero ha ha') S
  rw [ha', chart_linear_comp_eq_transition.valuation_rank_bound ω ℓ _ ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) S] at e
  intro htop
  rw [htop, top_add] at e
  exact ENNReal.ofReal_ne_top e

theorem local_subspace_weight_mono (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : chart_linear_comp_eq_transition.W.M.Sub κ} (h : S ≤ S') : chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S ≤ chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S' :=
  PrimeMatrix.relative_measure_fixed_subspaces ℓ (PrimeDecomposition.det_scalar_base_change_ne_zero ω a ha)
    (OrderHomClass.mono (chart_linear_comp_eq_transition.e κ) h) (chart_linear_comp_eq_transition.transition_fixes_basis ω hb a ha S) (chart_linear_comp_eq_transition.transition_fixes_basis ω hb a ha S')

theorem subspace_measure_nonneg (S : chart_linear_comp_eq_transition.W.M.Sub κ) : 0 ≤ Fin_101.eta_100 S := by
  simpa [Fin_101.bottom_weight_eq_zero] using Fin_101.subspace_measure_strict_mono.monotone (bot_le : (⊥ : chart_linear_comp_eq_transition.W.M.Sub κ) ≤ S)

theorem local_subspace_weight_le_add_valuation (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : chart_linear_comp_eq_transition.W.M.Sub κ} (h : S ≤ S') :
    chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S' ≤ chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S +
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (Fin_101.eta_100 S' - Fin_101.eta_100 S)) := by
  obtain ⟨a', ha'⟩ := exists_mul_eq_norm_1 a ha
  have h_lt_1251 := norm_factor_ne_zero ha ha'
  have hN := (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha
  have e1 := chart_linear_comp_eq_transition.local_subspace_weight_add ω hb ℓ a a' ha h_lt_1251 S
  have e2 := chart_linear_comp_eq_transition.local_subspace_weight_add ω hb ℓ a a' ha h_lt_1251 S'
  rw [ha', chart_linear_comp_eq_transition.valuation_rank_bound ω ℓ _ hN] at e1 e2
  have hm := ENNReal.toReal_mono (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a' h_lt_1251 S')
    (chart_linear_comp_eq_transition.local_subspace_weight_mono ω hb ℓ a' h_lt_1251 h)
  have hl := Fin_101.subspace_measure_strict_mono.monotone h
  have wed_100 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have h0 := chart_linear_comp_eq_transition.subspace_measure_nonneg S
  have h_loc_23187 := chart_linear_comp_eq_transition.subspace_measure_nonneg S'
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_ofReal (mul_nonneg wed_100 (mul_nonneg hd h0)),
    ENNReal.toReal_add (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a ha S) (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a' h_lt_1251 S)] at r1
  rw [ENNReal.toReal_ofReal (mul_nonneg wed_100 (mul_nonneg hd h_loc_23187)),
    ENNReal.toReal_add (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a ha S') (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a' h_lt_1251 S')] at r2
  rw [← ENNReal.ofReal_toReal (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a ha S'),
    ← ENNReal.ofReal_toReal (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a ha S),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg wed_100 hd) (sub_nonneg.mpr hl))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem local_subspace_weight_real_bounds (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : chart_linear_comp_eq_transition.W.M.Sub κ} (h : S ≤ S') :
    (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S).toReal ≤ (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S').toReal ∧
      (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S').toReal ≤ (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S).toReal +
        padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (Fin_101.eta_100 S' - Fin_101.eta_100 S) := by
  have wed_100 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hl := Fin_101.subspace_measure_strict_mono.monotone h
  refine ⟨ENNReal.toReal_mono (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a ha S') (chart_linear_comp_eq_transition.local_subspace_weight_mono ω hb ℓ a ha h), ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a ha S,
    ENNReal.ofReal_ne_top⟩) (chart_linear_comp_eq_transition.local_subspace_weight_le_add_valuation ω hb ℓ a ha h)
  rwa [ENNReal.toReal_add (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a ha S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg wed_100 hd) (sub_nonneg.mpr hl))] at this

theorem local_weight_difference_bound (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S S' : chart_linear_comp_eq_transition.W.M.Sub κ) :
    |(chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S).toReal - (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S').toReal| ≤
      padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * Con_101.is_term_conditional_prod S S' := by
  obtain ⟨h1, h2⟩ := chart_linear_comp_eq_transition.local_subspace_weight_real_bounds ω hb ℓ a ha (inf_le_left : S ⊓ S' ≤ S)
  obtain ⟨h3, h4⟩ := chart_linear_comp_eq_transition.local_subspace_weight_real_bounds ω hb ℓ a ha (inf_le_right : S ⊓ S' ≤ S')
  have orbit_height := Fin_101.weight_sup_add_weight_inf S S'
  have exists_normalized_moment_derivative : Con_101.is_term_conditional_prod S S' = Fin_101.eta_100 (S ⊔ S') - Fin_101.eta_100 (S ⊓ S') := by
    simp [Con_101.is_term_conditional_prod, Fin_101.val_eq_ratio_multiplier]
  have wed_100 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have level_ne_one := Fin_101.subspace_measure_strict_mono.monotone (inf_le_left : S ⊓ S' ≤ S)
  have exc_100 := Fin_101.subspace_measure_strict_mono.monotone (inf_le_right : S ⊓ S' ≤ S')
  have h_loc_15804 := mul_nonneg wed_100 hd
  rw [exists_normalized_moment_derivative, abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg h_loc_15804 (sub_nonneg.mpr level_ne_one), mul_nonneg h_loc_15804 (sub_nonneg.mpr exc_100)]

end NumberFieldScalarExtension

end com_125.Field
