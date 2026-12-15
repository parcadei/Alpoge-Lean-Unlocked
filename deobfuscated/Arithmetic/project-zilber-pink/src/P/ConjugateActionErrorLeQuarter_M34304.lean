module
public import P.ArithmeticMeasureData_M68006
public import P.FieldRangeLeOfRatiosGenerate_M87003
public import P.UniformizationOfVectorAction_M97003

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.NumberFieldVolume_5

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem repr_residue_lift_1 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : mem_of_coordinate_extension D q) (i : D) : b.repr (exists_uniform_adjoint_residual_bound b x) i = ((x i).val : ℤ) := by
  rw [exists_uniform_adjoint_residual_bound, b.repr_sum_self]

theorem basis_coordinate_sum_le (w : FlatUltrafilterModel L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
    (hu : NumberField.house (u : L) ≤ H) (x : mem_of_coordinate_extension w.D q) (i : w.D) :
    (|((w.is_transcendence_basis_sum_elim 1).repr (u * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x) i : ℝ)|) ≤ w.extension_set_of_finset ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.radial_contraction.house
  have hc0 : 0 < w.extension_set_of_finset := by
    have h1 := (hHL 1 1).2
    have bounded_field_representation_one : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [bounded_field_representation_one] at h1
    have hS : (0 : ℝ) ≤ ∑ j, (|((w.is_transcendence_basis_sum_elim 1).repr 1 j : ℝ)|) := Finset.sum_nonneg fun j _ => abs_nonneg _
    by_contra hn
    push_neg at hn
    nlinarith
  set y : 𝓞 L := exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.extension_set_of_finset * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.is_transcendence_basis_sum_elim 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, repr_residue_lift_1]
      have wed_100 : (x j).val ≤ q := (ZMod.val_lt (x j)).le
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast wed_100
    calc ∑ j, (|((w.is_transcendence_basis_sum_elim 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have h_ne_zero_173 : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.is_transcendence_basis_sum_elim 1).repr (u * y) i : ℝ)|) ≤ w.extension_set_of_finset * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.extension_set_of_finset * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.extension_set_of_finset * (H * (w.extension_set_of_finset * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 h_ne_zero_173 (hu0.trans hu)) hc0.le
    _ = w.extension_set_of_finset ^ 2 * Fintype.card w.D * H * q := by ring

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)

theorem conjugate_action_error_le_quarter (v : has_normalized_inverse_data.C) :
    thi_100 (fun o => w.conjugate_integer_family 1 (has_normalized_inverse_data.D.complex_vector_action v) o ≠ w.conjugate_integer_family 1 (X x) o + has_normalized_inverse_data.D.ul v * w.conjugate_integer_family 1 (X y) o) ≤ sc.τ / 4 := by
  obtain ⟨-, -, hDX, -, -, h_loc_1524, -, -⟩ := has_normalized_inverse_data.hD
  rw [← hDX, ← h_loc_1524]
  have hc := has_normalized_inverse_data.D.quadratic_le_constant
  have hR := has_normalized_inverse_data.D.log_terms_le_fractional_powers
  have hu := has_normalized_inverse_data.D.norm_embedding_le_mul_height_of_ne_zero v
  set u : 𝓞 L := has_normalized_inverse_data.D.ul v with h_arg_9824
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (FiniteSystemHypotheses x y ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := has_normalized_inverse_data.D.integer_index_set.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have h_loc_1976 : w.extension_set_of_finset ^ 2 ≤ sc.T := by
    rcases le_total |w.extension_set_of_finset| 1 with h | h
    · have : w.extension_set_of_finset ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc w.extension_set_of_finset ^ 2 = |w.extension_set_of_finset| ^ 2 := (sq_abs _).symm
        _ ≤ |w.extension_set_of_finset| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = w.extension_set_of_finset ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ sc.T := extension_size_le
  set q : ℕ := Alg_100 y with hq
  set r : ℝ := w.extension_set_of_finset ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, basis_coordinate_size (w.is_transcendence_basis_sum_elim 1) (u * w.conjugate_integer_family 1 (has_normalized_inverse_data.D.integer_index_set.U (.inr ())) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold basis_coordinate_size
    refine Finset.sup_le fun i _ => ?_
    have h := basis_coordinate_sum_le w u hu (has_normalized_inverse_data.D.integer_index_set.U (.inr ()) o) i
    have h' : (((w.is_transcendence_basis_sum_elim 1).repr (u * w.conjugate_integer_family 1 (has_normalized_inverse_data.D.integer_index_set.U (.inr ())) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : siegel_uniformization_1 (exi_114 has_normalized_inverse_data.D.integer_index_set.X fun o => (has_normalized_inverse_data.D.integer_index_set.T₀ o, has_normalized_inverse_data.D.integer_index_set.T₁ o)) := has_normalized_inverse_data.D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  have hi : Indep has_normalized_inverse_data.D.integer_index_set.X fun o => u * w.conjugate_integer_family 1 (has_normalized_inverse_data.D.integer_index_set.U (.inr ())) o := by
    refine ResidueSums.indep_of_observable_relation h.alg_100 fun o o' h_loc_22284 => ?_
    have h1 : has_normalized_inverse_data.D.integer_index_set.T₁ o = has_normalized_inverse_data.D.integer_index_set.T₁ o' := congrArg Prod.snd h_loc_22284
    have h2 := has_normalized_inverse_data.D.integer_index_set.random_variable_refl () o o' h1
    simp only [FlatUltrafilterModel.conjugate_integer_family, h2]
  have h_loc_3471 := modular_shift_error_bound (w.is_transcendence_basis_sum_elim 1) h.exists_level_three_translate hi hB
  refine le_trans (le_of_eq ?_) (h_loc_3471.trans ?_)
  · rfl
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.extension_set_of_finset ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) pol_110
      _ = sc.T ^ 65 * q := by ring
  have h_loc_2044 : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ pol_110) tangent_size_one_of_height_axioms
  have hnum : (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := by
    calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) := by
          gcongr
          linarith
      _ = 2 * sc.T ^ 66 * q := by ring
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have h_loc_22088 : sc.T ^ c ≤ g.β := hR.1.2.2.2.1
  have h_loc_15369 : g.β⁻¹ ≤ sc.τ := hR.1.1.2
  have h_mem_2083 : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ pol_110 hc).trans h_loc_22088
  have h_loc_9582 : 8 * sc.T ^ 66 ≤ g.β ^ 2 := by
    have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_mem_2083
    have h_loc_19873 : (8 : ℝ) ≤ sc.T ^ 934 := by
      calc (8 : ℝ) ≤ sc.T := by linarith
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 934 := pow_le_pow_right₀ pol_110 (by norm_num)
    calc 8 * sc.T ^ 66 ≤ sc.T ^ 934 * sc.T ^ 66 := by gcongr
      _ = sc.T ^ 1000 := by ring
      _ ≤ g.β := h_mem_2083
      _ = g.β * 1 := (mul_one _).symm
      _ ≤ g.β * g.β := by gcongr
      _ = g.β ^ 2 := (_root_.sq _).symm
  have hΓ : g.β ^ 3 ≤ (K.Γ : ℝ) := by
    have h_loc_3358 : 1 ≤ measure_eq_2 := by linarith [K.hundred_le_parameter]
    calc g.β ^ 3 = (g.β * 1) ^ 3 := by ring
      _ ≤ (g.β * measure_eq_2) ^ 3 := by gcongr
      _ ≤ K.Γ := K.scaled_beta_cube_le_gamma
  have h_loc_12721 : (q : ℝ) * K.Γ ≤ Alg_100 x := I.ratio
  have hQx : (0 : ℝ) < Alg_100 x := by
    have : 0 < Alg_100 x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := hnum
    _ ≤ q * g.β ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left h_loc_9582 tan_101
        linarith
    _ = g.β⁻¹ / 4 * (q * g.β ^ 3) := by
        field_simp
    _ ≤ sc.τ / 4 * (q * K.Γ) := by
        have h_le_4907 : 0 ≤ sc.τ / 4 := by linarith [sc.tau_pos]
        exact mul_le_mul (div_le_div_of_nonneg_right h_loc_15369 (by norm_num)) (mul_le_mul_of_nonneg_left hΓ tan_101)
          (by positivity) h_le_4907
    _ ≤ sc.τ / 4 * Alg_100 x := by
        have h_le_4907 : 0 ≤ sc.τ / 4 := by linarith [sc.tau_pos]
        exact mul_le_mul_of_nonneg_left h_loc_12721 h_le_4907

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.NumberFieldVolume_5
