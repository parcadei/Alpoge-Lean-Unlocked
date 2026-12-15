module
public import P.FieldRangeLeOfRatiosGenerate_M87003
public import P.UniformizationOfVectorAction_M97003

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.GaloisConjugate_1

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem repr_residue_lift {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : mem_of_coordinate_extension D q) (i : D) : b.repr (exists_uniform_adjoint_residual_bound b x) i = ((x i).val : ℤ) := by
  rw [exists_uniform_adjoint_residual_bound, b.repr_sum_self]

theorem sum_abs_basis_coordinates_le (w : FlatUltrafilterModel L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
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
      rw [hy, repr_residue_lift]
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

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (D : Data_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

theorem exists_uniform_arithmetic_bound (v : C) :
    thi_100 (fun o => w.conjugate_integer_family 1 (D.complex_vector_action v) o ≠ w.conjugate_integer_family 1 D.integer_index_set.X o + D.ul v * w.conjugate_integer_family 1 D.Y o) ≤ (sc.T ^ 901)⁻¹ := by
  have hc := D.quadratic_le_constant
  have hR := D.log_terms_le_fractional_powers
  have hu := D.norm_embedding_le_mul_height_of_ne_zero v
  set u : 𝓞 L := D.ul v with h_arg_9824
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := D.integer_index_set.card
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
  set q : ℕ := Alg_100 (.inr D.integer_index_set.j) with hq
  set r : ℝ := w.extension_set_of_finset ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, basis_coordinate_size (w.is_transcendence_basis_sum_elim 1) (u * w.conjugate_integer_family 1 (D.integer_index_set.U (.inr D.integer_index_set.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold basis_coordinate_size
    refine Finset.sup_le fun i _ => ?_
    have h := sum_abs_basis_coordinates_le w u hu (D.integer_index_set.U (.inr D.integer_index_set.j) o) i
    have h' : (((w.is_transcendence_basis_sum_elim 1).repr (u * w.conjugate_integer_family 1 (D.integer_index_set.U (.inr D.integer_index_set.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : siegel_uniformization_1 (exi_114 D.integer_index_set.X fun o => (D.integer_index_set.T₀ o, D.integer_index_set.T₁ o)) := D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  have hi : Indep D.integer_index_set.X fun o => u * w.conjugate_integer_family 1 (D.integer_index_set.U (.inr D.integer_index_set.j)) o := by
    refine ResidueSums.indep_of_observable_relation h.alg_100 fun o o' h_loc_22284 => ?_
    have h1 : D.integer_index_set.T₁ o = D.integer_index_set.T₁ o' := congrArg Prod.snd h_loc_22284
    have h2 := D.integer_index_set.random_variable_refl D.integer_index_set.j o o' h1
    simp only [FlatUltrafilterModel.conjugate_integer_family, h2]
  have h_loc_3471 := modular_shift_error_bound (w.is_transcendence_basis_sum_elim 1) h.exists_level_three_translate hi hB
  refine le_trans (le_of_eq ?_) (h_loc_3471.trans ?_)
  · rfl
  have hN := D.integer_index_set.index_bounds.1
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.extension_set_of_finset ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) pol_110
      _ = sc.T ^ 65 * q := by ring
  have h_loc_2044 : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ pol_110) tangent_size_one_of_height_axioms
  have h_mem_894 : (0 : ℝ) < sc.T ^ 901 := by positivity
  have hc' : sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T ^ c := by
    calc sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T * (sc.T * sc.T ^ 65) * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 968 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  rw [div_le_iff₀ h_le_1119, inv_mul_eq_div, le_div_iff₀ h_mem_894]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * sc.T ^ 901 ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) * sc.T ^ 901 := by
        gcongr
        linarith
    _ = sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 * q := by ring
    _ ≤ sc.T ^ c * q := by gcongr
    _ = q * sc.T ^ c := by ring
    _ ≤ N := hN

end com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures.GaloisConjugate_1
