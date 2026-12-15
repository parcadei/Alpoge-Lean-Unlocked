module
public import P.IntegerInvariantNonneg_M45836

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family.IdealNorm_1
open Ari_102 NumberField Module w_arith.V.is_adapted_family.NumberFieldForms_2
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

theorem coe_integer_ne_zero {F : Type} [Field F] [NumberField F] {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by
  first
  | exact_mod_cast hx
  | simpa using hx

theorem exists_bounded_principal_multiple (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (witt_variable_renaming_of_polynomial_bounds : witt_variable_renaming_condition) {F : Type} [Field F] [NumberField F] (D : 𝓞 F)
    (hD : D ≠ 0) : ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ lie_hom_of_commutator (ζ * D) ≤ lie_hom_of_commutator D + 2 * finrank ℚ F * number_field_log_bound F ∧
      finrank ℚ F * (lie_hom_of_commutator D - 2 * finrank ℚ F * number_field_log_bound F) ≤ derivation_finset_prod (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with h_arg_11332
  have h_loc_2456 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [h_arg_11332, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => lie_hom_of_commutator D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456, ← norm_factor_sum_over_places exists_bihomogeneous_coordinates D hD]
    have := norm_height_le_finrank_mul exists_bihomogeneous_coordinates D
    linarith
  obtain ⟨ζ, -, prime_measure_eq_1, hζ⟩ := witt_variable_renaming_of_polynomial_bounds F ⊤ top_ne_bot t hsum
  have h_le_8600 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := coe_integer_ne_zero hD
  have hζ' : (ζ : F) ≠ 0 := coe_integer_ne_zero prime_measure_eq_1
  have exh_100 : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F, lie_hom_of_commutator D - 2 * d * number_field_log_bound F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ lie_hom_of_commutator D + 2 * d * number_field_log_bound F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [exh_100]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have h_loc_18781 : ζ * D ≠ 0 := mul_ne_zero prime_measure_eq_1 hD
  refine ⟨ζ, prime_measure_eq_1, ?_, ?_⟩
  · have hL : 0 ≤ lie_hom_of_commutator D + 2 * d * number_field_log_bound F := by
      have := integer_invariant_nonneg exists_bihomogeneous_coordinates D
      positivity
    refine (log_bound_iff exists_bihomogeneous_coordinates _ _ hL).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (coe_integer_ne_zero h_loc_18781)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [norm_factor_sum_over_places exists_bihomogeneous_coordinates _ h_loc_18781]
    calc d * (lie_hom_of_commutator D - 2 * d * number_field_log_bound F) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (lie_hom_of_commutator D - 2 * d * number_field_log_bound F) := by
          rw [← Finset.sum_mul, h_loc_2456]
      _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem exists_nat_log_in_unit_interval (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

theorem exists_bounded_normalizing_exponents (A W r : ℝ) (d : ℕ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hr : 0 < r) :
    ∃ G : ℕ → ℕ, ∀ j, A + W * d * ∑ i ∈ Finset.range j, (G i : ℝ) ≤ r / 4 * G j := by
  set B : ℕ := ⌈4 * A / r⌉₊
  set Q : ℕ := ⌈1 + 4 * W * d / r⌉₊
  refine ⟨fun j => B * Q ^ j, fun j => ?_⟩
  have hB : 4 * A / r ≤ B := Nat.le_ceil _
  have hQ : 1 + 4 * W * d / r ≤ Q := Nat.le_ceil _
  have hB' : A ≤ r / 4 * B := by
    rw [div_le_iff₀ hr] at hB
    linarith
  have hQ' : W * d ≤ r / 4 * ((Q : ℝ) - 1) := by
    have : 4 * W * d / r ≤ (Q : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hr] at this
    linarith
  have h_loc_24468 : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have h_loc_16784 : (0 : ℝ) ≤ B := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        gcongr
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, h_loc_24468]
        ring

end w_arith.V.is_adapted_family.IdealNorm_1
