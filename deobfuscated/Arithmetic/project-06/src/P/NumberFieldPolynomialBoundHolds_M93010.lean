import P.IndependentTriple_M16869
import P.PadicInvNormLeOfDvd_M01568
import P.ExistsNonzeroIdealElementLePlaceBounds_M97386
import P.InfinitePlaceLeHouse_M50505
import P.IdealNormConditionHolds_M91635

noncomputable section
namespace w_arith.V.is_adapted_family
open NumberField Module w_arith.translated_modular_norm w_arith.F AbcStatement_1

theorem ht_coe_le {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ lie_hom_of_commutator x := by
  have h := ideal_norm_condition_holds_1 F x 1 one_ne_zero
  have hlo_136 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : log_residue_norm (1 : 𝓞 F) = 0 := by simp [log_residue_norm]
  rw [hlo_136, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * lie_hom_of_commutator x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold lie_hom_of_commutator
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (infinite_place_le_house_1 w _))
  rw [← Finset.sum_mul, sum_place_mult_eq_finrank] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * lie_hom_of_commutator x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem log_norm_eq_log_residue_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    derivation_finset_prod (Algebra.norm ℤ x) = log_residue_norm x := by
  unfold derivation_finset_prod log_residue_norm
  rw [max_eq_right (NumberFieldIntegers_1.one_le_abs_norm x hx)]

theorem number_field_polynomial_bound_holds_6 : integer_log_size_infinite_place_laws := by
  intro F _ _
  refine ⟨one_le_number_field_log_bound, fun x y => ?_⟩
  obtain ⟨hmul, log_height_add_le_of_finrank_le, hneg, hnn, height_ratio_le, hnorm, -, hint⟩ := integral_extension_condition_holds_2 F x y
  refine ⟨hmul, log_height_add_le_of_finrank_le, hneg, hnn, height_ratio_le, ht_coe_le x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * lie_hom_of_commutator (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [derivation_finset_prod] using this
    · rw [log_norm_eq_log_residue_norm x hx]
      exact (hnorm hx).2
  · intro hx
    rw [log_norm_eq_log_residue_norm x hx, sum_log_eq_log_residue_norm x hx]
  · intro L hL
    refine ⟨fun h w => ?_, height_le_of_infinite_place_bound_2 hL⟩
    have h1 : w (x : F) ≤ Real.exp (lie_hom_of_commutator x) := by
      unfold lie_hom_of_commutator
      rw [Real.exp_log (by positivity)]
      exact (infinite_place_le_house_1 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

theorem arithmetic_polynomial_relation_holds_1 : exists_small_nonzero_ideal_element_3 := exists_nonzero_ideal_element_le_place_bounds

end w_arith.V.is_adapted_family
