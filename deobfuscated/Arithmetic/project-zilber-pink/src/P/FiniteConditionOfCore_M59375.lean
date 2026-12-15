import P.ArithmeticEliminationBounds_M12978
import P.ConjugateTorusForms_M84160

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition CMFieldProperties_1 CMFieldProperties_1.PrimeWeights_6

open E.ConstantFamily_1 in
theorem finite_condition_of_core : PolynomialValueReconstruction :=
  have linear_functional_bound_of_thresholds : finite_measure_condition_25 := finite_set_measure_bound_3 finite_measure_condition_holds_2
  have count : finite_measure_comparison_1 := finite_set_measure_comparison linear_functional_bound_of_thresholds
  have total : finite_measure_condition_26 := finsupp_measure_estimate (finite_set_integral_bound finite_measure_condition_holds_2)
  have exists_compact_nonvanishing_control_1 : finite_measure_condition_33 := finsupp_measure_identity total (finsupp_measure_bound (finite_set_probability_estimate finite_measure_condition_holds_2))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := arithmetic_elimination_bounds
  prime_measure_holds h₃ (prime_measure_theorem_1 (prime_measure_condition_of_prime_density h₁ h₂ h₃ h₄ prime_index_condition_holds_1 submodule_le_lift_characteristic_weight prime_measure_bound_holds_1 prime_density_holds)
    prime_power_evaluation_holds prime_measure_condition_holds_1 finite_prime_residue_bound
    (h₆ finsupp_integral_comparison (h₅ exists_compact_nonvanishing_control_1 linear_functional_bound_of_thresholds count) (finite_measure_submodule_bound exists_compact_nonvanishing_control_1 linear_functional_bound_of_thresholds count) (finite_measure_submodule_estimate_1 exists_compact_nonvanishing_control_1 total count) exists_compact_nonvanishing_control_1 total))

theorem exists_bounded_ultrascale {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (eva_108 : Nonempty ι)
    (h_linIndep_45 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : RationalUltrascale, s.A ≤ E.ConstantFamily_1.comparisonConstant_1 (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.ConstantFamily_1.comparisonConstant_1 (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : G.NormalizedWeightCoordinates dep → A → witt_vector_ring p) {V : Type}
      (y : V → ι → witt_vector_ring p), ExactFibreBounds ζ ξ (σ ^ 2) l → siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis (Matrix.of w) → E.ConstantFamily_1.comparisonConstant_1 (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.ConstantFamily_1.comparisonConstant_1 (a ^ 2) a k * ultrascale_value ξ Z w σ s ∧ ∀ x x' : BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → x'.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) →
        matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ k →
        |Con_101.rel (lattice_pair_element ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (lattice_pair_element ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          ultrascale_value ξ Z w σ s * lattice_pair_comparison p dep (s.N * σ) y x x'| ≤ 1 / k * ultrascale_value ξ Z w σ s := by
  have hnum : E.ConstantFamily_1.pairing_and_fueter_polya_error_bounds := E.ConstantFamily_1.local_measure_bound_holds E.ConstantFamily_1.extension_size_bound
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := eva_108
    exact le_trans (h_linIndep_45 l).1 (h_linIndep_45 l).2
  have : Nonempty (PolynomialElimination_2.RelationTerm dep) := by
    obtain ⟨l⟩ := eva_108
    exact ⟨⟨(l, 0), (h_linIndep_45 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily_1.o097893 dep := Fintype.card_pos
  have h_loc_1268 : E.ConstantFamily_1.o097893 dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PolynomialElimination_2.RelationTerm dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily_1.o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have h_loc_11950 : ∀ β : PolynomialElimination_2.RelationTerm dep, transform_germ_unique dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2
  obtain ⟨hε0, congruent_one_pow, h_arg_6581, h_le_8309⟩ := E.ConstantFamily_1.extension_size_bound.2 (E.ConstantFamily_1.o097893 dep) k hk
  obtain ⟨hA1, hN, hAF, h_loc_12629, h_loc_48⟩ := hnum (E.ConstantFamily_1.o097893 dep) n k hb1 hn1 hk
  obtain ⟨hA, wed_100, par⟩ := E.ConstantFamily_1.finite_measure_condition_holds_4 (PolynomialElimination_2.RelationTerm dep) (transform_germ_unique dep) n
    (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k) hε0 h_arg_6581 hn1 h_loc_11950
  have core := finite_condition_of_core dep n k eva_108 h_linIndep_45 hk (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k) hε0 congruent_one_pow h_arg_6581 h_le_8309
    (E.ConstantFamily_1.pairing_error_bound (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k))
    (E.ConstantFamily_1.error_scale (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k))
    (E.ConstantFamily_1.fueter_polya_error_1 (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k))
    (E.ConstantFamily_1.fueter_polya_error_2 (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k)) hA wed_100 par
  have hmono : (E.ConstantFamily_1.comparisonConstant_1 (E.ConstantFamily_1.o097893 dep) n k : ℝ) ≤ E.ConstantFamily_1.comparisonConstant_1 (a ^ 2) a k := by
    exact_mod_cast E.ConstantFamily_1.prime_measure_criterion _ _ _ _ _ _ h_loc_1268 hn le_rfl
  refine ⟨⟨E.ConstantFamily_1.pairing_error_bound (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k), E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k, hA, hε0⟩,
    hAF.trans hmono, congruent_one_pow, ?_, ?_, ?_⟩
  · show E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k / E.ConstantFamily_1.pairing_error_bound (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily_1.comparisonConstant_1 (a ^ 2) a k : ℝ) *
      (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k / E.ConstantFamily_1.pairing_error_bound (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, h_le_1890⟩ := core p W ζ ξ σ l Z w y hC hU hw ((h_loc_48.trans hmono).trans hσ) hp
    refine ⟨?_, h_le_1890⟩
    calc (1 : ℝ) ≤ E.ConstantFamily_1.comparisonConstant_1 (E.ConstantFamily_1.o097893 dep) n k *
          (E.ConstantFamily_1.fueter_polya_error_1 (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k) / 2) := h_loc_12629
      _ ≤ E.ConstantFamily_1.comparisonConstant_1 (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
