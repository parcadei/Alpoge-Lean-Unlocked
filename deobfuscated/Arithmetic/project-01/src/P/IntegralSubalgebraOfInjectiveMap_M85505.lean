module
public import P.ProjectiveImageCriterion_M90199

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial

namespace IntegralSpecialization

variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
  [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L]

theorem integral_subalgebra_of_injective_map (h_loc_5358 : exists_finite_overalgebra_with_integrality_test) (hCS : integral_field_extension_condition_1) (G : ℕ → ℕ)
    (P : ℕ → Subalgebra (MvPolynomial τ ℚ) L → Prop) (m₀ δ : ℕ) (e : Fin δ → L) (D : MvPolynomial τ ℚ)
    (h_loc_21430 : Subalgebra (MvPolynomial τ ℚ) L) (hinj : Function.Injective (algebraMap (MvPolynomial τ ℚ) L))
    (he : LinearIndependent (MvPolynomial τ ℚ) e)
    (h_loc_11990 : Subalgebra.toSubmodule h_loc_21430 = Submodule.span (MvPolynomial τ ℚ) (Set.range e)) (hD : D ≠ 0)
    (h_arg_12226 : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ h_loc_21430) (height_ratio_le : polynomial_submodule_integrality_condition (Subalgebra.toSubmodule h_loc_21430))
    (hP₀ : P m₀ h_loc_21430)
    (exists_square_parameter_configuration : ∀ k (O O' : Subalgebra (MvPolynomial τ ℚ) L), P (G^[k] m₀) O → h_loc_21430 ≤ O →
      (O' : Set L) = root_relation_subgroup (denominator_submodule O D) → P (G^[k + 1] m₀) O') :
    ∃ j ≤ δ * D.totalDegree, ∃ O : Subalgebra (MvPolynomial τ ℚ) L, P (G^[j] m₀) O ∧ h_loc_21430 ≤ O ∧
      (Subalgebra.toSubmodule O).FG ∧ ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O := by
  classical
  let Ok : Subalgebra (MvPolynomial τ ℚ) L → Prop := fun O =>
    (Subalgebra.toSubmodule O).FG ∧ h_loc_21430 ≤ O ∧ polynomial_submodule_integrality_condition (Subalgebra.toSubmodule O)
  have hnext : ∀ O, Ok O → ∃ O' : Subalgebra (MvPolynomial τ ℚ) L, (O' : Set L) = root_relation_subgroup (denominator_submodule O D) ∧
      O ≤ O' ∧ (Subalgebra.toSubmodule O').FG ∧
      (polynomial_submodule_integrality_condition (Subalgebra.toSubmodule O) → polynomial_submodule_integrality_condition (Subalgebra.toSubmodule O')) ∧
      (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O) :=
    fun O hO => h_loc_5358 τ L O D hO.1 hD fun x hx => hO.2.1 (h_arg_12226 x hx)
  let valuation_bound_of_not_integral : {O // Ok O} → {O // Ok O} := fun O =>
    ⟨Classical.choose (hnext O.1 O.2), (Classical.choose_spec (hnext O.1 O.2)).2.2.1,
      O.2.2.1.trans (Classical.choose_spec (hnext O.1 O.2)).2.1,
      (Classical.choose_spec (hnext O.1 O.2)).2.2.2.1 O.2.2.2⟩
  have h_loc_11831 : (Subalgebra.toSubmodule h_loc_21430).FG := by
    rw [h_loc_11990]; exact Submodule.fg_span (Set.finite_range e)
  let seq : ℕ → {O // Ok O} := fun k => valuation_bound_of_not_integral^[k] ⟨h_loc_21430, h_loc_11831, le_rfl, height_ratio_le⟩
  have hseq : ∀ k, seq (k + 1) = valuation_bound_of_not_integral (seq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone fun k => Subalgebra.toSubmodule (seq k).1 := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [hseq k]
    exact (Classical.choose_spec (hnext (seq k).1 (seq k).2)).2.1
  have hP : ∀ k, P (G^[k] m₀) (seq k).1 := by
    intro k
    induction k with
    | zero => exact hP₀
    | succ k ih =>
      rw [hseq k]
      exact exists_square_parameter_configuration k _ _ ih (seq k).2.2.1 (Classical.choose_spec (hnext (seq k).1 (seq k).2)).1
  obtain ⟨j, hj, hle⟩ := hCS τ L δ e D (fun k => Subalgebra.toSubmodule (seq k).1) hinj he hD hmono
    (fun i => by
      show e i ∈ Subalgebra.toSubmodule (seq 0).1
      exact h_loc_11990 ▸ Submodule.subset_span (Set.mem_range_self i))
    (fun k => (seq k).2.2.2)
    (fun k x hx => by
      have hint : IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg _ (seq k).2.1 x hx
      rw [← h_loc_11990]; exact h_arg_12226 x hint)
  refine ⟨j, hj, (seq j).1, hP j, (seq j).2.2.1, (seq j).2.1, ?_⟩
  have h := (Classical.choose_spec (hnext (seq j).1 (seq j).2)).2.2.2.2
  rw [hseq j] at hle
  exact h hle

end IntegralSpecialization
end w_arith.number_field_absolute_value_condition_33
