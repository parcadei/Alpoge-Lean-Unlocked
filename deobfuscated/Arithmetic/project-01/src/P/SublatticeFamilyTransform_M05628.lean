import P.NumberFieldPrimeBound_M99255

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

variable {A : MaskedCoefficientBounds}

private theorem transfer_coordinates_bot : transfer_coordinates (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.pointwise_eq ℓ ⊥).trans (A.exi_101 ℓ).local_image_bot)

private theorem transfer_coordinates_monotone : Monotone (transfer_coordinates : A.M.Sub Unit → threshold_vanishing_and_translation A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.disjoint_average_norm_dist_bounds ℓ).mono h⟩

private theorem transfer_index_eq_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (transfer_coordinates S).index ℓ = 0 :=
  (A.exi_101 ℓ).T.ree_100 le_rfl

private theorem sublattice_family_transform {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : arithmetic_coordinate_condition.BoundedDescendingFiltration r Y) :
    arithmetic_coordinate_condition.BoundedDescendingFiltration r fun j => transfer_coordinates (Y j) :=
  ⟨transfer_coordinates_monotone.comp_antitone hY.anti, fun j => transfer_coordinates_monotone (hY.top j), fun j hj => by rw [hY.bot j hj, transfer_coordinates_bot]⟩

private theorem indexed_measure_fst {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (indexed_subobject_measure r Y Z i).1 = arithmetic_coordinate_condition.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : threshold_vanishing_and_translation A => a.1) (fun _ _ => rfl) rfl

theorem finite_prime_bound_of_distribution (good : subobject_lattice_and_prime_index_laws) : descending_filtration_convolution_lower_bound := by
  intro A r Y Z hY int_109 q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨combine_arithmetic_bounds, hcmp⟩ := good A
  have key := arithmetic_coordinate_condition.sublattice_induction_estimate (sublattice_family_transform hY) (sublattice_family_transform int_109) hq (congrArg transfer_coordinates h0) threshold_vanishing_and_translation.Num_100
    (fun j => ⟨combine_arithmetic_bounds _ (h j).1, combine_arithmetic_bounds _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (threshold_vanishing_and_translation.index a ℓ).toReal)
    (by rw [← transfer_coordinates_bot]; simp only [transfer_index_eq_zero]; simpa [transfer_coordinates] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [transfer_index_eq_zero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← indexed_measure_fst]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [indexed_subobject_measure, transfer_coordinates] at this ⊢; linarith)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
