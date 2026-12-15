import P.NumberFieldPrimeBound_M99587

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace number_field_prime_bound_1
variable {A : MaskedCoefficientBounds} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}

theorem prime_map_inf (S S' : A.M.Sub Unit) : A.B.disjoint_average_norm_dist_bounds ℓ (S ⊓ S') = A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ A.B.disjoint_average_norm_dist_bounds ℓ S' := by
  have h := A.B.local_lattice_map_eq_inf ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : cast_int_matrix A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [int_102.Sub.comap_valuation_eq_one_iff_3] using h

theorem local_image_bot : A.B.disjoint_average_norm_dist_bounds ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.pointwise_eq, (A.exi_101 ℓ).local_image_bot]

theorem transfer_coordinates_bot : transfer_coordinates (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => local_image_bot ℓ)

theorem transfer_coordinates_monotone : Monotone (transfer_coordinates : A.M.Sub Unit → threshold_vanishing_and_translation A) := fun _ _ h => ⟨h, fun ℓ => (A.B.disjoint_average_norm_dist_bounds ℓ).mono h⟩

theorem sublattice_family_transform {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : arithmetic_coordinate_condition.BoundedDescendingFiltration r Y) :
    arithmetic_coordinate_condition.BoundedDescendingFiltration r fun j => transfer_coordinates (Y j) :=
  ⟨transfer_coordinates_monotone.comp_antitone hY.anti, fun j => transfer_coordinates_monotone (hY.top j), fun j hj => by rw [hY.bot j hj, transfer_coordinates_bot]⟩

theorem indexed_measure_fst {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (indexed_subobject_measure r Y Z i).1 = arithmetic_coordinate_condition.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : threshold_vanishing_and_translation A => a.1) (fun _ _ => rfl) rfl

theorem intersection_average_sup_bound {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (indexed_subobject_measure r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.disjoint_average_norm_dist_bounds ℓ (Y j ⊓ Z (i - j)) := by
  simp only [prime_map_inf]
  exact Finset.apply_sup_eq_sup_comp (fun a : threshold_vanishing_and_translation A => a.2 ℓ) (fun _ _ => rfl) rfl

def pair_measure (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.B.disjoint_average_norm_dist_bounds ℓ (y.step a ⊓ z.step (c - a)))

theorem mul_eq_mul_diagonal_iff (y z : A.M.F) : A.B.homogeneous_gradient_estimate ℓ y z = ∫ c, (pair_measure ℓ y z c).toReal := rfl

theorem indexed_measure_ceil_formula (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) (c : ℝ) : pair_measure ℓ y z c =
    (indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [pair_measure, threshold_vanishing_and_translation.index, indexed_measure_fst, ← hy.step_convolution_formula hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.exi_101 ℓ).T.rel_antitone_right_1 _ (Finset.sup_le fun a _ => ?_))
  · simp only [intersection_average_sup_bound, Finset.sup_image, Function.comp_def, hz.step_sub_eq_ceil hδ, le_refl]
  · refine ((A.B.disjoint_average_norm_dist_bounds ℓ).mono (hy.step_inf_le_rounded_step_inf hδ c a)).trans ?_
    rw [hz.step_sub_eq_ceil hδ, prime_map_inf]
    exact (arithmetic_coordinate_condition.inf_le_convolution (sublattice_family_transform (hy.discrete_filtration_and_step_eq_top hδ le_rfl).1) (sublattice_family_transform (hz.discrete_filtration_and_step_eq_top hδ le_rfl).1).anti _ _).2 ℓ

end number_field_prime_bound_1

open number_field_prime_bound_1 in
theorem number_field_prime_bound_holds : number_field_prime_bound_1 := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.discrete_filtration_and_step_eq_top hδ le_rfl
  obtain ⟨int_109, hz'⟩ := hz.discrete_filtration_and_step_eq_top hδ le_rfl
  simp only [mul_eq_mul_diagonal_iff, indexed_measure_ceil_formula ℓ hδ hy hz]
  refine integral_ceil_step hδ (fun i => ((indexed_subobject_measure _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.exi_101 ℓ).T.ree_100 ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((arithmetic_coordinate_condition.inf_le_convolution (sublattice_family_transform hY) (sublattice_family_transform int_109).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.disjoint_average_norm_dist_bounds ℓ).mono (le_top.trans hy'.ge))
      ((A.B.disjoint_average_norm_dist_bounds ℓ).mono (le_top.trans (hz'.ge.trans (int_109.anti (by omega)))))
  · rw [indexed_measure_fst, arithmetic_coordinate_condition.conv_eq_bot_of_two_mul_lt int_109 (not_le.1 h), local_image_bot]
    exact bot_le

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
