module

public import P.FrameVanishingAndIndependence_M56023
public import P.IndexedValueRestrict_M91168

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {nat_matrix_to_real : ℕ} {B : ℝ}

def equivariant_weight_filtration (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (a : ℕ → galois_weight_type L) (coordinate_lift_mul_vec : ℕ → ℕ) [∀ j, NeZero (coordinate_lift_mul_vec j)]
    (v : ℕ → characteristic_locus → 𝓞 L) (h : ℕ) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun j =>
    if j < h then ℛ.pow_100 (a (G.n - j)) (G.MonotoneOrbitBounds j) (G.X j) else ℛ.pow_100 (a (G.n - j)) (coordinate_lift_mul_vec j) fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec j) (v j o)

def integral_coordinate_lift_1 (w : FlatUltrafilterModel L) (c' : ℤ) {q : ℕ} (is_analytic_over : characteristic_locus → mem_of_coordinate_extension w.D q) : characteristic_locus → 𝓞 L := fun o => (c' : 𝓞 L) * w.conjugate_integer_family 1 is_analytic_over o

def conjugate_basis_weights (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) {g : FiniteSetWithZeroAndFinset} {n R : ℕ} {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ}
    (C : GaloisBallFamily g n R scaled_pair_sum ϑ) (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => C.frame_vanishing_and_independence (G.n - G.insert_pivot_index k i.1) i.2

def coordinate_lift (w : FlatUltrafilterModel L) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (c' : ℤ) {q : ℕ} (is_analytic_over : characteristic_locus → mem_of_coordinate_extension w.D q) :
    ℕ → characteristic_locus → 𝓞 L :=
  fun j => if j = G.n then w.conjugate_integer_family 1 is_analytic_over else G.small (integral_coordinate_lift_1 w c' is_analytic_over) j

theorem weight_filtration_zero (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (a : ℕ → galois_weight_type L) (coordinate_lift_mul_vec : ℕ → ℕ)
    [∀ j, NeZero (coordinate_lift_mul_vec j)] (v : ℕ → characteristic_locus → 𝓞 L) :
    equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v 0 = prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun j =>
      ℛ.pow_100 (a (G.n - j)) (coordinate_lift_mul_vec j) fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec j) (v j o) := by
  simp only [equivariant_weight_filtration, Nat.not_lt_zero, if_false]

theorem equivariant_weight_filtration_zero (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (a : ℕ → galois_weight_type L) :
    equivariant_weight_filtration ℛ G a G.M G.exi_138 0 = galois_weight_sum_1 ℛ G a := by
  rw [weight_filtration_zero]
  rfl

theorem equivariant_terminal_eq (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (a : ℕ → galois_weight_type L) (coordinate_lift_mul_vec : ℕ → ℕ)
    [∀ j, NeZero (coordinate_lift_mul_vec j)] (v : ℕ → characteristic_locus → 𝓞 L) : equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v G.n = galois_weight_series ℛ G a := by
  unfold equivariant_weight_filtration galois_weight_series prime_power_fiber_scaling_finset_sum
  rw [List.map_congr_left fun j hj => if_pos (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem equivariant_residue_model_lift {cp : LocallyPermutationInducedMap w.toExt} {p₀ : PadicComplexValuation L} (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p₀) (β : ℝ≥0) (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B)
    (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (a : ℕ → galois_weight_type L) (coordinate_lift_mul_vec : ℕ → ℕ) [∀ j, NeZero (coordinate_lift_mul_vec j)] (v : ℕ → characteristic_locus → 𝓞 L) (ε : ℝ)
    (exists_square_parameter_configuration : ∀ k < G.n, dist (S.exists_fixed_tripotent_of_idempotent (β • equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v (k + 1))) (S.exists_fixed_tripotent_of_idempotent (β • equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v k)) ≤ ε) :
    dist (S.exists_fixed_tripotent_of_idempotent (β • equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v 0)) (S.exists_fixed_tripotent_of_idempotent (β • equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v G.n)) ≤ G.n * ε := by
  calc dist (S.exists_fixed_tripotent_of_idempotent (β • equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v 0)) (S.exists_fixed_tripotent_of_idempotent (β • equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v G.n))
      ≤ ∑ k ∈ Finset.range G.n, dist (S.exists_fixed_tripotent_of_idempotent (β • equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v k)) (S.exists_fixed_tripotent_of_idempotent (β • equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v (k + 1))) :=
        dist_le_range_sum_dist (fun k => S.exists_fixed_tripotent_of_idempotent (β • equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v k)) G.n
    _ ≤ ∑ _k ∈ Finset.range G.n, ε :=
        Finset.sum_le_sum fun k hk => by rw [dist_comm]; exact exists_square_parameter_configuration k (Finset.mem_range.mp hk)
    _ = G.n * ε := by simp

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
