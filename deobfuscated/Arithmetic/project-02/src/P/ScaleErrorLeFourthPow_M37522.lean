module
public import P.ExistsGeometricBoundOfGenerators_M14854
public import P.MapInvOfMem_M70993

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def marked_coordinates {k : Type} [Field k] (θ : k) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) :
    marked_index_space r B → F :=
  chart_quotient_relations (algebraMap k F θ) (fun l => z l / z o) e
    (aeval (fun l => z l / z o) (specialise_1 θ qs))

structure PolynomialSpecializationData (G : ℕ → ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (μ : MvPolynomial Unit ℤ)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (B : Finset (Fin (r + 1))) (m₀ : ℕ) : Type 1 where
  Z : PointedFieldExtension k r
  order_eq_of_normalized : Z.o = o
  T : Finset (marked_index_space r B)
  coordinate_polynomials_1 : marked_index_space r B → MvPolynomial (marked_index_space r B) ℤ
  m : ℕ
  nat_abs_le_level_bound : m ≤ (sequence_bound_2 (growth_index G))^[Fintype.card (marked_index_space r B)] m₀
  index_and_power_bounds : m₀ ≤ m
  subset_indices : T ⊆ coordinate_fiber o
  keep : ∀ i ∉ coordinate_fiber o, coordinate_polynomials_1 i = auxiliary_substitution_1 μ qs e o i
  etale : polynomial_coordinate_family_condition T coordinate_polynomials_1 (marked_coordinates θ qs e z o)
  bounded : ∀ i ∉ T, Bounded_1 m (coordinate_polynomials_1 i)
  not_exceptional : ¬ Exceptional_1 (growth_index G m) fun t : T => marked_coordinates (B := B) θ qs e z o t.1
  w : marked_index_space r B → Z.K
  weight_generator_eq : ∀ l, w (marked_index_space.exists_geometric_bound_of_generators l) = Z.ξ l
  specialization_eq_algebra_map : w marked_index_space.exists_aeval_compatible_specialization = algebraMap k Z.K θ
  spec : Specialises_1 w (marked_coordinates θ qs e z o)
  rel : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  free : Fin Z.n ≃ T
  dual : ∀ s t, Z.D s (w (free t)) = if s = t then 1 else 0
  size : ∀ i, Alg_102 (G m) (fun t : T => w t) (w i)
  eqns : ∀ i, aeval Z.ξ (ρ i) = 0
  points : ∀ 𝒢 : Finset Z.K, Field.subgroup_growth_condition (G^[12] m) (fun t : T => w t) 𝒢 →
    ∃ φ : w_arith.V.FieldValuedPoint Z.K F,
      Z.field_valued_point_coordinate_condition 𝒢 z φ ∧ ∀ i, w i ∈ φ.A ∧ φ.val (w i) = marked_coordinates θ qs e z o i

section Relations
variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀)

theorem PolynomialSpecializationData.aeval_auxiliary_substitution_eq_zero {i : marked_index_space r B} (hi : i ∉ coordinate_fiber o) :
    aeval intermediate_field_matrix_condition_8.w (auxiliary_substitution_1 μ qs e o i) = 0 := by
  rw [← intermediate_field_matrix_condition_8.keep i hi]
  exact intermediate_field_matrix_condition_8.rel i fun h => hi (intermediate_field_matrix_condition_8.subset_indices h)

theorem PolynomialSpecializationData.coordinate_ratio_mul (l : Fin (r + 1)) (b : B) :
    intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b) * intermediate_field_matrix_condition_8.Z.ξ b = intermediate_field_matrix_condition_8.Z.ξ l := by
  have h := intermediate_field_matrix_condition_8.aeval_auxiliary_substitution_eq_zero (i := marked_index_space.exists_factor_cyclic_quotient l b)
    (by simp [coordinate_fiber, marked_index_space.exists_factor_cyclic_quotient, marked_index_space.exists_geometric_bound_of_generators])
  simp only [auxiliary_substitution_1, marked_index_space.exists_factor_cyclic_quotient, map_sub, map_mul, aeval_X] at h
  rw [← intermediate_field_matrix_condition_8.weight_generator_eq, ← intermediate_field_matrix_condition_8.weight_generator_eq]
  exact sub_eq_zero.mp h

theorem PolynomialSpecializationData.marked_index_matrix_relation (l : Fin (r + 1)) (b : B) :
    intermediate_field_matrix_condition_8.w (marked_index_space.shift l b) = 1 + intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b) := by
  have h := intermediate_field_matrix_condition_8.aeval_auxiliary_substitution_eq_zero (i := marked_index_space.shift l b)
    (by simp [coordinate_fiber, marked_index_space.shift, marked_index_space.exists_geometric_bound_of_generators])
  simp only [auxiliary_substitution_1, marked_index_space.shift, map_sub, map_one, aeval_X] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

theorem PolynomialSpecializationData.coordinate_pow_eq_specialization (b : B) :
    intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b) * intermediate_field_matrix_condition_8.Z.ξ b ^ e = aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs) := by
  have h := intermediate_field_matrix_condition_8.aeval_auxiliary_substitution_eq_zero (i := marked_index_space.exists_etale_principal_quotient b)
    (by simp [coordinate_fiber, marked_index_space.exists_etale_principal_quotient, marked_index_space.exists_geometric_bound_of_generators])
  simp only [auxiliary_substitution_1, marked_index_space.exists_etale_principal_quotient, map_sub, map_mul, map_pow, aeval_X] at h
  rw [sub_eq_zero, specialization_marked_coordinates, intermediate_field_matrix_condition_8.specialization_eq_algebra_map] at h
  simp only [intermediate_field_matrix_condition_8.weight_generator_eq] at h
  rw [aeval_specialise]
  exact h

theorem PolynomialSpecializationData.distinguished_coordinate_eq_one : intermediate_field_matrix_condition_8.Z.ξ o = 1 :=
  (congrArg intermediate_field_matrix_condition_8.Z.ξ intermediate_field_matrix_condition_8.order_eq_of_normalized).symm.trans intermediate_field_matrix_condition_8.Z.one

theorem PolynomialSpecializationData.coordinate_ne_zero_3 (b : B) : intermediate_field_matrix_condition_8.Z.ξ b ≠ 0 := by
  have h := intermediate_field_matrix_condition_8.coordinate_ratio_mul o b
  rw [intermediate_field_matrix_condition_8.distinguished_coordinate_eq_one] at h
  exact right_ne_zero_of_mul_eq_one h

theorem PolynomialSpecializationData.card_parameter_set_le_cube : Fintype.card intermediate_field_matrix_condition_8.T ≤ r := by
  rw [Fintype.card_coe]
  refine (Finset.card_le_card intermediate_field_matrix_condition_8.subset_indices).trans (Finset.card_image_le.trans ?_)
  simp

theorem PolynomialSpecializationData.scale_error_le_fourth_pow : intermediate_field_matrix_condition_8.Z.n ≤ r := by
  have h := Fintype.card_congr intermediate_field_matrix_condition_8.free
  rw [Fintype.card_fin] at h
  exact h ▸ intermediate_field_matrix_condition_8.card_parameter_set_le_cube

end Relations

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
