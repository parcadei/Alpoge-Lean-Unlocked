module
public import P.BoundedQuotientAlgebraicSize_M56819
public import P.EvaluateIndexedCoordinates_M62515
public import P.Jump_M35996
public import P.ExistsAnalyticInverseAdd_M16151
import P.AevalSmulOfHomogeneous_M19194

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1 IntermediateFieldPolynomials

variable {r : ℕ} {B : Finset (Fin (r + 1))}

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

abbrev PolynomialSpecializationData.reconstruction_field (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀) : FinitelyIndexedField :=
  ⟨intermediate_field_matrix_condition_8.Z.K, intermediate_field_matrix_condition_8.T, fun t => intermediate_field_matrix_condition_8.w t, intermediate_field_matrix_condition_8.indep⟩

variable (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀)

include intermediate_field_matrix_condition_8 in
theorem PolynomialSpecializationData.chart_coordinate_ne_zero : z o ≠ 0 := by
  intro h0
  have h1 : intermediate_field_matrix_condition_8.w (marked_index_space.exists_geometric_bound_of_generators o) = 1 := by rw [intermediate_field_matrix_condition_8.weight_generator_eq, intermediate_field_matrix_condition_8.distinguished_coordinate_eq_one]
  have h := intermediate_field_matrix_condition_8.spec (X (marked_index_space.exists_geometric_bound_of_generators o) - 1) (by simp [h1])
  simp [marked_coordinates, chart_quotient_relations, marked_index_space.exists_geometric_bound_of_generators, h0] at h

include intermediate_field_matrix_condition_8 in
theorem PolynomialSpecializationData.normalized_aeval_ne_zero (hs : (specialise_1 θ qs).IsHomogeneous e)
    (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0) :
    aeval (fun l => z l / z o) (specialise_1 θ qs) ≠ 0 := by
  have h := hs.aeval_smul_of_homogeneous (z o)⁻¹ z
  simp only [← div_eq_inv_mul] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero intermediate_field_matrix_condition_8.chart_coordinate_ne_zero)) log_height_le_of_size_bound

theorem PolynomialSpecializationData.marked_weight_ne_zero (hs : (specialise_1 θ qs).IsHomogeneous e)
    (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0) (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) :
    intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b) ≠ 0 := by
  intro h0
  have h := intermediate_field_matrix_condition_8.spec (X (marked_index_space.exists_etale_principal_quotient b)) (by simp [h0])
  simp only [aeval_X, marked_coordinates, chart_quotient_relations, marked_index_space.exists_etale_principal_quotient, div_eq_zero_iff,
    pow_eq_zero_iff', ne_eq] at h
  rcases h with h | ⟨h, -⟩
  · exact intermediate_field_matrix_condition_8.normalized_aeval_ne_zero hs log_height_le_of_size_bound h
  · exact h.elim ((hB b).mp b.2) intermediate_field_matrix_condition_8.chart_coordinate_ne_zero

theorem PolynomialSpecializationData.specialized_polynomial_size_bound (h_loc_23921 : Pol_100.EquivariantRadialContraction G) {g : ℕ}
    {q : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded_1 g q) (hg : g ≤ G intermediate_field_matrix_condition_8.m) :
    Alg_102 (G^[2] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ q)) := by
  have wed_100 : ∀ o' : Option (Fin (r + 1)),
      Alg_102 (G intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y (o'.elim (intermediate_field_matrix_condition_8.w marked_index_space.exists_aeval_compatible_specialization) intermediate_field_matrix_condition_8.Z.ξ) := by
    rintro (_ | l)
    · exact intermediate_field_matrix_condition_8.size _
    · rw [Option.elim_some, ← intermediate_field_matrix_condition_8.weight_generator_eq]
      exact intermediate_field_matrix_condition_8.size _
  refine (h_loc_23921.exists_bounded_rational_representation intermediate_field_matrix_condition_8.reconstruction_field _ _).1 _ _ wed_100
    ⟨q, 1, Bounded_1.mono hg hq, bounded_of_variable_or_constant _, by simp, ?_⟩
  rw [map_one, one_mul, aeval_specialise, intermediate_field_matrix_condition_8.specialization_eq_algebra_map]

theorem PolynomialSpecializationData.reconstruction_derivative_bound (hG : Num_100 G) (hr : r + 1 ≤ intermediate_field_matrix_condition_8.m) (i : Fin intermediate_field_matrix_condition_8.Z.n) :
    intermediate_field_matrix_condition_8.reconstruction_field.Inv_100 (G intermediate_field_matrix_condition_8.m) fun t => intermediate_field_matrix_condition_8.Z.D i (intermediate_field_matrix_condition_8.reconstruction_field.y t) := by
  have hm : r + 1 ≤ G intermediate_field_matrix_condition_8.m := hr.trans (hG.weight_lt_of_boundary_bound _).le
  have hT : Fintype.card intermediate_field_matrix_condition_8.T ≤ G intermediate_field_matrix_condition_8.m := (Nat.le_succ_of_le intermediate_field_matrix_condition_8.card_parameter_set_le_cube).trans hm
  refine ⟨hT, hT, fun t =>
    Alg_102.mono ((Nat.le_add_left 2 intermediate_field_matrix_condition_8.m).trans (hG.add_two_le_majorant_1 _))
      (alg_of_size_of_zero_or_one _ ?_)⟩
  have h := intermediate_field_matrix_condition_8.dual i (intermediate_field_matrix_condition_8.free.symm t)
  rw [Equiv.apply_symm_apply] at h
  change intermediate_field_matrix_condition_8.Z.D i (intermediate_field_matrix_condition_8.w t) = 0 ∨ intermediate_field_matrix_condition_8.Z.D i (intermediate_field_matrix_condition_8.w t) = 1
  rw [h]
  split_ifs <;> simp

theorem PolynomialSpecializationData.radial_derivative_bound (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G) (hr : r + 1 ≤ intermediate_field_matrix_condition_8.m)
    (i : Fin intermediate_field_matrix_condition_8.Z.n) (j : marked_index_space r B) :
    Alg_102 (G^[2] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y (intermediate_field_matrix_condition_8.Z.D i (intermediate_field_matrix_condition_8.w j)) :=
  h_loc_23921.derivation_complexity_bound intermediate_field_matrix_condition_8.reconstruction_field _ (intermediate_field_matrix_condition_8.Z.D i) _ (intermediate_field_matrix_condition_8.reconstruction_derivative_bound hG hr i) (intermediate_field_matrix_condition_8.size j)

theorem PolynomialSpecializationData.reconstructed_coefficient_bound (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G) (hr : r + 1 ≤ intermediate_field_matrix_condition_8.m)
    {ω : HomogeneousMatrixFamily ρ} {g : ℕ} (hg : g ≤ G intermediate_field_matrix_condition_8.m)
    (hc : ∀ a b l, ∃ q, Bounded_1 g q ∧ specialise_1 θ q = ω.c a b l) (a : Fin ω.g)
    (i : Fin intermediate_field_matrix_condition_8.Z.n) : Alg_102 (G^[3] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y (extension_coordinates intermediate_field_matrix_condition_8.Z ω a i) := by
  let u : Fin (r + 1) ⊕ Fin (r + 1) → intermediate_field_matrix_condition_8.Z.K :=
    Sum.elim (fun l => aeval intermediate_field_matrix_condition_8.Z.ξ (ω.c a intermediate_field_matrix_condition_8.Z.o l)) fun l => intermediate_field_matrix_condition_8.Z.D i (intermediate_field_matrix_condition_8.Z.ξ l)
  have hu : ∀ j, Alg_102 (G^[2] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y (u j) := by
    rintro (l | l)
    · obtain ⟨q, hq, hq'⟩ := hc a intermediate_field_matrix_condition_8.Z.o l
      simpa [u, ← hq'] using intermediate_field_matrix_condition_8.specialized_polynomial_size_bound h_loc_23921 hq hg
    · simpa [u, ← intermediate_field_matrix_condition_8.weight_generator_eq] using intermediate_field_matrix_condition_8.radial_derivative_bound hG h_loc_23921 hr i (marked_index_space.exists_geometric_bound_of_generators l)
  have hb : r + 1 + 2 ≤ G^[2] intermediate_field_matrix_condition_8.m :=
    (Nat.add_le_add_right hr 2).trans
      ((hG.add_two_le_majorant_1 _).trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl))
  refine (h_loc_23921.exists_bounded_rational_representation intermediate_field_matrix_condition_8.reconstruction_field _ _).1 u _ hu ⟨∑ l, X (Sum.inl l) * X (Sum.inr l), 1,
    Bounded_1.mono (by simpa using hb) (bounded_sum_of_variable_products Finset.univ _ _), bounded_of_variable_or_constant _,
    by simp, ?_⟩
  simp [u, extension_coordinates, PointedFieldExtension.gram_form_eq_quadratic_of_sum]

theorem PolynomialSpecializationData.marked_index_comparison (b : B) (j : Fin intermediate_field_matrix_condition_8.Z.n) :
    intermediate_field_matrix_condition_8.Z.coordinate_power_vector (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b j =
      intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b)) / intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b) := by
  have h : aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs) / intermediate_field_matrix_condition_8.Z.ξ b ^ e = intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b) := by
    rw [← intermediate_field_matrix_condition_8.coordinate_pow_eq_specialization b, mul_div_cancel_right₀ _ (pow_ne_zero _ (intermediate_field_matrix_condition_8.coordinate_ne_zero_3 b))]
  simp only [PointedFieldExtension.coordinate_power_vector, h, Pi.smul_apply, smul_eq_mul, PointedFieldExtension.prime_factors_at_chart]
  rw [inv_mul_eq_div]

open Classical in
theorem PolynomialSpecializationData.homogeneous_specialization_bound_1 (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G) (hr : r + 1 ≤ intermediate_field_matrix_condition_8.m)
    {ω : HomogeneousMatrixFamily ρ} {g : ℕ} (hg : g ≤ G intermediate_field_matrix_condition_8.m)
    (hc : ∀ a b l, ∃ q, Bounded_1 g q ∧ specialise_1 θ q = ω.c a b l)
    (hs : (specialise_1 θ qs).IsHomogeneous e) (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f : intermediate_field_matrix_condition_8.Z.K}
    (hf : f ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b) :
    Alg_102 (G^[4] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y f := by
  have hW := intermediate_field_matrix_condition_8.reconstructed_coefficient_bound hG h_loc_23921 hr hg hc
  have hn : Fintype.card (Fin intermediate_field_matrix_condition_8.Z.n) ≤ G^[3] intermediate_field_matrix_condition_8.m := by
    rw [Fintype.card_fin]
    exact (Nat.le_succ_of_le intermediate_field_matrix_condition_8.scale_error_le_fourth_pow).trans (hr.trans (hG.le_iterate_of_growth 3 _))
  have h1 : 1 ≤ G^[2] intermediate_field_matrix_condition_8.m := le_trans (by omega) (hr.trans (hG.le_iterate_of_growth 2 _))
  have hdl : ∀ j, Alg_102 (G^[3] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y
      (intermediate_field_matrix_condition_8.Z.coordinate_power_vector (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b j) := by
    intro j
    rw [intermediate_field_matrix_condition_8.marked_index_comparison b j]
    exact bounded_quotient_algebraic_size h_loc_23921 _ h1 (intermediate_field_matrix_condition_8.radial_derivative_bound hG h_loc_23921 hr j _)
      (Alg_102.mono (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) (intermediate_field_matrix_condition_8.size _))
      (intermediate_field_matrix_condition_8.marked_weight_ne_zero hs log_height_le_of_size_bound hB b)
  rw [PointedFieldExtension.coordinate_value_finset, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
  rcases hf with ⟨I, -, rfl⟩ | ⟨⟨J, i₀⟩, -, rfl⟩
  · exact (h_loc_23921.exists_bounded_rational_representation _ _ (Fin intermediate_field_matrix_condition_8.Z.n)).2 _ hn fun i j => hW _ _
  · refine (h_loc_23921.exists_bounded_rational_representation _ _ (Fin intermediate_field_matrix_condition_8.Z.n)).2 _ hn fun i j => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · exact hdl j
    · exact hW _ _

open Classical in
theorem PolynomialSpecializationData.homogeneous_specialization_bound (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G) (hr : r + 1 ≤ intermediate_field_matrix_condition_8.m)
    {ω : HomogeneousMatrixFamily ρ} {g : ℕ} (hg : g ≤ G intermediate_field_matrix_condition_8.m)
    (hc : ∀ a b l, ∃ q, Bounded_1 g q ∧ specialise_1 θ q = ω.c a b l)
    (hs : (specialise_1 θ qs).IsHomogeneous e) (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : intermediate_field_matrix_condition_8.Z.K}
    (hf₀ : f₀ ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b)
    (eq_zero_of_rat_mul_integral : f₀ ≠ 0) (I : Fin intermediate_field_matrix_condition_8.Z.n → Fin ω.g) :
    Alg_102 (G^[7] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y
      ((intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I / f₀) ^ (G^[6] intermediate_field_matrix_condition_8.m) / intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b)) := by
  have h1 : 1 ≤ G^[4] intermediate_field_matrix_condition_8.m := le_trans (by omega) (hr.trans (hG.le_iterate_of_growth 4 _))
  have hs0 := intermediate_field_matrix_condition_8.marked_weight_ne_zero hs log_height_le_of_size_bound hB b
  have hx : Alg_102 (G^[5] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y (intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I / f₀) :=
    bounded_quotient_algebraic_size h_loc_23921 _ h1 (intermediate_field_matrix_condition_8.homogeneous_specialization_bound_1 hG h_loc_23921 hr hg hc hs log_height_le_of_size_bound hB b
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))))
      (intermediate_field_matrix_condition_8.homogeneous_specialization_bound_1 hG h_loc_23921 hr hg hc hs log_height_le_of_size_bound hB b hf₀) eq_zero_of_rat_mul_integral
  have h_le_210 : G^[5] intermediate_field_matrix_condition_8.m ≤ G^[6] intermediate_field_matrix_condition_8.m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have h_lt_382 : G intermediate_field_matrix_condition_8.m ≤ G^[6] intermediate_field_matrix_condition_8.m := hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl
  refine (h_loc_23921.exists_bounded_rational_representation intermediate_field_matrix_condition_8.reconstruction_field (G^[6] intermediate_field_matrix_condition_8.m) (Fin 2)).1
    ![intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I / f₀, intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b)] _
    (fun j => by fin_cases j; exacts [Alg_102.mono h_le_210 hx, Alg_102.mono h_lt_382 (intermediate_field_matrix_condition_8.size _)])
    ⟨X 0 ^ G^[6] intermediate_field_matrix_condition_8.m, X 1, bounded_var_pow _ _,
      Bounded_1.mono (h1.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)) (degree_coeff_bound_variable _),
      by simpa using hs0, ?_⟩
  simp [mul_div_cancel₀ _ hs0]

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
