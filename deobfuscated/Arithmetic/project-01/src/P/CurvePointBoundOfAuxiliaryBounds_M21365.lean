import P.MatrixBoundsOfEntrywiseApprox_M73508
import P.EventuallyConstantAdjoinOfUltralimit_M54803

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace scaled_corrections_mem_valuation_subring

theorem to_real_mul (A B : upper_half_plane_relation g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem eq_zero_of_residue_pairings (h5 : lie_trace_nondegeneracy) {𝔩 : Lie g} {x : WittCoordinateLift g} (n : lie_subspace_compatible 𝔩 x) {C : upper_half_plane_relation g ℚ} (hC : C ∈ 𝔩)
    (h : ∀ Y ∈ 𝔩, (C * Y).trace = 0) : C = 0 := by
  have := (h5 g 𝔩 x n).2.1 (toR C) (Submodule.subset_span ⟨C, hC, rfl⟩) fun Z int_109 => by
    induction int_109 using Submodule.span_induction with
    | mem Z int_109 =>
      obtain ⟨Y, hY, rfl⟩ := int_109
      have e : (toR (C * Y)).trace = ((C * Y).trace : ℚ) := by simp [toR, Matrix.trace]
      have := h Y hY
      change (toR C * toR Y).trace = 0
      rw [← to_real_mul, e, this, Rat.cast_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
    | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
  ext i j
  exact Rat.cast_eq_zero.1 (congrFun (congrFun this i) j)

def enumerate_value_tests (𝔩 : Lie g) : Set ((upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ) × Submodule ℚ (upper_half_plane_relation g ℚ)) :=
  {p | p = (submodule_bound_of_analytic_estimates g, ⊥) ∨ ∃ Y : upper_half_plane_relation g ℤ, PlaceSpecialization Y ∧ (exists_derivation_over_algebraic_extension Y ∈ 𝔩 ∧ p = (exists_integral_commutator_expansion (exists_derivation_over_algebraic_extension Y), 𝔩.toSubmodule) ∨
    (∀ A ∈ 𝔩, exists_derivation_over_algebraic_extension Y * A = A * exists_derivation_over_algebraic_extension Y) ∧ p = (exists_integral_commutator_expansion (exists_derivation_over_algebraic_extension Y), ⊥))}
def o153732 (𝔩 : Lie g) : Submodule ℚ (upper_half_plane_relation g ℚ) := ⨅ p ∈ enumerate_value_tests 𝔩, p.2.comap p.1
theorem mem_lie_iff_value_tests {𝔩 : Lie g} {A : upper_half_plane_relation g ℚ} : A ∈ o153732 𝔩 ↔ ∀ p ∈ enumerate_value_tests 𝔩, p.1 A ∈ p.2 := by
  simp [o153732, Submodule.mem_iInf]
theorem mem_of_nat_smul_mem {U : Submodule ℚ (upper_half_plane_relation g ℚ)} {D : ℕ} (hD : 0 < D) {A : upper_half_plane_relation g ℚ} (h : (D : ℚ) • A ∈ U) : A ∈ U :=
  (U.smul_mem_iff (Nat.cast_ne_zero.2 hD.ne')).1 h

theorem commutator_mem_subspace (h5 : lie_trace_nondegeneracy) {𝔩 : Lie g} {x : WittCoordinateLift g} (n : lie_subspace_compatible 𝔩 x) {A B : upper_half_plane_relation g ℚ} (hA : A ∈ o153732 𝔩) (hB : B ∈ o153732 𝔩) :
    A * B - B * A ∈ 𝔩 := by
  have norm : ∀ C ∈ o153732 𝔩, ∀ Y ∈ 𝔩, C * Y - Y * C ∈ 𝔩 := fun C hC Y hY => by
    obtain ⟨D, hD, Y', e⟩ := den_mul_matrix_eq_one Y
    have m : exists_derivation_over_algebraic_extension Y' ∈ 𝔩 := e ▸ 𝔩.smul_mem _ hY
    have := mem_lie_iff_value_tests.1 hC _ (Or.inr ⟨Y', place_specialization_cast_iff.1 (n.2.1 _ m), Or.inl ⟨m, rfl⟩⟩)
    refine mem_of_nat_smul_mem (U := 𝔩.toSubmodule) hD ?_
    rwa [commutator_eq_1, e, mul_smul_comm, smul_mul_assoc, ← smul_sub] at this
  obtain ⟨N, hN, den⟩ := (h5 g 𝔩 x n).2.2.1
  obtain ⟨D, hD, B', e⟩ := den_mul_matrix_eq_one B
  obtain ⟨C, hC, separable_extension_valuation_aux⟩ := den B'
  have mul_pair_indexed_matrix_apply : (N : ℚ) • exists_derivation_over_algebraic_extension B' ∈ o153732 𝔩 := (o153732 𝔩).smul_mem _ (e ▸ (o153732 𝔩).smul_mem _ hB)
  have component_mul_projection_apply : exists_derivation_over_algebraic_extension ((N : ℤ) • B' - C) = (N : ℚ) • exists_derivation_over_algebraic_extension B' - exists_derivation_over_algebraic_extension C := by rw [matrix_extension_sub, rational_matrix_int_smul, Int.cast_natCast]
  have lower_block_projection_1 : PlaceSpecialization ((N : ℤ) • B' - C) := by
    rw [← place_specialization_cast_iff, component_mul_projection_apply]
    have a : submodule_bound_of_analytic_estimates g ((N : ℚ) • exists_derivation_over_algebraic_extension B') = 0 := mem_lie_iff_value_tests.1 mul_pair_indexed_matrix_apply _ (Or.inl rfl)
    have b : submodule_bound_of_analytic_estimates g (exists_derivation_over_algebraic_extension C) = 0 := n.2.1 _ hC
    have : submodule_bound_of_analytic_estimates g ((N : ℚ) • exists_derivation_over_algebraic_extension B' - exists_derivation_over_algebraic_extension C) = 0 := by rw [map_sub, a, b, sub_zero]
    exact this
  have coordinate_field_const : ∀ Y ∈ 𝔩, exists_derivation_over_algebraic_extension ((N : ℤ) • B' - C) * Y = Y * exists_derivation_over_algebraic_extension ((N : ℤ) • B' - C) := fun Y hY => by
    rw [component_mul_projection_apply, ← sub_eq_zero]
    refine eq_zero_of_residue_pairings h5 n ?_ fun Y' hY' => ?_
    · have := 𝔩.sub_mem (norm _ mul_pair_indexed_matrix_apply Y hY) (𝔩.lie_mem hC hY)
      convert this using 1
      rw [LieRing.of_associative_ring_bracket]; noncomm_ring
    · have := separable_extension_valuation_aux _ (𝔩.lie_mem hY hY')
      rw [LieRing.of_associative_ring_bracket] at this
      generalize (N : ℚ) • exists_derivation_over_algebraic_extension B' - exists_derivation_over_algebraic_extension C = P at *
      rw [mul_sub, trace_sub] at this
      rw [sub_mul, trace_sub, mul_assoc P, mul_assoc Y, trace_mul_comm Y, mul_assoc P]
      exact this
  have z : exists_integral_commutator_expansion (exists_derivation_over_algebraic_extension ((N : ℤ) • B' - C)) A = 0 := mem_lie_iff_value_tests.1 hA _ (Or.inr ⟨_, lower_block_projection_1, Or.inr ⟨coordinate_field_const, rfl⟩⟩)
  rw [commutator_eq_1, component_mul_projection_apply, e] at z
  refine mem_of_nat_smul_mem (U := 𝔩.toSubmodule) hD (mem_of_nat_smul_mem hN ?_)
  have : (N : ℚ) • (D : ℚ) • (A * B - B * A) = A * exists_derivation_over_algebraic_extension C - exists_derivation_over_algebraic_extension C * A := by
    rw [← sub_eq_zero, ← z]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel
  rw [this]; exact norm A hA _ hC

theorem intertwining_of_inverse_relations {R ι : Type} [Ring R] [Fintype ι] (u v A Y : R) (δ δ' β β' : ι → R) (D : ℤ) (n : ι → ℤ)
    (unflatten_column : u * v = 1) (hδ : ∀ i, δ' i * δ i = 1) (valuation_eq_one_iff_mem_and_inv : v * u = 1) (hβ : ∀ i, β i * β' i = 1)
    (e : ∀ i, u * δ i = β i * u)
    (h : D • (A * (v * Y * u) - v * Y * u * A) = ∑ i, n i • (δ i * (v * Y * u) * δ' i - v * Y * u)) :
    D • (u * A * v * Y - Y * (u * A * v)) = ∑ i, n i • (β i * Y * β' i - Y) := by
  have h_loc_5867 : ∀ z, u * (v * z) = z := fun z => by rw [← mul_assoc, unflatten_column, one_mul]
  have e1 : ∀ i, β i = u * δ i * v := fun i => by rw [e, mul_assoc, unflatten_column, mul_one]
  have e2 : ∀ i, β' i = u * δ' i * v := fun i => by
    have : u * δ' i * v * β i = 1 := by
      rw [e1, mul_assoc (u * δ' i), ← mul_assoc v, ← mul_assoc v, valuation_eq_one_iff_mem_and_inv, one_mul, mul_assoc u, ← mul_assoc (δ' i),
        hδ, one_mul, unflatten_column]
    rw [← mul_one (u * δ' i * v), ← hβ i, ← mul_assoc, this, one_mul]
  have := congrArg (fun z => u * z * v) h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, unflatten_column, h_loc_5867,
    mul_one] at this
  simp only [e2, mul_assoc]
  simp only [e1, mul_assoc]
  exact this

theorem curve_point_bound_of_auxiliary_bounds (h5 : lie_trace_nondegeneracy) (hlo_156 : lie_normalizer_reduction_2) (c0 : uniformized_torsion_subgroup) (c2 : card_common_zeros_le_of_not_dvd) (finite_matrix_property_holds_1 : polynomial_comparison_principle_1) (curve_point_vanishing_of_fiber_hypotheses : vanishing_of_many_curve_points_2) : curve_point_bound_3 := by
  intro g M 𝒯 ρ x' x u 𝔩 h_arg_6425 B l mk ht gen hx' lie_comparison_of_sequence_inclusion ht' mono
  obtain ⟨⟨u', mk', hu'⟩, germ_rigidity_of_local_constancy⟩ := c0 g ρ x' x u mk
  have finite_prime_weights : ∀ δ ∈ trace_span_of_paired_scalars g M, arithmeticAction_1 δ.1 x' ∈ B → ∀ N, 0 < N → ∃ β : GermExpressionBound g, congruent_at_prime N (u N * δ.1) (β.1 * u N) ∧
      RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension β.1) 𝔩 𝔩 ∧ ∀ z : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → exists_derivation_over_algebraic_extension β.1 * z = z * exists_derivation_over_algebraic_extension β.1 := by
    intro δ hδ hB N hN
    have transpose_mul_form_eq_form_mul : 0 < 4 * N := by omega
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := lie_comparison_of_sequence_inclusion _ transpose_mul_form_eq_form_mul _ hB
    obtain ⟨β, rfl, cβ⟩ := germ_rigidity_of_local_constancy δ q u₁ m₁
    have k : ∀ K, 0 < K → K ∣ 4 * N → congruent_at_prime K (u K * δ.1) (β.1 * u K) := fun K a b =>
      congruent_at_prime_trans (congruent_intertwiner_mul (congruent_at_prime_symm (congruent_at_prime_of_dvd mk m₁ transpose_mul_form_eq_form_mul b c₁)) (congruent_at_prime_refl _ _)) (cβ K a)
    obtain ⟨a, b⟩ := c2 g 𝔩 x β ht (gen.2 β hq)
    refine ⟨β, k N hN (Dvd.intro_left 4 rfl), a, b ?_⟩
    have e1 := congruent_iff_eq_add_smul.1 (k 4 (by norm_num) (Dvd.intro N rfl))
    have e2 := congruent_iff_eq_add_smul.1 (hu' 4 (by norm_num)).2.1
    rw [map_mul, map_mul] at e1
    rw [map_mul, map_one] at e2
    have spe_100 : pow_100 4 β.1 = pow_100 4 (u 4) * pow_100 4 δ.1 * pow_100 4 (u' 4) := by rw [e1, mul_assoc, e2, mul_one]
    refine (trace_span_congruent_one_or_neg_one l hδ).imp (fun h => ?_) fun h => ?_ <;> rw [congruent_iff_eq_add_smul] at h ⊢ <;> rw [spe_100, h] <;> simp [e2]
  have shifted_commutator_sandwich_eq_zero : FinitePrefixPermutation u h_arg_6425.toSubmodule (o153732 𝔩) := by
    intro N hN A hA
    have coordinate_row_pairing : PlaceSpecialization A := place_specialization_cast_iff.1 (ht'.1.2.1 _ hA)
    obtain ⟨n, c, δ, hδ, ad⟩ := mono _ hA
    obtain ⟨F, hF, r, hr⟩ := exists_common_matrix_denominator c
    have h_loc_14578 : ∀ Y : upper_half_plane_relation g ℤ, PlaceSpecialization Y →
        (F : ℤ) • (A * Y - Y * A) = ∑ i, r i • ((δ i).1 * Y * (δ i)⁻¹.1 - Y) := fun Y hY => by
      apply integral_matrix_transform_injective
      simp only [transform_finset_sum, rational_matrix_int_smul, matrix_extension_sub, germ_value_mul, ad _ (place_specialization_cast_iff.2 hY), Finset.smul_sum, smul_smul, ← hr,
        Int.cast_natCast]
    have main : ∀ Y : upper_half_plane_relation g ℤ, PlaceSpecialization Y → ∀ K, 0 < K → ∃ β : Fin n → GermExpressionBound g, (∀ i, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (β i).1) 𝔩 𝔩 ∧
        ∀ z : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → exists_derivation_over_algebraic_extension (β i).1 * z = z * exists_derivation_over_algebraic_extension (β i).1) ∧ ∃ Z : upper_half_plane_relation g ℤ,
        ((F * 2 : ℕ) : ℚ) • exists_integral_commutator_expansion (exists_derivation_over_algebraic_extension Y) (exists_derivation_over_algebraic_extension (u K * A * u' K)) - (K : ℚ) • exists_derivation_over_algebraic_extension Z =
          ∑ i, ((r i * 2 : ℤ) : ℚ) • (exists_derivation_over_algebraic_extension (β i).1 * exists_derivation_over_algebraic_extension Y * (exists_derivation_over_algebraic_extension (β i).1)⁻¹ - exists_derivation_over_algebraic_extension Y) := by
      intro Y hY K hK
      choose β hβ using fun i => finite_prime_weights (δ i) (hδ i).1 ((hδ i).2 x' hx') K hK
      have e := congrArg (pow_100 K) (h_loc_14578 _ (symplectic_projection_condition (u' K * Y * u K)))
      have w : pow_100 K (u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ) =
          (2 : ℤ) • (pow_100 K (u' K) * pow_100 K Y * pow_100 K (u K)) := by
        have j : pow_100 K (J (Fin g) ℤ) = J (Fin g) (ZMod K) := map_matrix_symplectic_form _
        have t : pow_100 K (u' K * Y * u K)ᵀ = (pow_100 K (u' K * Y * u K))ᵀ := rfl
        rw [map_add, map_mul (pow_100 K) _ (J (Fin g) ℤ), map_mul (pow_100 K) (J (Fin g) ℤ), j, t,
          symplectic_transpose_eq_self (place_specialization_mul mk' hK (hu' K hK).1 hY), two_zsmul, map_mul, map_mul]
      generalize u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ = W at e w
      simp only [map_zsmul, map_sum, map_sub, map_mul, w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at e
      have e' := intertwining_of_inverse_relations (pow_100 K (u K)) (pow_100 K (u' K)) (pow_100 K A) (pow_100 K Y) (fun i => pow_100 K (δ i).1)
        (fun i => pow_100 K (δ i)⁻¹.1) (fun i => pow_100 K (β i).1) (fun i => pow_100 K (β i)⁻¹.1) _ _
        (by simpa using congruent_iff_eq_add_smul.1 (hu' K hK).2.1) (fun i => by rw [← map_mul, inv_val_mul_val, map_one])
        (by simpa using congruent_iff_eq_add_smul.1 (hu' K hK).1) (fun i => by rw [← map_mul, val_mul_inv_val, map_one])
        (fun i => by simpa using congruent_iff_eq_add_smul.1 (hβ i).1) e
      have cg : congruent_at_prime K (((F : ℤ) * 2) • (u K * A * u' K * Y - Y * (u K * A * u' K)))
          (∑ i, (r i * 2) • ((β i).1 * Y * (β i)⁻¹.1 - Y)) := by
        rw [congruent_iff_eq_add_smul]
        simp only [map_zsmul, map_sum, map_sub, map_mul]
        exact e'
      obtain ⟨Z, int_109⟩ := cast_sub_smul_eq cg
      refine ⟨β, fun i => (hβ i).2, Z, ?_⟩
      generalize u K * A * u' K = A' at int_109 ⊢
      simp only [transform_finset_sum, rational_matrix_int_smul, matrix_extension_sub, germ_value_mul] at int_109
      simp only [inverse_matrix_mul_self, commutator_eq_1]
      rw [← int_109]; push_cast; rfl
    obtain ⟨D, hD, h⟩ := mab_100 finite_matrix_property_holds_1 (enumerate_value_tests 𝔩) (fun K => u K * A * u' K) (by
      rintro _ (rfl | ⟨Y, hY, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩)
      · exact ⟨1, one_pos, fun K hK => scaled_derivation_mem_bot (place_specialization_mul mk hK (hu' K hK).2.1 coordinate_row_pairing)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        exact ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (((hβ i).1 _).1 m) m)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        refine ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_⟩
        rw [(hβ i).2 _ m, inverse_matrix_mul_self, mul_assoc, ← germ_value_mul, val_mul_inv_val, extension_map_one, mul_one, sub_self]
        exact Submodule.zero_mem _)
    obtain ⟨C, hC, tot_100⟩ := h N hN
    have p := Nat.mul_pos hD hN
    have d : N ∣ D * N := Dvd.intro_left D rfl
    refine ⟨C, mem_lie_iff_value_tests.2 hC, ?_⟩
    have a := congruent_intertwiner_mul (congruent_intertwiner_mul (congruent_at_prime_symm (mk.cyclotomic_exponents_compatible N _ p d)) (congruent_at_prime_refl N A)) (congruent_of_dvd d (hu' _ p).1)
    rw [mul_one, ← mul_assoc] at a
    exact congruent_at_prime_trans (congruent_at_prime_symm a) (congruent_intertwiner_mul tot_100 (congruent_at_prime_symm (mk.cyclotomic_exponents_compatible N _ p d)))
  intro N hN A hA
  obtain ⟨C, hC, tot_100⟩ := (curve_point_vanishing_of_fiber_hypotheses g u mk.cyclotomic_exponents_compatible (exists_inverse_mod_level c0 mk) _ _ shifted_commutator_sandwich_eq_zero).2.2 N hN A (((hlo_156 g h_arg_6425 x').2 ht').2.1 _ hA)
  refine ⟨C, (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ hC, tot_100⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact commutator_mem_subspace h5 ht.1 ha hb

end scaled_corrections_mem_valuation_subring
end SiegelGeometry
