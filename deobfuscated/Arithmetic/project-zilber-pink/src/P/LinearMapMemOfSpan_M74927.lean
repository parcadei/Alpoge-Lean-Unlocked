import P.ExistsUniformValuationBoundOfIsAlgebra_M08655
import P.ScaledBallMeanLeIntegral_M53216
import P.InvolutionPreservingRepresentation_M54188
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix Polynomial NumberField
open E (Equ_100)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation)
open polynomial_differentiation_condition_1 (com_124)

section
variable {a b c : Type} {p q n m k : ℕ}
theorem map_int_matrix_mul_1 [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (x : inv_smul_labelled_row_array p A) (y : inv_smul_labelled_row_array q B) : inv_smul_labelled_row_array (p * q) (A * B) := fun i j => by
  rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact IsIntegral.sum _ fun k _ => (x i k).mul (y k j)
theorem map_integral_matrix {A : Matrix a b ℂ} (x : inv_smul_labelled_row_array q A) (σ : InvariantTensorStabilizer) : inv_smul_labelled_row_array q (A.map σ) := fun i j => by
  simpa using (x i j).map (σ : ℂ →+* ℂ).toIntAlgHom
theorem matrix_valuation_sum {ι : Type} {s : Finset ι} {A : ι → Matrix a b ℂ} (x : ∀ i ∈ s, inv_smul_labelled_row_array q (A i)) : inv_smul_labelled_row_array q (∑ i ∈ s, A i) := fun i j => by
  rw [Finset.smul_sum, Matrix.sum_apply]; exact IsIntegral.sum _ fun k m => x k m i j
theorem exists_rational_multiple_matrix {A : transform_compatible n ℚ} (x : inv_smul_labelled_row_array q (com_124 A)) : ∃ B, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le B = (q : ℚ) • A := by
  choose B h using fun i j => analytic_continuation_of_tagged_preservation (r := q * A i j) (by simpa [com_124] using x i j)
  exact ⟨of B, Matrix.ext h⟩
theorem rational_action_mul (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin k) ℚ) (y : complex_coordinate_condition k ℝ) : aeval_eq_zero_iff_of_prime_relation A (aeval_eq_zero_iff_of_prime_relation B y) = aeval_eq_zero_iff_of_prime_relation (A * B) y :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (local_number_field_estimate (Rat.castHom ℝ) A B).symm)
theorem rat_cast_mem_iff {U : RootCorootAxioms n} {x : complex_coordinate_condition n ℚ} : Rat.castHom ℂ ∘ x ∈ exists_uniform_bound_of_small_sq_integral U ↔ x ∈ U :=
  ⟨fun h => finite_scale_index.L.mem_residue_set_iff.1 (finite_scale_index.L.mem_real_span_of_rational_duals.2 fun φ => by
    simpa [Function.comp_def, cartier_operator_of_perfect_field] using finite_scale_index.L.mem_cell_iff_scaled_bounds.1 h (φ ∘ₗ Complex.reLm.restrictScalars ℚ)),
  fun h => Submodule.subset_span ⟨x, h, funext fun i => Complex.ofReal_ratCast _⟩⟩
theorem linear_map_mem_of_span {U : RootCorootAxioms n} {V : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ x ∈ U, Rat.castHom ℂ ∘ x ∈ V) : exists_uniform_bound_of_small_sq_integral U ≤ V := Submodule.span_le.2 <| by
  rintro _ ⟨x, m, rfl⟩
  exact (congrArg (· ∈ V) (funext fun i => Complex.ofReal_ratCast (x i))).mpr (h x m)
theorem lie_subspace_of_subobject {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} (h : D.Sub U) : Lie.Sub D.L (exists_uniform_bound_of_small_sq_integral U) := fun x p y r => by
  rw [Lie.exists_integral_commutator_expansion, finite_scale_index.L.ad_mul_vec_eq_neg_swap]
  refine neg_mem (linear_map_mem_of_span (V := (exists_uniform_bound_of_small_sq_integral U).comap (ad D.L ℂ y).mulVecLin) (fun x p => show ad D.L ℂ y *ᵥ _ ∈ exists_uniform_bound_of_small_sq_integral U from ?_) p)
  rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap]
  refine neg_mem (linear_map_mem_of_span (V := (exists_uniform_bound_of_small_sq_integral U).comap (ad D.L ℂ _).mulVecLin) (fun y r => show ad D.L ℂ _ *ᵥ _ ∈ exists_uniform_bound_of_small_sq_integral U from ?_) r)
  rw [← valuation_bound_of_canonical_data, ← aeval_preserves_congruence]; exact rat_cast_mem_iff.2 (h x p y r)
end

variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)
theorem matrix_factor_eq_of_mul_eq (σ : InvariantTensorStabilizer) : b.J'.map σ * com_124 (finite_type_countable_fibre_relations ℚ b.ι) = ε.map σ := by
  rw [← complexify_map_aut σ, ← local_number_field_estimate, show com_124 (finite_type_countable_fibre_relations ℚ b.ι) = finite_type_countable_fibre_relations ℂ b.ι from Matrix.ext fun _ _ => Rat.cast_intCast _]
  have := congrArg (b.J' * ·) b.sec_103.2.2.2.1
  simp only [← Matrix.mul_assoc, b.sec_103.1, b.sec_103.2.2.1] at this
  rw [this]
theorem matrix_denominator_of_inverse {A : growth_subalgebra D₁.n} {t : GL (Fin D.n) ℂ} (u : b.bounded_lattice_pairs_of_mem A t.1) {p : ℕ} (p0 : 0 < p) (x : inv_smul_labelled_row_array p t.1) (y : inv_smul_labelled_row_array p t⁻¹.1) :
    polynomial_ideal_point_set_condition (q * (p * q)) A.1 := by
  have H {B : transform_compatible D₁.n ℚ} {s} (e : b.J' * com_124 B = s * b.J') (x : inv_smul_labelled_row_array p s) := exists_rational_multiple_matrix (A := B) (q := q * (p * q)) (by
    rw [matrix_eq_sum_conjugate_projections b (com_124 B)]
    exact matrix_valuation_sum fun σ _ => map_int_matrix_mul_1 (map_integral_matrix b.rat.2.2.1 σ) (by rw [← complexify_map_aut σ, ← local_number_field_estimate, e]; exact map_integral_matrix (map_int_matrix_mul_1 x b.rat.2.2.2.1) σ))
  obtain ⟨B, hB⟩ := H u.2 x
  obtain ⟨B', hB'⟩ := H (B := A⁻¹.1) (by
    rw [← Matrix.one_mul (b.J' * _), ← t.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc t.1, ← u.2, Matrix.mul_assoc,
      show com_124 A.1 * com_124 A⁻¹.1 = 1 from (GeneralLinearGroup.map (Rat.castHom ℂ) A).mul_inv, Matrix.mul_one]; rfl) y
  have := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  exact ⟨by positivity, ((isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero, B, B', hB, Matrix.coe_units_inv A ▸ hB'⟩
theorem ext_map_witt_lift {K K' : Type} [Field K] [Field K'] (f : K →+* K') (A : transform_compatible D.n K) : (b.ext K A).map f = b.ext K' (A.map f) := by
  rw [Int_101.ext, ← RingHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, local_number_field_estimate, local_number_field_estimate]
  congr 1
  · exact congrArg (· * A.map f) (Matrix.ext fun _ _ => map_intCast f _)
  · exact Matrix.ext fun _ _ => map_intCast f _
theorem determinant_fiber_bound_1 (hE : intermediate_field_matrix_condition_4) (hA : integral_field_condition) (hε : ε ∈ exists_common_valuation_denominator D.L ℂ) (M : ℕ) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) :
    ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ β ∈ D₁.norm_kronecker_eq_mul M, finite_type_countable_fibre_relations ℚ b.ι * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1 = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le β.1 * finite_type_countable_fibre_relations ℚ b.ι := fun γ m => by
  obtain ⟨a, c⟩ := (((hA D).2.1 M _ M0).2 lie_word_functional_list).1 ⟨γ, m, rfl⟩
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ b hε).1 ℚ (Rat.castHom ℂ)
  have e := (hΦ ⟨_, a.1⟩).2.1
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨β, p, r⟩ := (((hA D₁).2.1 M (Φ ⟨_, a.1⟩).1 M0).2 lie_word_functional_list).2 ⟨((hA D₁).1 _ (Φ _).2).2.2 ⟨_, b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 _ frame_residual, by
    rw [rational_action_mul, e, ← rational_action_mul]; exact b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 _ ((((hA D).1 _ a.1).2.1.1 a).2.2.2 _ frame_residual)⟩, fun l => by
      have H (k : G D.L ℚ) (h : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (admissible_polynomial_family_estimate l k.1).1 ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(M : ℚ_[l])‖| ((admissible_polynomial_family_estimate l k.1).1 - 1)) :
          SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (admissible_polynomial_family_estimate l (Φ k).1).1 ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(M : ℚ_[l])‖| ((admissible_polynomial_family_estimate l (Φ k).1).1 - 1) := by
        rw [show (admissible_polynomial_family_estimate l (Φ k).1).1 = b.ext _ (admissible_polynomial_family_estimate l k.1).1 from (congrArg (Matrix.map · _) (hΦ k).1).trans (ext_map_witt_lift b _ _), extend_sub_one]
        exact ⟨separating_level_coordinates_ext b one_pos.le h.1, separating_level_coordinates_ext b (abs_nonneg _) h.2⟩
      refine level_bounds_and_inverse.2 ⟨map_mem_generated_group _ (Φ _).2, H _ (level_bounds_and_inverse.1 (c l)).2.1, ?_⟩
      simpa only [map_inv, Subgroup.coe_inv] using H ⟨_, a.1⟩⁻¹ (level_bounds_and_inverse.1 (c l)).2.2⟩
  rw [← r] at e
  exact ⟨β, p, e.symm⟩

theorem matrix_descent_of_fixed_points (fx : ∀ (F : Equ_100) [FiniteDimensional ℚ F] z, (∀ σ : InvariantTensorStabilizer, characters_agree_on_domain F σ (.refl ℂ) → σ z = z) → z ∈ F) : indexed_polynomial_row.matrix_submodule_generation_criterion := by
  intro hC hO hT hR hD hB hE hA D h_loc_14320
  obtain ⟨eq_zero_of_forall_lie_eq_zero, hT⟩ := hT D
  obtain ⟨nat_matrix_to_real, hR⟩ := hR D h_loc_14320
  obtain ⟨q₀, q0, hC⟩ := hC D.n
  obtain ⟨continuous_dbar_norm_sq_sum, hD⟩ := hD ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  obtain ⟨coordinate_transform, hB⟩ := hB D h_loc_14320 ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  refine ⟨coordinate_transform, (((eq_zero_of_forall_lie_eq_zero + 2) * nat_matrix_to_real + 2) * continuous_dbar_norm_sq_sum + 2) * coordinate_transform + ((eq_zero_of_forall_lie_eq_zero + 2) * nat_matrix_to_real + (((eq_zero_of_forall_lie_eq_zero + 2) * nat_matrix_to_real + 2) * continuous_dbar_norm_sq_sum + 2) * coordinate_transform) + 1, fun y U B am exi_145 homogeneous_relation_matrix => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am exi_145 homogeneous_relation_matrix
  obtain ⟨R, q, hq, definable_coordinate_bounds, dg, derivation_residue_set⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := roots_mul_cyclotomic_factor (minpoly.ne_zero_of_finite ℚ δ) q0 derivation_residue_set
  obtain ⟨M, leibniz_defect_le_1⟩ : ∃ M : Equ_100, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, logarithmic_error_bound_1, hS⟩, fd, rk, cm⟩ := exists_bounded_conjugate_fields (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) definable_coordinate_bounds.pt.2.1 r2 leibniz_defect_le_1
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have h_mem_2060 : ζ ∈ M := leibniz_defect_le_1 ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have h_loc_20385 (j) : matrix_defined_over_coordinates M (R.π j) := fun a c => leibniz_defect_le_1 ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((definable_coordinate_bounds.pr j).2.2.1 a c)
  have h_loc_1633 := hζ.ne_zero q0.ne'
  have h_loc_21138 (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, h_loc_24023, mF⟩ : ∃ F : Equ_100, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ RingOperationFiltration, inf_le_left, fun _ => Iff.rfl⟩
  have definable_generated_function_algebra {A : transform_compatible D.n ℂ} (p : matrix_defined_over_coordinates M A) (r : A.map (starRingAut : InvariantTensorStabilizer) = A) : matrix_defined_over_coordinates F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion h_loc_24023).toLinearMap (IntermediateField.inclusion h_loc_24023).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : InvariantTensorStabilizer) = R.π (R.polynomial_family_relation_of_det_bound j) := (definable_coordinate_bounds.pr j).2.2.2.2.1
  have valuation_extension_of_weighted_sequences : exists_uniform_bound_of_small_sq_integral 𝔱 ≤ exists_uniform_bound_of_small_sq_integral U := Submodule.span_mono (Set.image_mono le)
  have exists_subst_hom_preserving_constant {a} (m : a ∈ exists_uniform_bound_of_small_sq_integral U) := projection_zero_or_mem R (fun s p => lie_subspace_of_subobject am.2.1 s (valuation_extension_of_weighted_sequences p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => h_loc_14320.1 (sub_mem_of_equal_images Complex.ofRealHom (((finite_scale_index.L.eq_zero_of_ad_eq_zero D.mem
    (matrix_ext_of_eval_eq fun a => ((R.isolate_weight_component _ (coordinate_estimate_bound R le_rfl e.elim)).1 _ (coordinate_estimate_bound R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (torsion_valuation_of_unit_order _).symm))
  obtain ⟨ε, hε, e1, e2, spe_100⟩ := exists_eigenprojector R D.mem i
  have h_loc_1502 {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := matrix_ext_of_eval_eq fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have finite_prime_condition_of_max_valuation_diff (σ : InvariantTensorStabilizer) (g : characters_agree_on_domain F σ (.refl ℂ)) : ε * ε.map σ = ε := (spe_100 _ (valuation_compatible_homogeneous σ hε) 1 (by
    have p : (R.π i + R.π (R.polynomial_family_relation_of_det_bound i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.proj_comp_smul_add i).2.1, (R.proj_comp_smul_add i).2.2.1 _ fun e => by have := root_entry_neg R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.polynomial_family_relation_of_det_bound i)).map σ = R.π i + R.π (R.polynomial_family_relation_of_det_bound i) := map_eq_of_agree_on_coordinates (definable_generated_function_algebra (A := R.π i + R.π (R.polynomial_family_relation_of_det_bound i)) (fun a c => add_mem (h_loc_20385 _ a c) (h_loc_20385 _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, root_negation_involutive R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← local_number_field_estimate, mul_add, h_loc_1502 e1, h_loc_1502 e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (h_loc_24023 m) σ).1, by
      rw [← (cm z (h_loc_24023 m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion h_loc_24023).toLinearMap) (IntermediateField.inclusion h_loc_24023).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← finite_prime_condition_of_max_valuation_diff σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, local_number_field_estimate, exists_polynomial_period_bound, denominator_matrices_commute D (valuation_compatible_homogeneous σ hε) hε, finite_prime_condition_of_max_valuation_diff σ g,
        finite_prime_condition_of_max_valuation_diff σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (finite_prime_condition_of_max_valuation_diff _ characters_agree_refl)
    (fun z => (R.proj_comp_smul_add i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (commutes_projector_and_preserves_eigenline R (fun s _ => c s) i).2.imp (spe_100 ω c)
  have valuation_subring_coordinate_criterion {A : transform_compatible D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : inv_smul_labelled_row_array q A := fun a c => by
    rw [eq_one_add_sum_eigenprojections R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (matrix_valuation_sum (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((h_loc_21138 _).sub isIntegral_one).mul ((definable_coordinate_bounds.pr j).2.1 a c)
  have : ∀ j, ∃ A : growth_subalgebra D₁.n, (D₁.Hom D₁ A.1 ∧ polynomial_ideal_point_set_condition (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ finite_type_countable_fibre_relations ℚ b.ι *ᵥ a = finite_type_countable_fibre_relations ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ finite_type_countable_fibre_relations ℚ b.ι *ᵥ a = finite_type_countable_fibre_relations ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ exists_uniform_bound_of_small_sq_integral U) := fun j => by
    obtain ⟨ν, n1, power_growth_estimate_of_le_pow⟩ : ∃ ν, (R.z j ∉ exists_uniform_bound_of_small_sq_integral U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ exists_uniform_bound_of_small_sq_integral U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ exists_uniform_bound_of_small_sq_integral U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (projector_data_mono R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (lie_subspace_of_subobject am.2.1)
          (fun k m => (exists_subst_hom_preserving_constant (mul_vec_mem_of_span starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← aeval_preserves_congruence, (R.proj_comp_smul_add k).2.1, ← torsion_valuation_of_unit_order (starRingAut : InvariantTensorStabilizer)]; exact mt (sub_mem_of_equal_images _) (R.proj_comp_smul_add k).1
    obtain ⟨t, g, t1, t2⟩ := exists_diagonal_weight_action R ν h_loc_1633
    have h_mem_1071 : ∀ s ∈ exists_uniform_bound_of_small_sq_integral U, t.1 *ᵥ s = s := fun s m => coordinate_estimate_bound R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (exists_subst_hom_preserving_constant m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (power_growth_estimate_of_le_pow k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [eq_one_add_sum_eigenprojections R t1 t2]
      refine definable_generated_function_algebra (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem h_mem_2060 _) (one_mem _)) (h_loc_20385 k a c)
      · rw [Matrix.map_add _ (map_add _), supported_monomial_degree_bound]
        refine congrArg _ ((map_sum (starRingAut : InvariantTensorStabilizer).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (root_negation_involutive R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, root_entry_neg, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ exists_uniform_bound_of_small_sq_integral U, com_124 A.1 *ᵥ com_124 (finite_type_countable_fibre_relations ℚ b.ι) *ᵥ s = com_124 (finite_type_countable_fibre_relations ℚ b.ι) *ᵥ s := fun s m => vec_eq_of_conjugate_products b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, matrix_factor_eq_of_mul_eq, ← local_number_field_estimate, ← (mem_weight_space_iff.1 g).2 _ hε, ← stabilizer_comp_symm σ s, ← aeval_preserves_congruence, ← aeval_preserves_congruence,
        ← mulVec_mulVec, h_mem_1071 _ (mul_vec_mem_of_span σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ aeval_eq_zero_iff_of_prime_relation C w = com_124 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (aeval_preserves_congruence _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have distinguished_field_element_1 := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, distinguished_field_element_1, ?_⟩)).2.2, matrix_denominator_of_inverse b u definable_coordinate_bounds.pt.2.1 (valuation_subring_coordinate_criterion t1 t2)
      (valuation_subring_coordinate_criterion (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => mem_iff_fixed.1 (inv_mem (mem_iff_fixed.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => sub_mem_of_equal_images (Rat.castHom ℂ) (by rw [aeval_preserves_congruence, aeval_preserves_congruence]; exact fU _ (rat_cast_mem_iff.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [sub_mem_of_equal_images Complex.ofRealHom (x := aeval_eq_zero_iff_of_prime_relation A.1 (aeval_eq_zero_iff_of_prime_relation _ y)) (y := aeval_eq_zero_iff_of_prime_relation _ y) (by
        rw [rc, rc]
        exact fU _ (finite_scale_index.L.mem_cell_iff_scaled_bounds.2 fun φ => finite_scale_index.L.mem_real_span_of_rational_duals.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ h_loc_1633), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * com_124 (finite_type_countable_fibre_relations ℚ b.ι) = ε := matrix_factor_eq_of_mul_eq b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [aeval_preserves_congruence] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (commutes_projector_and_preserves_eigenline R (fun s m => by rw [(mem_weight_space_iff.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have eval_eq_zero_of_aeval_eq_zero_of_indep := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1
  have h1 := exists_uniform_valuation_bound_of_is_algebraic le_rfl hq
  have pol_105 := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  refine ⟨D₁, finite_type_countable_fibre_relations ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.eval_eq_zero_of_aeval_eq_zero_of_indep.1, n1, ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.1.imp fun _ p => ⟨p.1, p.2.1.trans pol_105, p.2.2⟩, eval_eq_zero_of_aeval_eq_zero_of_indep.2⟩,
    add_mul_mul_le_pow h1 (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic h1 (hD M F S q rk logarithmic_error_bound_1 h_loc_24023 hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => rat_cast_mem_iff.1 ?_⟩,
    determinant_fiber_bound_1 b hE hA hε⟩
  have m := coordinate_estimate_bound R valuation_extension_of_weighted_sequences fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := exists_analytic_local_left_inverse eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  refine coordinate_estimate_bound R valuation_extension_of_weighted_sequences fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← supported_monomial_degree_bound (Rat.castHom ℂ), ← hI, local_number_field_estimate, ← mulVec_mulVec]
  refine (congrArg _ (vec_eq_of_conjugate_products b fun σ => ?_)).trans (mulVec_zero _)
  have := (exists_subst_hom_preserving_constant (mul_vec_mem_of_span σ m) j).resolve_right n
  rw [aeval_preserves_congruence, mulVec_mulVec, ← (commutes_projector_and_preserves_eigenline R (fun s _ => valuation_compatible_homogeneous σ hε s) j).1, ← matrix_factor_eq_of_mul_eq b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end finite_scale_index.finitary_prime_condition.Adj_101
