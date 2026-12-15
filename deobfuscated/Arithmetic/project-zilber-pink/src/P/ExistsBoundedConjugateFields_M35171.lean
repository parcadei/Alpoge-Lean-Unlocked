import P.ComplexStructureFactorIdentities_M81354

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 mem_fixed_kernel_iff norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
open B (mem_stabilizer_iff_1 exists_extension_matrix_data)
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {𝔱 V : RootCorootAxioms D.n} {N d : ℕ} {z : complex_coordinate_condition D.n ℤ} {f : Polynomial ℤ}

theorem valuation_eq_one_of_not_dvd_2 (h : ¬ l ∣ N) : ‖(N : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Fact.out : l.Prime).coprime_iff_not_dvd.2 h)
theorem local_condition_of_not_dvd (h : Adj_100 D 𝔱 N z f d) (n : ¬ l ∣ d) : coordinate_comparison D.L (coordinate_lift_mul_vec (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z) : complex_coordinate_condition D.n ℚ_[l]) := by
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa [coordinate_lift_mul_vec, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using Padic.norm_int_le_one (z i), ?_, f, h.cont_diff_and_polynomial_of_linear_generators.1, ?_, ?_⟩
  · rw [kernel_generators_eq h]
    exact standard_parameter_product_le (S := (Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] (coordinate_lift_mul_vec (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z))}).toSubmodule.comap (matrix_to_derivation_polynomial D.L ℚ_[l])) fun x m => by
      show ad D.L ℚ_[l] (coordinate_lift_mul_vec x) ∈ Algebra.adjoin _ _
      rw [canonical_height_comparison, canonical_height_comparison]; exact integral_polynomial_hypothesis.B.mul_vec_mem_of_mem_adjoin (Rat.castHom ℚ_[l]) ((h.ker x).2 m)
  · rw [show ad D.L ℚ_[l] (coordinate_lift_mul_vec (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)) = (local_parameter ℚ_[l]).toIntAlgHom (ad D.L ℤ z) from
      ((map_matrix_ad (Int.castRingHom ℚ_[l]) z).trans (congrArg _ (funext fun i => (Rat.cast_intCast _).symm))).symm,
      Polynomial.aeval_algHom_apply, h.cont_diff_and_polynomial_of_linear_generators.2.2.2.1, map_zero]
  · obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 h.van_200.2.2
    refine ⟨Polynomial.C (d : ZMod l)⁻¹ * u.map (Int.castRingHom _), Polynomial.C (d : ZMod l)⁻¹ * v.map (Int.castRingHom _), ?_⟩
    rw [Polynomial.derivative_map, mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e,
      Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff _ _).1 n), map_one]
theorem lift_mem_spanning_field {x : complex_coordinate_condition D.n ℚ} (h : ∀ b ∈ V, ad D.L ℚ x *ᵥ b ∈ V) : coordinate_lift_mul_vec x ∈ exists_spanning_field_generators D.L (translated_coordinate_estimate l V) := mem_normalizer_iff_1.2 (canonical_height_comparison (l := l) x ▸ rational_map_mem_trace_span h)
theorem weighted_derivative_sequence (s : D.Sub V) (h : D.subalgebra_compatibility V N) (n : ¬ l ∣ N) : ∃ π, IsScaledOrthogonalProjection D.L π (translated_coordinate_estimate l V) := by
  obtain ⟨P, p⟩ := fib_100.exists_homogeneous_metric_data_1 h
  have is_compatible_lie_extension : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.1.ne'
  obtain ⟨π, e⟩ : ∃ π, π = (N : ℚ)⁻¹ • pairing_condition_of_abs_det_le P := ⟨_, rfl⟩
  have a : ∀ x, π *ᵥ x ∈ V ∧ x - π *ᵥ x ∈ fib_100.coordinate_eq_zero_of_single_mem_span D V := fun x => let ⟨u, v⟩ := (fib_100.sub_mul_vec_mem_coordinate_space.1 p).2 ((N : ℚ)⁻¹ • x)
    ⟨by rwa [e, smul_mulVec, ← mulVec_smul], by
      rwa [sub_mulVec, smul_mulVec, one_mulVec, smul_inv_smul₀ is_compatible_lie_extension, mulVec_smul, ← smul_mulVec, show _ • fib_100.pairing_condition_of_abs_det_le P = π from e.symm] at v⟩
  have b : ∀ x ∈ V, π *ᵥ x = x := fun x m => (sub_eq_zero.1 (fib_100.inf_coordinate_kernel_le_bot p ⟨sub_mem m (a x).1, (a x).2⟩)).symm
  have c : ∀ x y, x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ π *ᵥ y = (π *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    have := fib_100.mem_killing_orthogonal_iff.1 (a x).2 _ (a y).1
    rwa [fib_100.killing_pairing_ne_zero, sub_dotProduct, sub_eq_zero] at this
  refine ⟨intermediate_field_of_polynomial_hypotheses ℚ_[l] π, (recursive_bound_iff_norm_le zero_le_one).2 ?_, (map_mul _ _ _).symm.trans (congrArg _ (ext_iff_mulVec.2 fun x =>
    (mulVec_mulVec _ _ _).symm.trans (b _ (a x).1))), ?_, le_antisymm ?_ (standard_parameter_product_le fun x m => ⟨coordinate_lift_mul_vec x, (coordinate_lift_mul_vec_comm π x).trans (congrArg _ (b x m))⟩),
    fun x m => mem_normalizer_iff_1.1 (standard_parameter_product_le (fun x m => lift_mem_spanning_field (s x m)) m)⟩
  · rw [e, complexify_matrix_rat_smul, norm_smul, Rat.cast_inv, Rat.cast_natCast, norm_inv, valuation_eq_one_of_not_dvd_2 n, inv_one, one_mul]; exact matrix_transform_complexity P
  · rw [← map_scaled_matrix (Rat.castHom ℚ_[l]), ← matrix_extension_transpose_1, ← map_mul, ← map_mul]
    refine congrArg _ (exists_endomorphism_of_transcendence_basis fun x y => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, c, scaled_pairing_comm, c, scaled_pairing_comm]
  · rintro _ ⟨x, rfl⟩
    exact mem_padic_extension_iff_linear_tests.2 fun φ => (E7.map_sum_mul_of_mem_subfield φ π x).symm ▸ (a _).1
theorem adjoin_finrank_le_degree_pow_card (m : f.Monic) (S : Finset ℂ) (h : ∀ z ∈ S, Polynomial.aeval z f = 0) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ∧
    finrank ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ≤ f.natDegree ^ S.card := by
  have i : ∀ z, Polynomial.aeval z f = 0 → IsIntegral ℚ (z : ℂ) := fun z p => IsIntegral.tower_top (R := ℤ) ⟨f, m, p⟩
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z p => i z (h z p), ?_⟩
  induction S using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]; simp
  | cons z S n ih =>
    rw [Finset.coe_cons, Set.insert_eq, IntermediateField.adjoin_union, Finset.card_cons, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (ih fun x p => h x (by simp [p])))
    rw [IntermediateField.adjoin.finrank (i z (h z (by simp)))]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ z (m.map (algebraMap ℤ ℚ)) (by
      rw [Polynomial.aeval_map_algebraMap]; exact h z (by simp)))).trans Polynomial.natDegree_map_le
theorem exists_bounded_conjugate_fields (h : Adj_100 D 𝔱 N z f d) : let F := IntermediateField.adjoin ℚ (f.rootSet ℂ)
    FiniteDimensional ℚ F ∧ finrank ℚ F ≤ (D.n + 1) ^ (D.n + 1) ∧ (∀ σ : InvariantTensorStabilizer, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ) ∧ ∀ σ : InvariantTensorStabilizer, ∀ x ∈ F, σ x ∈ F := by
  obtain ⟨a, b⟩ := adjoin_finrank_le_degree_pow_card h.cont_diff_and_polynomial_of_linear_generators.1 (f.rootSet_finite ℂ).toFinset fun z p => Polynomial.aeval_eq_zero_of_mem_rootSet (by simpa using p)
  rw [Set.Finite.coe_toFinset] at a b
  have r : ∀ σ : InvariantTensorStabilizer, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ := fun σ x p => Polynomial.rootSet_mapsTo σ.toRingHom.toIntAlgHom p
  refine ⟨a, b.trans ((Nat.pow_le_pow_left h.cont_diff_and_polynomial_of_linear_generators.2.1 _).trans (Nat.pow_le_pow_right (by omega) ?_)), r, fun σ =>
    (IntermediateField.adjoin_le_iff (T := .comap σ.toRingHom.toRatAlgHom (.adjoin ℚ (f.rootSet ℂ)))).2 fun x p =>
      show σ x ∈ IntermediateField.adjoin ℚ _ from IntermediateField.subset_adjoin ℚ _ (r σ x p)⟩
  exact (Set.ncard_eq_toFinset_card _ _).ge.trans ((f.ncard_rootSet_le ℂ).trans h.cont_diff_and_polynomial_of_linear_generators.2.1)
theorem sup_chart_eq_and_ad_mem {C : D.LevelIndexedCoordinateFamily} {y t p} {v : Pad_200 p} {E x w δ₀} (st : algebraic_ratio_approximation) (G : BoundedCentralizerWitness D y V t N) (h : frobenius_family_compatibility C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ map_aeval_eq_zero_of_ker_le D V = map_aeval_eq_zero_of_ker_le D V ⊔ scaled_matrix_product_expansion D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ map_aeval_eq_zero_of_ker_le D V, ad D.L ℚ a *ᵥ b ∈ map_aeval_eq_zero_of_ker_le D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.eventually_common_zero_condition.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [ad_add_3, add_mulVec]
  · rw [mem_matrix_centralizer_iff.1 (s2.ge m.1) s p, G.block_perturbation_estimate.2.2 c' q c m.2, add_zero]
  · rw [ad_mul_vec_eq_neg_swap c', mem_matrix_centralizer_iff.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end finite_scale_index.integral_polynomial_hypothesis.level_subgroup
