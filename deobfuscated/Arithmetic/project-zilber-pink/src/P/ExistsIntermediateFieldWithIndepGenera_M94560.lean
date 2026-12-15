import P.PairedRepresentationBounds_M39760
import P.ExistsConeEvaluationWitness_M55676

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.SiegelFieldExtensions
open Matrix BinaryPolynomial_1 Filter Topology IntermediateField
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system exists_derivation_over_algebraic_extension)

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pp (k : ℕ) : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
def SeparatingLevelCoordinates (u : ℕ → Matrix ι ι ℤ) (V : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ d, 0 < d → Tendsto (fun k => norm_sub_real_le_one_add_im l (u (d * l ^ k))) atTop (𝓝 V)
theorem SeparatingLevelCoordinates.tendsto_of_flat_valuation_transfer {u : ℕ → Matrix ι ι ℤ} {V : Matrix ι ι ℚ_[l]} (h : SeparatingLevelCoordinates u V) :
    Tendsto (fun k => norm_sub_real_le_one_add_im l (u (l ^ k))) atTop (𝓝 V) := by simpa only [one_mul] using h 1 one_pos
variable (l) in
theorem compatible_inverse_system {u u' : ℕ → Matrix ι ι ℤ} (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u N - u N') i j)
    (h' : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u' N - u' N') i j)
    (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (u' N * u N - 1) i j) :
    ∃ V : (Matrix ι ι ℚ_[l])ˣ, (V.1 ∈ padic_matrix_subring l ∧ V⁻¹.1 ∈ padic_matrix_subring l) ∧ SeparatingLevelCoordinates u V.1 ∧ SeparatingLevelCoordinates u' V⁻¹.1 := by
  obtain ⟨V, m, a⟩ := tendsto_prime_power_subsequence l h
  obtain ⟨V', m', a'⟩ := tendsto_prime_power_subsequence l h'
  have e1 : V' * V = 1 := padic_limit_eq_of_congruent (A := fun k => u' (l ^ k) * u (l ^ k)) (B := fun _ => 1)
    (by simp only [map_mul]; exact (SeparatingLevelCoordinates.tendsto_of_flat_valuation_transfer a').mul (SeparatingLevelCoordinates.tendsto_of_flat_valuation_transfer a)) (by simp only [map_one]; exact tendsto_const_nhds)
    fun k => e _ (pp k)
  exact ⟨⟨V, V', mul_eq_one_comm.1 e1, e1⟩, ⟨m, m'⟩, a, a'⟩
theorem tendsto_of_entrywise_difference {A B : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (a : Tendsto (fun k => norm_sub_real_le_one_add_im l (A k)) atTop (𝓝 X))
    (h : ∀ k i j, ((l ^ k : ℕ) : ℤ) ∣ (A k - B k) i j) : Tendsto (fun k => norm_sub_real_le_one_add_im l (B k)) atTop (𝓝 X) := by
  have : Tendsto (fun k => norm_sub_real_le_one_add_im l (A k - B k)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_eval_of_padic_congruence fun k => h k i j
  simpa only [map_sub, sub_sub_cancel, sub_zero] using a.sub this
theorem tendsto_of_prime_power_congruences {A : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (h : Tendsto (fun k => norm_sub_real_le_one_add_im l (A k)) atTop (𝓝 X)) {a : ι → ℤ}
    {b : ℕ → ι → ℤ} {d : ℕ} (c : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (A k *ᵥ a - b k) i) :
    Tendsto (fun k i => (b k i : ℚ_[l])) atTop (𝓝 (X *ᵥ fun i => (a i : ℚ_[l]))) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have := (tendsto_finset_sum Finset.univ fun j _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).mul_const (a j : ℚ_[l])).sub
    (tendsto_eval_of_padic_congruence fun k => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c k i))
  simpa [mulVec, dotProduct] using this
theorem exists_intermediate_field_with_indep_generators (V : (Matrix ι ι ℚ_[l])ˣ) : ∃ γ : (Matrix ι ι ℚ)ˣ, ∀ a b, V.1 * skew_adjoint_of_hermitian_contraction _ a = skew_adjoint_of_hermitian_contraction _ b * V.1 → γ.1 * a * γ⁻¹.1 = b := by
  obtain ⟨φ, h⟩ := exists_rational_linear_approximation (Padic.denseRange_ratCast l) V.1 (O := {x | x.det ≠ 0})
    ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds ((isUnit_iff_isUnit_det _).1 V.isUnit).ne_zero)
  obtain ⟨γ, e⟩ : IsUnit (V.1.map φ) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => h (by
    rw [← RingHom.map_det, z, map_zero]))
  exact ⟨γ, fun a b k => by rw [Units.mul_inv_eq_iff_eq_mul, e, ← map_mul_algebra_map_matrix, k, map_mul_rational]⟩

variable {D : IsHypersurfacePresentation} {g : ℕ} {U U' : RootCorootAxioms D.n} {u : ℕ → transform_compatible D.n ℤ} {v : ℕ → upper_half_plane_relation g ℤ} {w : transform_compatible D.n ℚ_[l]} {V : upper_half_plane_relation g ℚ_[l]}
theorem transcendence_basis_specialization_step (h : SeparatingLevelCoordinates v V) {a b : upper_half_plane_relation g ℚ} (k : SiegelGeometry.ScaledFiltrationCompatibility v v a b) : V * skew_adjoint_of_hermitian_contraction _ a = skew_adjoint_of_hermitian_contraction _ b * V := by
  obtain ⟨d, A, B, p, e1, e2, c⟩ := k
  have : V * norm_sub_real_le_one_add_im l A = norm_sub_real_le_one_add_im l B * V := padic_limit_eq_of_congruent (A := fun k => v (l ^ k) * A) (B := fun k => B * v (l ^ k))
    (by simp only [map_mul]; exact h.tendsto_of_flat_valuation_transfer.mul_const _) (by simp only [map_mul]; exact h.tendsto_of_flat_valuation_transfer.const_mul _) fun k => c _ (pp k)
  rw [← scalar_extension_matrix_eq, ← scalar_extension_matrix_eq, show finite_type_countable_fibre_relations A = _ from e1, show finite_type_countable_fibre_relations B = _ from e2, rational_matrix_lift_nat_smul, rational_matrix_lift_nat_smul, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (by exact_mod_cast p.ne') this
theorem exists_common_valuation_denominator {σ : ℂ ≃+* ℂ} {τ τ' : WittCoordinateLift g} (m : SiegelGeometry.GaloisLevelCompatibility σ τ τ' v) (h : SeparatingLevelCoordinates v V) (X : upper_half_plane_relation g ℚ_[l]) :
    coefficient_bound_of_algebraic_independence V * V * X = X * (coefficient_bound_of_algebraic_independence V * V) := by
  choose κ _ c using fun k => m.mul (l ^ k) (pp k)
  have symplectic_matrix_satisfies_system : norm_sub_real_le_one_add_im l (J (Fin g) ℤ) = J (Fin g) ℚ_[l] := Matrix.map_J _ _
  have t : Tendsto (fun k => norm_sub_real_le_one_add_im l ((v (l ^ k))ᵀ * J (Fin g) ℤ * v (l ^ k))) atTop (𝓝 (Vᵀ * J (Fin g) ℚ_[l] * V)) := by
    simp only [map_mul, symplectic_matrix_satisfies_system]
    exact (((continuous_id.matrix_transpose.tendsto V).comp h.tendsto_of_flat_valuation_transfer).mul_const _).mul h.tendsto_of_flat_valuation_transfer
  have t2 := (tendsto_of_entrywise_difference t c).const_mul (-J (Fin g) ℚ_[l])
  have e : ∀ k, -J (Fin g) ℚ_[l] * norm_sub_real_le_one_add_im l (κ k • J (Fin g) ℤ) = κ k • 1 := fun k => by
    rw [map_zsmul, symplectic_matrix_satisfies_system, mul_smul_comm, neg_mul, J_squared, neg_neg]
  simp only [e] at t2
  rw [show coefficient_bound_of_algebraic_independence V * V = -J (Fin g) ℚ_[l] * (Vᵀ * J (Fin g) ℚ_[l] * V) by simp only [coefficient_bound_of_algebraic_independence, mul_assoc]]
  exact tendsto_nhds_unique (t2.mul_const X) ((t2.const_mul X).congr fun k => by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
theorem operator_relations_of_anticommutation (h : SeparatingLevelCoordinates u w) (c : FinitePrefixPermutation u U U') : ∀ x ∈ coordinate_subspace_1 U ℚ_[l], w *ᵥ x ∈ coordinate_subspace_1 U' ℚ_[l] := by
  refine span_cast_le (P := (coordinate_subspace_1 U' ℚ_[l]).comap w.mulVecLin) one_pos fun a m => ?_
  choose b evr_100 blm_100 using fun k => c (1 * l ^ k) (mul_pos one_pos (pp k)) a m
  rw [one_smul]
  exact (Submodule.closed_of_finiteDimensional (coordinate_subspace_1 U' ℚ_[l])).mem_of_tendsto (tendsto_of_prime_power_congruences (h 1 one_pos) blm_100)
    (Eventually.of_forall fun k => Submodule.subset_span ⟨_, evr_100 k, funext fun i => Rat.cast_intCast _⟩)
theorem padic_image_eq_smul_lattice {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {A : upper_half_plane_relation g ℤ} {d : ℕ} {a : complex_coordinate_condition D.n ℤ} (h : exists_derivation_over_algebraic_extension A = (d : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) :
    norm_sub_real_le_one_add_im l A = (d : ℚ_[l]) • matrix_lattice_of_coprime_level ρ _ fun i => (a i : ℚ_[l]) := by
  rw [← scalar_extension_matrix_eq, show finite_type_countable_fibre_relations A = _ from h, rational_matrix_lift_nat_smul, Rat.cast_natCast,
    show (fun i => (a i : ℚ_[l])) = fun i => (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a i : ℚ_[l]) from funext fun i => (Rat.cast_intCast _).symm, matrix_extension_rat_cast]
  rfl
theorem level_coordinate_comparison (hw : SeparatingLevelCoordinates u w) (hV : SeparatingLevelCoordinates v V) {ρ ρ' : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} (c : FinitePrefixPermutation u U U') {d : ℕ} (p : 0 < d)
    (H : ∀ N : ℕ, 0 < N → ∀ a b (A B : upper_half_plane_relation g ℤ), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U' → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) →
      exists_derivation_over_algebraic_extension A = (d : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → exists_derivation_over_algebraic_extension B = (d : ℚ) • ρ' (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) → SiegelGeometry.congruent_at_prime N (v N * A) (B * v N)) :
    ∀ x ∈ coordinate_subspace_1 U ℚ_[l], V * matrix_lattice_of_coprime_level ρ _ x = matrix_lattice_of_coprime_level ρ' _ (w *ᵥ x) * V := by
  obtain ⟨e, q, R⟩ := scaled_rational_representation_formula ρ
  obtain ⟨e', q', R'⟩ := scaled_rational_representation_formula ρ'
  refine span_cast_le (P := LinearMap.eqLocus (LinearMap.mulLeft _ V ∘ₗ matrix_lattice_of_coprime_level ρ _) (LinearMap.mulRight _ V ∘ₗ matrix_lattice_of_coprime_level ρ' _ ∘ₗ w.mulVecLin))
    (mul_pos q q') fun a m => ?_
  change V * matrix_lattice_of_coprime_level ρ _ _ = matrix_lattice_of_coprime_level ρ' _ (w *ᵥ _) * V
  choose b evr_100 blm_100 using fun k => c (d * l ^ k) (mul_pos p (pp k)) a m
  obtain ⟨A, hA⟩ := R (e * e') d a (Dvd.intro _ rfl)
  choose B hB using fun k => R' (e * e') d (b k) (Dvd.intro_left _ rfl)
  have def_100 : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (u (d * l ^ k) *ᵥ (e * e') • a - (e * e') • b k) i := fun k i => by
    rw [mulVec_smul, ← smul_sub, Pi.smul_apply, nsmul_eq_mul]; exact (blm_100 k i).mul_left _
  have t := ((((matrix_lattice_of_coprime_level ρ' ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (tendsto_of_prime_power_congruences (hw d p) def_100)).const_smul (d : ℚ_[l])).mul hV.tendsto_of_flat_valuation_transfer
  have := padic_limit_eq_of_congruent (A := fun k => v (l ^ k) * A) (B := fun k => B k * v (l ^ k))
    (by simp only [map_mul]; exact hV.tendsto_of_flat_valuation_transfer.mul_const _) (t.congr fun k => by rw [map_mul, padic_image_eq_smul_lattice (hB k)]; rfl) fun k =>
      H _ (pp k) _ _ _ _ (by rw [rational_embedding_int_smul]; exact U.smul_mem _ m) (by rw [rational_embedding_int_smul]; exact U'.smul_mem _ (evr_100 k)) (def_100 k) hA (hB k)
  rw [padic_image_eq_smul_lattice hA, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 p.ne') this
end

theorem exists_alg_equiv_of_fixed_values (a1 : SiegelGeometry.unlikely_intersection_height_bound_2) (a3 : SiegelGeometry.elimination_zilber_pink_height_bound) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (weierstrass_invariants_and_torsion_mem : coefficient_family_field_extension_condition) (first_factor_relation_of_product : fib_100.polynomial_analyticity_condition_1) (sum_mul_vec_smul : prime_matrix_condition_26) (S : DerivationEmbeddingInvariance) : paired_representation_even_theta_condition S := fun D g => by
  obtain ⟨ζ, sum_imaginary_smul_eq, mk⟩ := exists_cone_evaluation_witness a1 g
  obtain ⟨_, sum_mul_vec_smul⟩ := sum_mul_vec_smul D g
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (integral_base_of_positive_level D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, curve_point_vanishing_of_fiber_hypotheses⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, coeff_add_2, d, p, H⟩ := weierstrass_invariants_and_torsion_mem S D g U ρ σ y y u τ τ' v un.re mu mv curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨u', mu', valuation_int_eq_one_of_not_dvd_1⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', h_mem_2556, exists_uniform_adjoint_residual_bound⟩, en⟩ := a3 g σ τ τ' v mv
  choose V half_support_integral paired_coordinate_map_2 _ using fun (l : ℕ) (_ : Fact l.Prime) => compatible_inverse_system l mv.cyclotomic_exponents_compatible h_mem_2556.cyclotomic_exponents_compatible exists_uniform_adjoint_residual_bound
  choose w tez_100 twm_100 analytic_tensor_entry using fun (l : ℕ) (_ : Fact l.Prime) =>
    compatible_inverse_system l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 valuation_int_eq_one_of_not_dvd_1
  have c1 := first_factor_relation_of_product _ _ _ _ _ _ mu un.re.1
  have c2 := first_factor_relation_of_product _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => mem_subspace_of_mem_extended_span (K := ℚ_[2]) (by
    have := operator_relations_of_anticommutation (twm_100 2 f) coeff_add_2 _ (operator_relations_of_anticommutation (analytic_tensor_entry 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := exists_intermediate_field_with_indep_generators (V 2 f)
  have k : ∀ b ∈ matrix_radius_condition U ρ i, (∀ l h, (V l h).1 * skew_adjoint_of_hermitian_contraction _ b = skew_adjoint_of_hermitian_contraction _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      skew_adjoint_of_hermitian_contraction ℝ (γ.1 * b * γ⁻¹.1) * complex_of_rooted_direction_system τ' = complex_of_rooted_direction_system τ' * skew_adjoint_of_hermitian_contraction ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', shifted_commutator_sandwich_eq_zero, mul_106⟩ := en b ((sum_mul_vec_smul y U ρ τ i un).coordinate_transform b m).1.symm
    rw [hγ b b' (transcendence_basis_specialization_step (paired_coordinate_map_2 2 f) shifted_commutator_sandwich_eq_zero)]
    exact ⟨fun l h => transcendence_basis_specialization_step (paired_coordinate_map_2 l h) shifted_commutator_sandwich_eq_zero, mul_106.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨half_support_integral l h, tez_100 l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨operator_relations_of_anticommutation (twm_100 l h) c1 x m, operator_relations_of_anticommutation (analytic_tensor_entry l h) c2 x m⟩, level_coordinate_comparison (twm_100 l h) (paired_coordinate_map_2 l h) coeff_add_2 p H x m⟩⟩, v, mv⟩
  have e : coefficient_bound_of_algebraic_independence (V 2 f)⁻¹.1 * coefficient_bound_of_algebraic_independence (V 2 f).1 = 1 := by rw [← total_degree_mul_le_of_add_le, Units.mul_inv, singleton_weight_matrix_equals_diagonal]
  rw [algebraic_independence_bound, algebraic_independence_bound, ← one_mul ((V 2 f).1 * _), ← one_mul (coefficient_bound_of_algebraic_independence _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (coefficient_bound_of_algebraic_independence (V 2 f).1),
    exists_common_valuation_denominator mv (paired_coordinate_map_2 2 f), ← mul_assoc (coefficient_bound_of_algebraic_independence (V 2 f).1), conjugation_intertwines_mul ((k b m).1 2 f) rfl rfl, mul_assoc]

end finite_scale_index.ClosedProjectiveEmbedding.SiegelFieldExtensions
