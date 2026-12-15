import P.ExistsContinuousPolynomialDividedDiffe_M58416
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open RankedValueSpace (IsTerm)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ Λ' : IntegralLieBracketBasis l} {ν μ μ' η : Fin l → ℤ} {w : complex_vector_locus l}
theorem eve_101 {α : Type} {N : ℕ} (φ : Fin N → α) {f : α → α} (i : Function.Injective f) (m : ∀ a, f (φ a) ∈ Set.range φ) (a) :
    f^[N.factorial] (φ a) = φ a := by
  classical
  have h : Set.MapsTo f (Set.range φ) (Set.range φ) := Set.forall_mem_range.2 m
  exact (h.coe_iterate_restrict ⟨_, a, rfl⟩ _).symm.trans (congrArg Subtype.val
    ((Function.isPeriodicPt_factorial_card_of_mem_periodicPts ((h.restrict_inj.2 i.injOn).mem_periodicPts ⟨_, a, rfl⟩)).trans_dvd
      (Nat.factorial_dvd_factorial ((Fintype.card_range_le φ).trans_eq (Fintype.card_fin N)))))
theorem eq_one_of_fixes_weights (σ : Std H) {ω : period_endomorphism_algebra l} (h : ∀ a, ω (H.wt a) = H.wt a) : ω = 1 := LinearMap.pi_ext' fun k => LinearMap.ext_ring (by
  obtain ⟨a, e⟩ := σ.base.1 k
  exact (e ▸ h a : ω (Pi.single k 1) = Pi.single k 1))
theorem exists_bounded_eliminant_of_invariant_family {ω : period_endomorphism_algebra l} {e : ℕ} (e0 : 0 < e) (h : ω ^ e = 1) : ∃ χ, (∀ v, ω v ⬝ᵥ χ = v ⬝ᵥ χ) ∧
    ∀ μ, (∀ v, ω v ⬝ᵥ μ = v ⬝ᵥ μ) → ∀ a, H.wt a ⬝ᵥ χ = 0 → H.wt a ⬝ᵥ μ = 0 := by
  obtain ⟨Ω, h_mem_2487⟩ : ∃ Ω, Ω = ∑ i ∈ Finset.range e, ω ^ i := ⟨_, rfl⟩
  obtain ⟨χ, a⟩ := gen (fun a : {a // Ω (H.wt a) ≠ 0} => Ω (H.wt a)) fun a => a.2
  have b : ∀ v, v ⬝ᵥ (fun k => Ω (Pi.single k 1) ⬝ᵥ χ) = Ω v ⬝ᵥ χ := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]
  refine ⟨fun k => Ω (Pi.single k 1) ⬝ᵥ χ, fun v => ?_, fun μ c i d => ?_⟩
  · rw [b, b, ← Module.End.mul_apply, h_mem_2487, Finset.sum_mul]
    simp only [← pow_succ, h_arg_6571 (ω ^ ·) (h.trans (pow_zero ω).symm)]
  have f : ∀ j v, (ω ^ j) v ⬝ᵥ μ = v ⬝ᵥ μ := fun j v => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, c, ih]
  have := congrArg (· ⬝ᵥ μ) (show Ω (H.wt i) = 0 from by_contra fun z => a ⟨i, z⟩ (b _ ▸ d))
  simpa [h_mem_2487, LinearMap.sum_apply, sum_dotProduct, f, e0.ne'] using this
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' u u' M : transform_compatible n R}
theorem inv_mem_and_mul_eq_one (γ : PairedRepresentationBounds H R) (h : g ∈ G H Λ A) : g⁻¹ ∈ G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  let ⟨_, a, e⟩ := exists_right_inverse_mem γ h; (inv_eq_right_inv e).symm ▸ ⟨a, e, mul_eq_one_comm.1 e⟩
theorem map_mul_eq_one_1 {R' : Type} [CommRing R'] {Φ : Type} [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ) (e : g * g' = 1) :
    g.map φ * g'.map φ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero φ) (map_one φ)]
theorem analytic_growth_of_local_bounds (e : g * g' = 1) (M : transform_compatible n R) : g * (g' * M) = M := by rw [← mul_assoc, e, one_mul]
theorem exists_bounded_nonvanishing_multiplier (τ : R ≃+* R) (e : g * g' = 1) (h : Mat_100 H w (g' * g.map τ)) (j : ℕ) :
    ∀ a b, H.wt a ≠ (zpow_mul_mem_padic_int_iff w ^ j) (H.wt b) → (g' * g.map (τ ^ j : R ≃+* R)) a b = 0 := by
  induction j with
  | zero => exact fun a b f => (exists_uniform_residue_bound (mul_eq_one_comm.1 e) a b).trans (one_apply_ne fun z => f (by rw [z]; rfl))
  | succ j ih =>
    intro a b f
    rw [show g' * g.map (τ ^ (j + 1) : R ≃+* R) = g' * g.map τ * (g' * g.map (τ ^ j : R ≃+* R)).map τ by
      rw [Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 τ e), pow_succ']; rfl, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases k : H.wt c = (zpow_mul_mem_padic_int_iff w ^ j) (H.wt b)
    · rw [h a c (by rw [k]; rwa [pow_succ'] at f), zero_mul]
    · rw [map_apply, ih c b k, map_zero, mul_zero]
theorem paired_representation_product_bound (γ : PairedRepresentationBounds H R) {a b c : transform_compatible n R} (h : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ η) (h' : u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ η) (p : a ∈ G H (homogeneous_pullback_vanishing Λ η) ⊤)
    (q : b ∈ G H (homogeneous_pullback_vanishing Λ η) ⊤) (r : c ∈ G H (homogeneous_pullback_vanishing Λ η) ⊤) (t : R) (k : t • (a * u * b * u' * c) ∈ block_upper_half_plane_matrix A) : t • (a * b * c) ∈ block_upper_half_plane_matrix A := by
  obtain ⟨a1, a2, a3⟩ := inv_mem_and_mul_eq_one γ p
  obtain ⟨evr_100, blm_100, def_100⟩ := inv_mem_and_mul_eq_one γ (mul_mem p q)
  have s := mem_homogeneous_monomial_circuit_1 (mul_mem (mul_mem p q) r)
  have := mul_mem_homogeneous_circuit (S'' := {v | v ⬝ᵥ η ≠ 0}) ((mem_padic_subfield_top_iff γ).1 (mul_mem (triple_mul_mem γ p a1 a2 h) (triple_mul_mem γ (mul_mem p q) evr_100 blm_100 h'))).2 s
    fun v f w f' => by simpa [add_dotProduct, (mem_orthogonal_top_iff.1 f').2] using f.2.ne'
  rw [sub_mul, one_mul, mul_assoc (a * u * _), mul_assoc (a * b * u'), analytic_growth_of_local_bounds def_100, mul_assoc (a * u), mul_assoc a b u',
    mul_assoc a _ c, analytic_growth_of_local_bounds a3, ← mul_assoc, ← mul_assoc] at this
  refine mem_matrix_set_iff.2 fun i j => (eq_or_ne ((H.wt i - H.wt j) ⬝ᵥ η) 0).elim (fun z => ?_) fun z => ?_
  · rw [Matrix.smul_apply, ← sub_eq_zero.1 (this i j (not_not.2 z))]
    exact mem_matrix_set_iff.1 k i j
  · rw [Matrix.smul_apply, s i j fun f => z f.2, smul_zero]
    exact zero_mem _
theorem weight_inequality_of_eventual_comparison (h : Mat_100 H w g) (e : g * g' = 1) (k : M ∈ HomogeneousMonomialCircuit H R (PeriodGrowthBounds μ')) (d : ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ) : RankedValueSpace.RingBifiltration H μ (g' * M * g) :=
  fun i j f => Matrix.mul_apply.trans (Finset.sum_eq_zero fun b _ => by
    by_cases p : H.wt b = w (H.wt j)
    · refine mul_eq_zero_of_left (Matrix.mul_apply.trans (Finset.sum_eq_zero fun a _ => ?_)) _
      by_cases q : H.wt i = w.symm (H.wt a)
      · refine mul_eq_zero_of_right _ (k a b fun z => f.not_ge ?_)
        rw [← d, ← d (H.wt i), q, w.apply_symm_apply, ← p, ← sub_nonneg, ← sub_dotProduct]
        exact z
      · rw [h.exi_104 e i a q, zero_mul]
    · rw [h b j p, mul_zero])
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring K} {ϖ : Kˣ} {g g' b t : transform_compatible n K} (γ : PolynomialMatrixConditions H O.toSubring)
include γ
theorem exists_unipotent_levi_integral_decomposition (η) (h : g ∈ G H Λ ⊤) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ η, ∃ m ∈ G H (homogeneous_pullback_vanishing Λ η) ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * m * k := by
  obtain ⟨ρ, a, b, -⟩ := γ.d.exists_uniformization_lattice.refine η
  obtain ⟨u, u1, t, t1, k, shifted_commutator_sandwich_eq_zero, rfl⟩ := γ.d.exists_adjoint_orbit_coordinates (fun i c _ => a i c) h
  obtain ⟨u, mem_subfield_of_algebraic_sequence, m, m1, rfl⟩ := (γ.map O.toSubring.subtype).d.toPairedRepresentationBounds.weight_subgroup_le_theta (Λ' := homogeneous_pullback_vanishing Λ η) (fun _ => mem_orthogonal_top_iff.1)
    (fun _ p q => mem_orthogonal_top_iff.2 ⟨p, q⟩) b u1
  exact ⟨u, mem_subfield_of_algebraic_sequence, _, mul_mem m1 (binary_lie_comparison_property.mem_group_of_mem_torus t1), k, shifted_commutator_sandwich_eq_zero, by rw [mul_assoc u]⟩
theorem exists_normalizer_action (h : g ∈ N H Λ O.toSubring) : ∃ w, Mat_100 H w g :=
  ((γ.map O.toSubring.subtype).d.mem_twisted_derivation_of_mem ⟨g_mono_of_inseparable_residue_comparison le_top h.1, h.2⟩).2.imp fun _ => And.left
variable (φ : IsUniformizer_1 O ϖ)
include φ
theorem exists_bounded_conjugate_cocharacter (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hb : IntegralValuations_3.NumberFieldApproximationData H Λ O.toSubring ϖ μ b) (h : g ∈ G H Λ ⊤)
    (k : g⁻¹ * b * g ∈ G H (homogeneous_pullback_vanishing Λ η) ⊤) : ∃ μ', PrimeAdicLiftingHypotheses H (homogeneous_pullback_vanishing Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' ∧ (∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1) ∧
      ∃ s ∈ G H Λ O.toSubring, ∃ w, Mat_100 H w s ∧ ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ := by
  have δ := (γ.map O.toSubring.subtype).d.toPairedRepresentationBounds
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := inv_mem_and_mul_eq_one δ h
  obtain ⟨u, u1, m, m1, y, mixed_anticommutator_eq_scaled_delta, e⟩ := exists_unipotent_levi_integral_decomposition γ η g1
  obtain ⟨u', mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_right_inverse δ u1
  obtain ⟨dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := inv_mem_and_mul_eq_one δ m1
  obtain ⟨y2, h_le_4472, -⟩ := inv_mem_and_mul_eq_one δ mixed_anticommutator_eq_scaled_delta
  obtain ⟨μ', -, shifted_commutator_sandwich_eq_zero, a1, mul_106, a2, f⟩ := γ.d.exists_admissible_translate φ (mul_mem (mul_mem dot_product_singleton_words k) m1)
  have le : ∀ {k}, k ∈ G H (homogeneous_pullback_vanishing Λ η) O.toSubring → k ∈ block_upper_half_plane_matrix O.toSubring := mem_matrix_set_of_mem_group γ
  have t1 : PrimeAdicLiftingHypotheses H (homogeneous_pullback_vanishing Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' := by
    have := PrimeAdicLiftingHypotheses.exists_alg_equiv_of_fixed_values φ δ dot_product_singleton_words number_field_polynomial_data_2 (((PrimeAdicLiftingHypotheses.G (inv_mem_and_mul_eq_one δ a1).1).equivariant_parametrization_mul (.exists_uniform_valuation_bound_of_is_algebraic μ')).adic_lift_combine (.G (inv_mem_and_mul_eq_one δ a2).1))
    rwa [f, mul_assoc shifted_commutator_sandwich_eq_zero⁻¹, mul_assoc _ mul_106, (inv_mem_and_mul_eq_one δ a2).2.1, mul_one, analytic_growth_of_local_bounds (inv_mem_and_mul_eq_one δ a1).2.2, mul_assoc m⁻¹, analytic_growth_of_local_bounds ad_cube_apply_eq_ad_apply, mul_assoc _ m,
      ad_cube_apply_eq_ad_apply, mul_one] at this
  obtain ⟨c1, evr_100, c2, blm_100, rfl⟩ := hb
  have t2 : ∀ i, -1 ≤ H.wt i ⬝ᵥ μ' := fun i => by
    have := mem_matrix_set_iff.1 (paired_representation_product_bound (A := O.toSubring) δ mem_subfield_of_algebraic_sequence u1 (mul_mem (g_mono_of_inseparable_residue_comparison le_top a1) dot_product_singleton_words) k (mul_mem m1 (g_mono_of_inseparable_residue_comparison le_top a2)) ϖ.1 (by
      convert mul_mem (mul_mem (mul_mem (le a1) (mem_matrix_set_of_mem_group γ (mul_mem mixed_anticommutator_eq_scaled_delta evr_100))) (show ϖ.1 • H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ ∈ _ from mem_matrix_set_iff.2 fun i j => by
        rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, Matrix.smul_apply, diagonal_apply]
        split_ifs
        · rw [smul_eq_mul, ← Units.val_mul, ← _root_.zpow_one_add]
          exact (φ.pow _).2 (by have := abs_le.1 (c i); omega)
        · simp)) (mul_mem (mem_matrix_set_of_mem_group γ (mul_mem blm_100 y2)) (le a2)) using 1
      have e' : ∀ M, g * (u * (m * M)) = y⁻¹ * M := fun M => by
        rw [← analytic_growth_of_local_bounds g2 (y⁻¹ * M), e, mul_assoc, mul_assoc, analytic_growth_of_local_bounds h_le_4472]
      simp only [mul_assoc, e', mul_smul_comm, smul_mul_assoc]
      simp only [e, mul_assoc, analytic_growth_of_local_bounds (mul_eq_one_comm.1 triple_sub_one_mul_eq_zero), analytic_growth_of_local_bounds number_field_polynomial_data_2])) i i
    rw [mul_assoc shifted_commutator_sandwich_eq_zero, ← mul_assoc _ m, mul_assoc shifted_commutator_sandwich_eq_zero, ← f, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
      ← Units.val_mul, ← _root_.zpow_one_add, φ.pow] at this
    omega
  have matrix_submodule_bound_combined : ∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1 := fun i => abs_le.2 ⟨t2 i, by
    obtain ⟨j, e⟩ := adj_100 γ.d.exists_uniformization_lattice i
    have := t2 j
    rw [weight_dot_eq_neg_of_add_eq_zero e] at this
    omega⟩
  obtain ⟨ω, def_101, ist_100⟩ := exists_weight_pairing_transport (Λ' := Λ) γ.d.exists_uniformization_lattice one_pos (parameter_sub_mem φ γ (t1.mono fun _ a => a.1)
    (PrimeAdicLiftingHypotheses.exists_alg_equiv_of_fixed_values φ δ h g2 (((PrimeAdicLiftingHypotheses.G evr_100).equivariant_parametrization_mul (.exists_uniform_valuation_bound_of_is_algebraic μ)).adic_lift_combine (.G blm_100)))) (fun i a => ⟨matrix_submodule_bound_combined i, fun _ => a⟩) (fun i _ => c i) (by simp)
  obtain ⟨s, s1, w, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_group_representative γ.x def_101
  exact ⟨μ', t1, matrix_submodule_bound_combined, s, s1, w, s2, fun v => by rw [mul_vec_eq_zero_of_det_ne_zero, ist_100]⟩
variable (τ : K →+* K) (i : ∀ a ∈ O.toSubring, τ a ∈ O.toSubring)
include i
theorem adic_lifting_of_twisted_difference (f : Units.map τ ϖ = ϖ) (h : g ∈ G H Λ ⊤) (k : g⁻¹ * g.map τ ∈ G H (homogeneous_pullback_vanishing Λ η) ⊤) :
    PrimeAdicLiftingHypotheses H (homogeneous_pullback_vanishing Λ η) O.toSubring ϖ (g⁻¹ * g.map τ) 0 := by
  have δ := (γ.map O.toSubring.subtype).d.toPairedRepresentationBounds
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := inv_mem_and_mul_eq_one δ h
  obtain ⟨u, u1, m, m1, y, mixed_anticommutator_eq_scaled_delta, e⟩ := exists_unipotent_levi_integral_decomposition γ η g1
  obtain ⟨u', mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_right_inverse δ u1
  obtain ⟨dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := inv_mem_and_mul_eq_one δ m1
  obtain ⟨y2, h_le_4472, -⟩ := inv_mem_and_mul_eq_one δ mixed_anticommutator_eq_scaled_delta
  have core_condition_22 := map_mem_of_maps_to_subring τ δ.two (A' := ⊤) (fun _ _ => trivial) m1
  obtain ⟨q, hq⟩ := PrimeAdicLiftingHypotheses.ex φ m1
  have := (hq.adic_lift_combine (.G (γ.d.int (mul_mem (mul_mem dot_product_singleton_words k) core_condition_22) (mem_matrix_set_iff (A := O.toSubring).1 (by
    have := paired_representation_product_bound (A := O.toSubring) δ mem_subfield_of_algebraic_sequence (map_mem_unipotent_top τ δ.two u1) dot_product_singleton_words k core_condition_22 1 (by
      convert mul_mem (mem_matrix_set_of_mem_group γ mixed_anticommutator_eq_scaled_delta) (mem_matrix_set_of_mem_group γ (map_mem_of_maps_to_subring τ δ.two i y2)) using 1
      rw [one_smul, ← analytic_growth_of_local_bounds g2 y⁻¹, e]
      simp only [mul_assoc, h_le_4472, mul_one, Matrix.map_mul, analytic_growth_of_local_bounds (mul_eq_one_comm.1 triple_sub_one_mul_eq_zero), analytic_growth_of_local_bounds number_field_polynomial_data_2])
    rwa [one_smul] at this))))).mul ((f ▸ hq.map τ δ.two i).exi_104 δ (map_mul_eq_one_1 τ ad_cube_apply_eq_ad_apply))
  rwa [add_neg_cancel, mul_assoc, mul_assoc, map_mul_eq_one_1 τ ad_cube_apply_eq_ad_apply, mul_one, analytic_growth_of_local_bounds ad_cube_apply_eq_ad_apply] at this
theorem weight_pairing_of_twisted_conjugacy {u : Kˣ} (a : u ∈ O.toSubring.toSubmonoid.units) (f : Units.map τ ϖ = u * ϖ) (e : g * g' = 1) (c : b.map τ = b)
    (h : g' * g.map τ ∈ G H Λ O.toSubring) (m : Mat_100 H w (g' * g.map τ)) (ht : t ∈ T H O.toSubring)
    (d : g' * b * g = t * H.exists_uniform_valuation_bound_of_is_algebraic η ϖ) (v) : w v ⬝ᵥ η = v ⬝ᵥ η := by
  have δ := (γ.map O.toSubring.subtype).d.toPairedRepresentationBounds
  obtain ⟨η', d'⟩ := exists_dual_coordinate_expansion w η
  obtain ⟨t', t1, t2⟩ := binary_lie_comparison_property.exists_right_inverse_mem_1 ht
  obtain ⟨h1, h2, -⟩ := inv_mem_and_mul_eq_one δ h
  have k := congrArg (fun M => t' * (g' * g.map τ * M.map τ * H.exists_uniform_valuation_bound_of_is_algebraic (-η) ϖ)) d
  simp only [Matrix.map_mul, c] at k
  rw [show (H.exists_uniform_valuation_bound_of_is_algebraic η ϖ).map τ = _ from map_end_pow_apply τ η ϖ, f, ← mul_le_pow_add, mul_assoc (g'.map τ), mul_assoc g', analytic_growth_of_local_bounds (map_mul_eq_one_1 τ e), ← analytic_growth_of_local_bounds e (g.map τ),
    ← mul_assoc b, ← mul_assoc g', ← mul_assoc g', d, analytic_growth_of_local_bounds e, mul_assoc, m.exists_uniform_valuation_bound_of_is_algebraic (μ := -η') fun v => by
      rw [dotProduct_neg, dotProduct_neg, d'], mul_assoc t, analytic_growth_of_local_bounds (mul_eq_one_comm.1 t2), ← mul_assoc, matrix_pow_prod_add_single] at k
  simp only [mul_assoc, rpow_two_div_eq, mul_one] at k
  have := transform_eq_unit_smul_transport φ γ.d.exists_uniformization_lattice (q := η + -η') fun j => by
    have := binary_lie_comparison_property.matrix_entry_mem_1 γ.d.two (mul_mem (mul_mem (binary_lie_comparison_property.mem_group_of_mem_torus t1) (mul_mem h (binary_lie_comparison_property.mem_group_of_mem_torus (mul_mem (map_mem_transform_group τ i ht) (unit_image_mem η a.1 a.2))))) h1) j j
    rwa [mul_assoc g', ← k, mul_assoc, h2, mul_one, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_apply_eq] at this
  rw [← d' v, add_neg_eq_zero.1 this]
end
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules
