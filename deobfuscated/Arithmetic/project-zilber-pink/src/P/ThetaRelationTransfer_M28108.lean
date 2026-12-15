import P.TrdegOfIndependentCoordinatePolynomial_M14075
import P.ExistsRationalIntertwinerOfWeightVanis_M76931
import P.FrobeniusSemilinearGeneration_M84104

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.CoefficientSpace
open Matrix finite_scale_index.L finite_scale_index.fib_100.ResidueMatrixSubmodule PolynomialMethods.H.G
theorem matrix_norm_bound_of_determinant (D : IsHypersurfacePresentation) : presentation_norm D (((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) * D.n) := fun U V y N logarithmic_error_bound le_valuation_subring_of_mem le id pf exi_145 => by
  obtain ⟨v, complex_coordinate_components⟩ := fib_100.exists_homogeneous_metric_data_1 exi_145
  obtain ⟨M, w, exists_uniform_valuation_bound_of_is_algebraic⟩ := exists_homogeneous_metric_data_2 le_valuation_subring_of_mem
  have M0 : (M : ℝ) ≠ 0 := (fib_100.InvariantSubmodule.ad_sq_sub_two_i_smul_ad_eq_zero exists_uniform_valuation_bound_of_is_algebraic).ne'
  have E : IsScaledOrthogonalProjection D (derivation_residue_set U) N (projective_line_zero_count v) := ⟨fib_100.InvariantSubmodule.analytic_composition_bound complex_coordinate_components, fun a _ m => fib_100.InvariantSubmodule.ana_101 complex_coordinate_components a m, pairing_radical_eq_zero logarithmic_error_bound⟩
  have P0 : IsScaledOrthogonalProjection D (derivation_residue_set V) M (projective_line_zero_count w) := ⟨fib_100.InvariantSubmodule.analytic_composition_bound exists_uniform_valuation_bound_of_is_algebraic, fun a _ m => fib_100.InvariantSubmodule.ana_101 exists_uniform_valuation_bound_of_is_algebraic a m, pairing_radical_eq_zero le_valuation_subring_of_mem⟩
  have P : IsScaledOrthogonalProjection D (derivation_residue_set V) 1 ((M : ℝ)⁻¹ • projective_line_zero_count w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.mul_vec_eq_zero_iff_of_intertwining a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have definable_coordinate_bounds : ∀ S : transform_compatible D.n ℤ, (projective_line_zero_count S * ((M : ℝ)⁻¹ • projective_line_zero_count w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (fib_100.InvariantSubmodule.trace_real_matrix_of_int _)
  generalize (M : ℝ)⁻¹ • projective_line_zero_count w = p at P definable_coordinate_bounds
  replace id : ∀ x ∈ derivation_residue_set U, ∀ z ∈ derivation_residue_set V, ad D.L ℝ x *ᵥ z ∈ derivation_residue_set V := ad_mem_of_rational_generators fun x a z b => rational_cast_mem_real_span (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : transform_compatible D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (projective_line_zero_count v *ᵥ a) * ad D.L ℝ (projective_line_zero_count v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (matrix_to_derivation_polynomial D.L ℝ ∘ₗ (projective_line_zero_count v).mulVecLin) (matrix_to_derivation_polynomial D.L ℝ ∘ₗ (projective_line_zero_count v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (projective_line_zero_count v *ᵥ Pi.single i 1) = projective_line_zero_count (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [map_ad_int_eq_real]
      exact congrArg _ (funext fun j => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (projective_line_zero_count v *ᵥ Pi.single i 1) * ad D.L ℝ (projective_line_zero_count v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.exists_base_coordinates_of_galois_stable_line, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (SiegelGeometry.IntegralMatrixLattices.exists_integer_trace_1 _ p _ c (definable_coordinate_bounds _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have exists_unimodular_congr_lower_bound_of_diag : projective_line_zero_count (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℝ := rfl
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := exists_quartic_duplication_matrix logarithmic_error_bound le_valuation_subring_of_mem le id pf (T := projective_line_zero_count ((scaled_mul_mem_filtration D.L ℤ).adjugate * of g)) (d := (scaled_mul_mem_filtration D.L ℤ).det)
    (fib_100.InvariantSubmodule.ad_sq_sub_two_i_smul_ad_eq_zero complex_coordinate_components).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (killing_det_ne_zero D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← exists_unimodular_congr_lower_bound_of_diag, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show projective_line_zero_count (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (scaled_mul_mem_filtration D.L ℤ).adjugate * of g = T, (scaled_mul_mem_filtration D.L ℤ).det = d at t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level ⊢
  have blm_100 : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, power_growth_estimate_of_le_pow⟩ := SiegelGeometry.IntegralMatrixLattices.exists_bounded_commuting_matrix T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans blm_100))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (SiegelGeometry.IntegralMatrixLattices.isolate_weight_component _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := exists_quadratic_lie_separator (fiber_matrix_pos_def (connectedComponentIn_subset _ _ logarithmic_error_bound.1)) matrix_submodule_bound_combined
      have spe_100 := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have finite_prime_condition_of_max_valuation_diff := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (projective_line_zero_count T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at finite_prime_condition_of_max_valuation_diff
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, spe_100, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at finite_prime_condition_of_max_valuation_diff
      rw [← mul_right_cancel₀ hi finite_prime_condition_of_max_valuation_diff, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (integral_base_of_positive_level _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, spe_100, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, spe_100, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have valuation_of_lie_reduction_1 : ∀ k c, projective_line_zero_count T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (projective_line_zero_count T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, mem_residue_set_iff.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [coordinate_map_mul_vec, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.mul_vec_eq_zero_iff_of_intertwining (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((N' : ℤ) • (1 : transform_compatible D.n ℤ) - T * S) *ᵥ a))) _ (rational_cast_mem_real_span m)
    rw [valuation_of_lie_reduction_1 k _ (by rw [coordinate_map_mul_vec, mulVec_mulVec, ← map_pow, ← map_mul, power_growth_estimate_of_le_pow, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      local_approximation_bound.real_cast_bilinear_form, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])).trans (Rat.cast_eq_zero.1 e.symm)
end finite_scale_index.H.CoefficientSpace

namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric PolynomialMethods.H PolynomialMethods.H.G
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100 normalized_inverse_data_mul_1 finite_index_span_condition_mono exists_stabilization_le_finrank)
theorem theta_relation_transfer_1 {n c₀ : ℕ} (hc₀ : matrix_norm_scale_1 n c₀) : let p := Fin n × Fin n
    finite_index_family_5 n ((Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p) := by
  classical
  intro p G _ y A K B hA hy hB hb
  let u : transform_compatible n ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ transform_compatible n ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : group_map_condition fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := SiegelGeometry.weighted_degree_sequence_condition.localized_indicator_weight_sub_eq SiegelGeometry.weighted_degree_sequence_condition.polynomial_filtration_condition_holds SiegelGeometry.weighted_degree_sequence_condition.minimal_relation_of_independent_eval G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (SiegelGeometry.weighted_degree_sequence_condition.nested_power_bound K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | φ (y (γ * w j)) = 0}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ
  haveI := Fact.mk hl
  let ψ : (p → ℤ) →+ transform_compatible n (ZMod l) := φ.comp ((AddMonoidHom.id _ + 4 • M).comp u')
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  have h4 : ψ _ = 0 := (Submodule.span_le (p := LinearMap.ker ψ.toIntLinearMap)).2 (by
    rintro _ ⟨j, hj, rfl⟩
    exact (hψ _).trans (Set.mem_toFinset.1 (hsub hj) :)) (hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _))
  rw [map_zsmul, hψ, mul_inv_cancel_left, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod l)] at h4
  exact (smul_eq_zero.1 h4).resolve_left fun h => hN (((ZMod.natCast_eq_zero_iff _ _).1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
theorem exists_dimension_bound (D : IsHypersurfacePresentation) : polynomial_relation_witness_predicate D (Module.finrank ℝ (transform_compatible D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) := by
  have hmul : ∀ γ δ : D.norm_kronecker_eq_mul 3, (γ * δ).1.1 = γ.1.1 * δ.1.1 := fun _ _ => rfl
  set N := Fintype.card (Fin D.n) with hN
  refine fun G _ σ σ' A y B hB hy hA hA' => ⟨?_, ?_⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : has_normalized_inverse_data 1 (1 : transform_compatible D.n ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* D.norm_kronecker_eq_mul 3, HomogeneousMonomialCircuit τ A B → ∀ k γ, GeneratedSublattice A k γ →
        has_normalized_inverse_data (B ^ ((N + 2) * k)) ((τ γ).1.1) ∧ has_normalized_inverse_data (B ^ ((N + 2) * k)) ((τ γ)⁻¹.1.1) := by
      rintro τ hτ k _ ⟨L, hL, h_loc_14464, rfl⟩
      suffices h : has_normalized_inverse_data (B ^ ((N + 2) * L.length)) ((τ L.prod).1.1) ∧ has_normalized_inverse_data (B ^ ((N + 2) * L.length)) ((τ L.prod)⁻¹.1.1) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨finite_index_span_condition_mono h.1 this, finite_index_span_condition_mono h.2 this⟩
      clear hL
      induction L with
      | nil =>
        rw [List.prod_nil, map_one, _root_.inv_one, List.length_nil, mul_zero, pow_zero]
        exact ⟨h1, h1⟩
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_loc_14464 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_loc_14464 δ List.mem_cons_self)
        have abv_100 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨finite_index_span_condition_mono (normalized_inverse_data_mul_1 (finite_index_span_condition_mono h4 (le_self_pow₀ hB1 two_ne_zero)) h2) abv_100,
          finite_index_span_condition_mono (normalized_inverse_data_mul_1 h3 (finite_index_span_condition_mono h5 (le_self_pow₀ hB1 two_ne_zero))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ hA k γ hγ
    obtain ⟨-, h4⟩ := word σ' hA' k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (transform_compatible D.n ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨finite_index_span_condition_mono (normalized_inverse_data_mul_1 (normalized_inverse_data_mul_1 h2 hy) h4) ?_, fun _ e => Set.eq_of_mem_singleton e ▸ ⟨finite_index_span_condition_mono h2 h5, finite_index_span_condition_mono h3 h5⟩⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (transform_compatible D.n ℝ) * (k + 1))])
  set o : G → transform_compatible D.n ℤ := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 with ho
  have tmul : ∀ a b : transform_compatible D.n ℤ, etale_solution_span_pow (a * b) = etale_solution_span_pow a * etale_solution_span_pow b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (transform_compatible D.n ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // GeneratedSublattice A k γ} => etale_solution_span_pow (o γ))
  have transport_cartan_weight : ∀ k m γ, k ≤ m → GeneratedSublattice A k γ → GeneratedSublattice A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := exists_stabilization_le_finrank U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, transport_cartan_weight _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have exists_square_parameter_configuration : ∀ a γ, etale_solution_span_pow (o (a * γ)) = etale_solution_span_pow ((σ a).1.1) * etale_solution_span_pow (o γ) * etale_solution_span_pow ((σ' a)⁻¹.1.1) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have szp_100 : ∀ γ ∈ Submonoid.closure A, etale_solution_span_pow (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [exists_square_parameter_configuration]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (etale_solution_span_pow ((σ' a)⁻¹.1.1))).comp
        (LinearMap.mulLeft ℝ (etale_solution_span_pow ((σ a).1.1))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, exists_square_parameter_configuration _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // GeneratedSublattice A k γ} => etale_solution_span_pow (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => transport_cartan_weight _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (commuting_matrix_polynomial_relation.symm.le (szp_100 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end finite_scale_index.lie_matrix_subgroup.Int_100
