import P.PairingConditionOfAbsDetLe_M15173
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.ResidueMatrices
open Matrix Complex Filter Topology finite_scale_index.L PolynomialMatrixEvaluation_1 MatrixIdeal_1
variable {D : IsHypersurfacePresentation} {n : Fin D.n → ℕ} (C : ∀ i, Fin (n i) → transform_compatible D.n ℤ) {R S : Type} [CommRing R] [CommRing S]

def to_laurent_series (Θ : ∀ i, Fin (n i) → transform_compatible D.n R) : transform_compatible D.n R :=
  of fun k i => ∑ j, ∑ l, (C i j k l : R) * (ad D.L R (Pi.single l 1) * Θ i j).trace
theorem map_block_matrix_1 (f : R →+* S) (Θ) : f.mapMatrix (to_laurent_series C Θ) = to_laurent_series C fun i j => f.mapMatrix (Θ i j) := Matrix.ext fun k i => by
  simp only [to_laurent_series, RingHom.mapMatrix_apply, map_apply, of_apply, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => congrArg _ ((AddMonoidHom.map_trace f _).trans ?_)
  rw [← map_combined_theta_data f, ← map_matrix_ad]
  exact congrArg trace (map_mul f.mapMatrix _ _)
theorem matrix_sum_intertwining [Algebra ℚ R] {c : ∀ i, Fin (n i) → ℚ} {N T : ℕ} (is_compatible_lie_extension : 0 < N) (hC : ∀ i j, pairing_condition_of_abs_det_le ℚ (C i j) = (N * c i j) • (scaled_mul_mem_filtration D.L ℚ)⁻¹)
    {Θ : ∀ i, Fin (n i) → transform_compatible D.n R} {v : transform_compatible D.n R} (h : ∀ i, ∑ j, c i j • (N * T) • Θ i j = ad D.L R (v *ᵥ Pi.single i 1)) :
    T • to_laurent_series C Θ = v := by
  have k : minpoly_eq_of_monic_irreducible R (scaled_mul_mem_filtration D.L ℚ)⁻¹ * scaled_mul_mem_filtration D.L R = 1 := by
    rw [show scaled_mul_mem_filtration D.L R = minpoly_eq_of_monic_irreducible R (scaled_mul_mem_filtration D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm, ← map_mul,
      nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit, map_one]
  rw [← one_mul v, ← k, mul_assoc]
  ext a i
  rw [mul_apply, Matrix.smul_apply, to_laurent_series, of_apply, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := dot_killing_mul_vec_eq_trace_2 (L := D.L) (Pi.single l 1) (v *ᵥ Pi.single i 1)
  rw [single_one_dotProduct, mulVec_mulVec, mulVec_single_one, ← h] at this
  rw [show (scaled_mul_mem_filtration D.L R * v) l i = _ from this, Finset.mul_sum, trace_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_intCast (algebraMap ℚ R), show ((C i j a l : ℤ) : ℚ) = _ from congrFun₂ (hC i j) a l, mul_smul_comm, mul_smul_comm,
    trace_smul, trace_smul, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, map_natCast, Algebra.smul_def (c i j), nsmul_eq_mul,
    nsmul_eq_mul, show minpoly_eq_of_monic_irreducible R (scaled_mul_mem_filtration D.L ℚ)⁻¹ a l = algebraMap ℚ R ((scaled_mul_mem_filtration D.L ℚ)⁻¹ a l) from rfl]
  push_cast; ring
theorem map_int_coordinates (f : R →+* S) (a : complex_coordinate_condition D.n ℤ) : f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a := funext fun _ => map_intCast f _

theorem extended_lie_algebra_of_continuity (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (norm_sq_mul_pow_le_sum_of_squares : MatrixNorms_1.compact_domain_coordinate_bound) (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (el : orthogonal_splitting_polynomial_estimate) (fx : valuation_extension_hypothesis_5) (exists_ring_maps_with_nilpotent_images : fixed_point_of_field_action_compatibility) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) : extended_lie_algebra := by
  intro D e he
  obtain ⟨V, t, s, sp⟩ := norm_sq_mul_pow_le_sum_of_squares D 3 three_pos dvd_rfl
  obtain ⟨π, h, weierstrass_invariants_and_torsion_mem⟩ := weighted_derivative_sequence count_le_succ_height_mul_pi f670928 real_matrix_estimate_1 he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (weierstrass_invariants_and_torsion_mem (Pi.single i 1)))
  choose γ h_mem_1711 h_loc_19751 using fun i j => (g i j).2
  obtain ⟨⟨b, exi_122⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : (Σ i, Fin (n i)) × Fin D.n × Fin D.n => c p.1.1 p.1.2 * (scaled_mul_mem_filtration D.L ℚ)⁻¹ p.2.1 p.2.2
  choose z hz using hb
  have is_compatible_lie_extension : 0 < b.natAbs * b.natAbs := mul_self_pos.2 (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero exi_122))
  obtain ⟨C, hC⟩ : ∃ C : ∀ i, Fin (n i) → transform_compatible D.n ℤ, ∀ i j, pairing_condition_of_abs_det_le ℚ (C i j) = ((b.natAbs * b.natAbs : ℕ) * c i j) • (scaled_mul_mem_filtration D.L ℚ)⁻¹ :=
    ⟨fun i j => of fun k l => b * z (⟨i, j⟩, k, l), fun i j => Matrix.ext fun k l => by
      have : ((z (⟨i, j⟩, k, l) : ℤ) : ℚ) = b • (c i j * (scaled_mul_mem_filtration D.L ℚ)⁻¹ k l) := hz _
      show ((b * z _ : ℤ) : ℚ) = _ * _
      rw [Int.cast_mul, this, ← Int.cast_natCast, Int.natAbs_mul_self, zsmul_eq_mul]; push_cast; ring⟩
  generalize b.natAbs * b.natAbs = N₀ at is_compatible_lie_extension hC
  refine ⟨N₀, is_compatible_lie_extension, fun M ν M0 lie_word_functional_list T H => ?_⟩
  have adjoint_relation_of_local_coordinates := mul_pos is_compatible_lie_extension M0
  have AdjointGeneratingTriple : 3 ∣ N₀ * M := dvd_mul_of_dvd_right lie_word_functional_list _
  have gi : ∀ {A B : transform_compatible D.n ℤ}, pairing_condition_of_abs_det_le ℚ A = pairing_condition_of_abs_det_le ℚ B → A = B := fun k => Matrix.map_injective Int.cast_injective k
  choose! B _ hB using fun N is_compatible_lie_extension integral_block_form γ m => (T.int N is_compatible_lie_extension integral_block_form γ m).1
  have vector_submodule_of_matrix : ∀ N N', 0 < N' → 3 ∣ N → N ∣ N' → ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ β : matrix_transformation_group D.n, ν N (inv_height_bound_iff_mul_mem γ) = inv_height_bound_iff_mul_mem β → ConjugatePeriodLattice N (B N' γ).1 β.1 :=
    fun N N' a a3 d γ m β k => by
      obtain ⟨δ, d1, d2⟩ := (T.mem N _ ((el D).2.2.1 γ m)).2 N' a a3 d
      rw [hB N' a (a3.trans d) γ m, k] at d2
      rw [conjugate_period_lattice_iff_local, gi (d2.trans (map_mul (pairing_condition_of_abs_det_le ℚ) _ _).symm), map_mul, exists_entry_sub_one_eq_mul d1, one_mul]
  have differential_field_condition_11 : ∀ N, 0 < N → ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ t : transform_compatible D.n ℤ, (B (N₀ * M * N) γ).1 - γ.1 = (N₀ * M) • t := fun N a γ m => by
    obtain ⟨β, evr_100, blm_100⟩ := H γ m
    have := conjugate_period_lattice_iff_local.1 (vector_submodule_of_matrix _ _ (mul_pos adjoint_relation_of_local_coordinates a) AdjointGeneratingTriple (dvd_mul_right _ N) γ m _ blm_100)
    rw [Units.val_mul, map_mul, exists_entry_sub_one_eq_mul evr_100, one_mul, ← conjugate_period_lattice_iff_local] at this
    choose t ht using this
    exact ⟨of t, Matrix.ext fun i j => (ht i j).trans (nsmul_eq_mul _ _).symm⟩
  choose! τ hτ using differential_field_condition_11
  obtain ⟨u, hu⟩ : ∃ u : ℕ → transform_compatible D.n ℤ, ∀ N, u N = 1 + M • to_laurent_series C fun i j => τ N (γ i j) := ⟨_, fun _ => rfl⟩
  have co : ∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (u N) (u N') := fun N N' a d => by
    have a' := Nat.pos_of_dvd_of_pos d a
    rw [conjugate_period_lattice_iff_local, hu, hu, map_add, map_add, map_nsmul, map_nsmul, map_block_matrix_1, map_block_matrix_1]
    congr 3
    funext i j
    refine (conjugate_period_lattice_iff_local.1 fun k l => ?_).symm
    have := vector_submodule_of_matrix _ _ (mul_pos adjoint_relation_of_local_coordinates a) (AdjointGeneratingTriple.mul_right N) (mul_dvd_mul_left _ d) _ (h_mem_1711 i j) _
      (hB _ (mul_pos adjoint_relation_of_local_coordinates a') (AdjointGeneratingTriple.mul_right N) _ (h_mem_1711 i j)) k l
    rw [← sub_sub_sub_cancel_right _ _ (γ i j).1, hτ N a' _ (h_mem_1711 i j), hτ N' a _ (h_mem_1711 i j), ← smul_sub, Matrix.smul_apply,
      nsmul_eq_mul, Nat.cast_mul _ N] at this
    exact Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 adjoint_relation_of_local_coordinates.ne') this
  have pair_eq_code_of_equality : ∀ N, 0 < N → ∀ᶠ m : ℕ in atTop, N ∣ m.factorial := fun N a => (eventually_ge_atTop N).mono fun m => Nat.dvd_factorial a
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := exists_alg_equiv_of_fixed_values f670928 real_matrix_estimate_1 el fx exists_ring_maps_with_nilpotent_images lie_normalizer_reduction_1 polynomial_continuity_condition_holds_1 h t s weierstrass_invariants_and_torsion_mem T (fun m => N₀ * M * m.factorial)
    (fun m => ⟨mul_pos adjoint_relation_of_local_coordinates m.factorial_pos, AdjointGeneratingTriple.mul_right _⟩) fun N a => (pair_eq_code_of_equality N a).mono fun m d => d.mul_left _
  have invariant_period_coefficient : ∀ γ ∈ D.norm_kronecker_eq_mul 3, automorphy_factor_norm_bounds.mapMatrix (matrix_of_sequence fun m => (B (N₀ * M * m.factorial) γ).1) * w = w * pairing_condition_of_abs_det_le ArithmeticConvexChart γ.1 := fun γ m =>
    (analytic_tensor_entry _ ((el D).2.2.1 γ m) (polynomial_index_of_pair.mapMatrix (matrix_of_sequence _)) fun k => (hB _ (mul_pos adjoint_relation_of_local_coordinates k.factorial_pos) (AdjointGeneratingTriple.mul_right _) γ m).symm).trans
      (congrArg _ (map_integral_transform (algebraMap ℚ ArithmeticConvexChart) _))
  have sq : ∀ {A A' : transform_compatible D.n (ℕ → ℤ)}, (∀ m, (Pi.evalRingHom _ m).mapMatrix A = (Pi.evalRingHom _ m).mapMatrix A') → A = A' :=
    fun k => Matrix.ext fun i j => funext fun m => congrFun₂ (k m) i j
  obtain rfl : automorphy_factor_norm_bounds.mapMatrix (matrix_of_sequence fun m => u m.factorial) = w := by
    rw [show (matrix_of_sequence fun m => u m.factorial) = 1 + M • to_laurent_series C fun i j => matrix_of_sequence fun m => τ m.factorial (γ i j) from sq fun m => by
      rw [map_add, map_one, map_nsmul, map_block_matrix_1]; exact hu _, map_add, map_one, map_nsmul, map_block_matrix_1,
      matrix_sum_intertwining C is_compatible_lie_extension hC (v := w - 1) fun i => ?_, add_sub_cancel]
    have e1 := congrArg (minpoly_eq_of_monic_irreducible ArithmeticConvexChart) (hg i)
    rw [adjoint_base_change, ← map_matrix_mul_vec_1, map_combined_theta_data, map_sum] at e1
    have e2 : (w - 1) * minpoly_eq_of_monic_irreducible ArithmeticConvexChart π = w - 1 := by
      rw [mul_sub, mul_one, sub_eq_sub_iff_sub_eq_sub] at twm_100
      rw [sub_mul, one_mul, twm_100]
    rw [← e2, ← mulVec_mulVec, sub_mulVec, one_mulVec, ad_sub_1]
    refine (is_unit_of_product_field_automorphism tez_100).mul_right_cancel ?_
    rw [sub_mul, ← tez_100.2]
    erw [← e1]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_nsmul, show (N₀ * M) • (matrix_of_sequence fun m => τ m.factorial (γ i j)) = (matrix_of_sequence fun m => (B (N₀ * M * m.factorial) (γ i j)).1) -
      pairing_condition_of_abs_det_le _ (γ i j).1 from sq fun m => by rw [map_nsmul, map_sub, map_integral_transform]; exact (hτ _ m.factorial_pos _ (h_mem_1711 i j)).symm,
      map_sub, map_integral_transform, map_smul, ← h_loc_19751, map_sub, map_one, show minpoly_eq_of_monic_irreducible ArithmeticConvexChart (inv_height_bound_iff_mul_mem (γ i j)) = _ from map_integral_transform (algebraMap ℚ ArithmeticConvexChart) _, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, invariant_period_coefficient _ (h_mem_1711 i j), mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  refine ⟨u, fun i j => by rw [hu, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _, co, fun N a => ?_⟩
  have f1 : ∀ᶠ m in atTop, (sum_mul_vec_smul N m).mapMatrix (matrix_of_sequence fun m => u m.factorial) = pairing_condition_of_abs_det_le (ZMod N) (u N) :=
    (pair_eq_code_of_equality N a).mono fun m d => (conjugate_period_lattice_iff_local.1 (co N _ m.factorial_pos d)).symm
  refine ⟨fun x => ⟨?_, fun k i => ?_⟩, ⟨(u N).det • (u N).adjugate, ?_⟩, fun γ m β integral_block_form k => ?_⟩
  · have := tez_100.2 (automorphy_factor_norm_bounds ∘ Int.castRingHom _ ∘ x)
    rw [map_matrix_mul_vec_1, ← map_matrix_ad automorphy_factor_norm_bounds, ← map_matrix_ad automorphy_factor_norm_bounds, ← map_mul, ← map_mul] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (derivation_coordinate_eq_sum this a)).exists
    rw [map_mul, map_mul, map_matrix_ad, map_matrix_ad, ← map_matrix_mul_vec_1, a1, map_int_coordinates] at a2
    rw [conjugate_period_lattice_iff_local, map_mul, map_mul, map_matrix_ad, map_matrix_ad, ← map_matrix_mul_vec_1, a2]
  · have e1 : minpoly_eq_of_monic_irreducible ArithmeticConvexChart π *ᵥ (automorphy_factor_norm_bounds ∘ Int.castRingHom _ ∘ x) = 0 := by
      rw [map_int_coordinates, ← map_int_coordinates (algebraMap ℚ ArithmeticConvexChart)]
      exact (map_matrix_mul_vec_1 _ _ _).trans ((congrArg (algebraMap ℚ ArithmeticConvexChart ∘ ·) (h.z _ k)).trans (funext fun _ => map_zero _))
    have := congrArg (· *ᵥ (automorphy_factor_norm_bounds ∘ Int.castRingHom _ ∘ x)) twm_100
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, e1, sub_zero, map_matrix_mul_vec_1] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (eventually_eq_of_equal_invariants (congrFun this i) a)).exists
    have a3 := congrFun (map_matrix_mul_vec_1 (sum_mul_vec_smul N m) (matrix_of_sequence fun m => u m.factorial) (Int.castRingHom _ ∘ x)) i
    rw [a1, map_int_coordinates, map_matrix_mul_vec_1] at a3
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ((a3.trans a2).trans (map_intCast _ _)).symm
  · have := congrArg det (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration tez_100.2 (mul_nonsing_inv _ tez_100.1))
    rw [det_mul, det_mul, det_transpose, mul_right_comm, ← automorphy_factor_norm_bounds.map_det, ← map_mul,
      show scaled_mul_mem_filtration D.L ArithmeticConvexChart = (algebraMap ℚ ArithmeticConvexChart).mapMatrix (scaled_mul_mem_filtration D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ ArithmeticConvexChart) _).symm,
      ← RingHom.map_det] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (eventually_eq_of_equal_invariants (y := 1) ((((killing_det_ne_zero D.mem).isUnit.map (algebraMap ℚ ArithmeticConvexChart)).mul_right_cancel
      (this.trans (one_mul _).symm)).trans (map_one automorphy_factor_norm_bounds).symm) a)).exists
    rw [map_mul, map_one, RingHom.map_det, a1, ← RingHom.map_det, ← map_mul] at a2
    rw [conjugate_period_lattice_iff_local, smul_mul_assoc, adjugate_mul, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod N),
      show (((u N).det * (u N).det : ℤ) : ZMod N) = 1 from a2, one_smul]
  · have := invariant_period_coefficient γ m
    rw [← map_integral_transform automorphy_factor_norm_bounds, ← map_mul, ← map_mul] at this
    obtain ⟨l, ⟨a0, a1⟩, a2⟩ := (((pair_eq_code_of_equality N a).and f1).and (derivation_coordinate_eq_sum this a)).exists
    rw [map_mul, map_mul, a1, map_integral_transform] at a2
    rw [conjugate_period_lattice_iff_local, map_mul, map_mul, ← a2, ← conjugate_period_lattice_iff_local.1 (vector_submodule_of_matrix N _ (mul_pos adjoint_relation_of_local_coordinates l.factorial_pos) integral_block_form (a0.mul_left _) γ m β k)]
    rfl

end finite_scale_index.analytic_matrix_data.ResidueMatrices
