import P.ExistsIntegralAdjointSeparator_M70851

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Sym_100.B Module
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR congruent_at_prime)
variable {n n' : ℕ}
theorem inj_on_iff_finrank_le_map (f : complex_coordinate_condition n ℚ →ₗ[ℚ] complex_coordinate_condition n' ℚ) (U : RootCorootAxioms n) : Set.InjOn f U ↔ finrank ℚ U ≤ finrank ℚ (U.map f) := by
  have := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at this
  rw [Set.injOn_iff_injective]
  change Function.Injective (f.domRestrict U) ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega
theorem map_mul_vec_eq_mul_vec_map_1 (α : Matrix (Fin n') (Fin n) ℚ) (x : complex_coordinate_condition n ℚ) : cartier_operator_of_perfect_field (α *ᵥ x) = exists_positive_trace_ratio α *ᵥ cartier_operator_of_perfect_field x :=
  funext ((Rat.castHom ℝ).map_mulVec α x)
theorem derivation_mul_vec_eq {A : Matrix (Fin n') (Fin n) ℤ} {α : Matrix (Fin n') (Fin n) ℚ} {d : ℚ} (e : A.map (Int.cast : ℤ → ℚ) = d • α)
    (a : complex_coordinate_condition n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ a) = d • α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a :=
  (funext ((Int.castRingHom ℚ).map_mulVec A a)).trans ((congrArg (· *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) e).trans (smul_mulVec _ _ _))
theorem linear_map_eq_on_root_span {V : Type} [AddCommGroup V] [Module ℝ V] {U : RootCorootAxioms n} {f f' : complex_coordinate_condition n ℝ →ₗ[ℝ] V} (h : ∀ x ∈ U, f (cartier_operator_of_perfect_field x) = f' (cartier_operator_of_perfect_field x))
    {z} (m : z ∈ derivation_residue_set U) : f z = f' z := LinearMap.eqOn_span' (Set.forall_mem_image.2 h) m

theorem eq_of_coefficient_map_eq : analytic_polynomial_condition_52 := by
  rintro m0 k transcendence_basis_specialization_step transfer_invariant_valuation_predicate sp cont_diff_at_smul_fderiv_apply zero_free_polydisc_iff_ring_bifiltration S D g U ρ σ y y' u τ τ' v ⟨r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, r, polynomial_comparison, diff_integral_of_matrix_bounds⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  obtain ⟨T, t, ex⟩ := cont_diff_at_smul_fderiv_apply g E _ π s
  obtain ⟨w, monodromy_sup, a⟩ := ex σ τ τ' v m' c
  obtain ⟨l, hl⟩ := (commute_or_bounded_common_multiple ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.common_multiple_map_injective)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, commute_or_bounded_common_multiple ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.exists_specialization_preimage (mul_pow_add_sq_le x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ derivation_residue_set U, commute_or_bounded_common_multiple ℝ b (exists_positive_trace_ratio α *ᵥ z) = r z := fun z => linear_map_eq_on_root_span (f := commute_or_bounded_common_multiple ℝ b ∘ₗ (exists_positive_trace_ratio α).mulVecLin) fun x p => by
    rw [polynomial_comparison, ← e x p, rational_common_multiple_cast, map_mul_vec_eq_mul_vec_map_1]; rfl
  obtain ⟨U', β, ⟨bracket_quadratic_form_le, -, definable_formula_exists_arrays⟩, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, -⟩ := transfer_invariant_valuation_predicate D E (graded_matrix_ring (S.C D)) T σ U α y y' u _ _ w (zero_free_polydisc_iff_ring_bifiltration g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.common_multiple_map_injective (by rw [h.exists_integral_commutator_expansion, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (mul_pow_add_sq_le x p).2 x' p']),
      h.common_multiple_map_injective (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : cartier_operator_of_perfect_field x ∈ derivation_residue_set U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← diff_integral_of_matrix_bounds _ o, h.exists_integral_commutator_expansion, map_mul_vec_eq_mul_vec_map_1, e' _ o, h.complex_of_rooted_direction_system τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m monodromy_sup
  obtain ⟨u', wf, -⟩ := (m0 D (graded_matrix_ring (S.C D)) σ y y' u m).1
  obtain ⟨w', wf', -⟩ := (m0 E T σ _ _ w monodromy_sup).1
  have i : Set.InjOn β.mulVecLin U' := (inj_on_iff_finrank_le_map _ _).2 (definable_exists_finite_coefficient_data.trans_le (((inj_on_iff_finrank_le_map α.mulVecLin U).1 fun x p x' p' z =>
    add_le_mul_add_div p p' ((e x p).symm.trans ((congrArg _ z).trans (e x' p')))).trans
      (k E w w' wf' _ _ (((transcendence_basis_specialization_step D E u u' w w' α wf wf').2 U U' β normal_level_polynomial_bound eva_104).1 ((k D u u' wf U U' eva_104).2.2.2.2 definable_exists_finite_coefficient_data.le).1).1).1))
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := normal_level_polynomial_bound
  refine ⟨U', commute_or_bounded_common_multiple ℚ b ∘ₗ β.mulVecLin, ⟨bracket_quadratic_form_le, m'.tgt, fun x p x' p' z => i p p' (h.common_multiple_map_injective z), fun x p => ⟨h.integral_matrix_over_ring _, fun x' p' =>
    (congrArg (commute_or_bounded_common_multiple ℚ b) ((definable_formula_exists_arrays x p).1 x' p')).trans (h.exists_integral_commutator_expansion _ _)⟩, commute_or_bounded_common_multiple ℝ b ∘ₗ (exists_positive_trace_ratio β).mulVecLin,
    fun x => (congrArg (commute_or_bounded_common_multiple ℝ b) (map_mul_vec_eq_mul_vec_map_1 β x).symm).trans (rational_common_multiple_cast _).symm, fun x p => ?_⟩, eva_104, d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · change _ * commute_or_bounded_common_multiple ℝ b (exists_positive_trace_ratio β *ᵥ x) - commute_or_bounded_common_multiple ℝ b (exists_positive_trace_ratio β *ᵥ x) * _ = (2 : ℝ) • commute_or_bounded_common_multiple ℝ b (exists_positive_trace_ratio β *ᵥ _)
    rw [h.complex_of_rooted_direction_system τ' m'.tgt, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← h.exists_integral_commutator_expansion]
    exact congrArg (fun y => (2 : ℝ) • commute_or_bounded_common_multiple ℝ b y) (linear_map_eq_on_root_span (f := (ad E.L ℝ (π τ')).mulVecLin ∘ₗ (exists_positive_trace_ratio β).mulVecLin)
      (f' := (exists_positive_trace_ratio β).mulVecLin ∘ₗ (ad D.L ℝ y').mulVecLin)
      (fun x p => (congrArg (ad E.L ℝ (π τ') *ᵥ ·) (map_mul_vec_eq_mul_vec_map_1 β x).symm).trans (definable_formula_exists_arrays x p).2) p)
  · refine SiegelGeometry.scaled_corrections_mem_valuation_subring.congruent_at_prime_trans (a N o (A₀ *ᵥ x) A _ (by rw [hA, derivation_mul_vec_eq eA, map_smul, e _ p]) (rational_coordinate_cast _))
      (SiegelGeometry.scaled_corrections_mem_valuation_subring.congruent_intertwiner_mul ?_ (SiegelGeometry.scaled_corrections_mem_valuation_subring.congruent_at_prime_refl _ _))
    obtain rfl : B = commute_or_bounded_common_multiple ℤ b (B₀ *ᵥ x') := integral_matrix_transform_injective (by rw [hB, rational_coordinate_cast, derivation_mul_vec_eq eB, map_smul]; rfl)
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.cyclotomic_exponents_compatible N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, fixed_pair_count, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end finite_scale_index.fib_100.coordinate_neighborhood
