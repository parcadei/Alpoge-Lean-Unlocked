import P.ExistsNsmulMemLatticeSpan_M93422
import P.PairingRadicalEqZero_M95035

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.ResidueMatrixSubmodule
open Matrix finite_scale_index.L
variable {D : IsHypersurfacePresentation}

theorem coordinate_map_mul_vec {n : ℕ} (A : transform_compatible n ℤ) (a : complex_coordinate_condition n ℤ) : cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ a)) = projective_line_zero_count A *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := funext fun i => by
  simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]
theorem map_ad_int_eq_real (g : complex_coordinate_condition D.n ℤ) : projective_line_zero_count (ad D.L ℤ g) = ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero g)) := Matrix.ext fun i j => by
  simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    Int.cast_id, eq_intCast, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast]
theorem ad_eq_sum_basis (t : complex_coordinate_condition D.n ℝ) : ad D.L ℝ t = ∑ i, t i • projective_line_zero_count (ad D.L ℤ (Pi.single i 1)) := by
  rw [congrArg (ad D.L ℝ) (pi_eq_sum_univ' t), ad_sum_1]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ad_smul_of_comm_ring, map_ad_int_eq_real, residue_operator_single_one]
    exact congrArg (t i • ad D.L ℝ ·) (funext fun j => by simp [cartier_operator_of_perfect_field, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])
theorem projector_commutes_ad {z : transform_compatible D.n ℤ} (h : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) (t : complex_coordinate_condition D.n ℝ) :
    projective_line_zero_count z * ad D.L ℝ t = ad D.L ℝ t * projective_line_zero_count z := by
  simp only [ad_eq_sum_basis t, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, h]
theorem transpose_mul_eq_mul {z : transform_compatible D.n ℝ} (h : ∀ t, z * ad D.L ℝ t = ad D.L ℝ t * z) (y : complex_coordinate_condition D.n ℝ) :
    zᵀ * finite_type_of_open_fiber_point D.L y = finite_type_of_open_fiber_point D.L y * z := by
  have e : ∀ t, ad D.L ℝ (z *ᵥ t) = z * ad D.L ℝ t := fun t => ext_iff_mulVec.2 fun w => by
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap t, mulVec_neg]
  have k : zᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * z := exists_endomorphism_of_transcendence_basis fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, e, e, h a, mul_assoc]
  simp only [finite_type_of_open_fiber_point, affine_map_intertwines, two_smul]
  linear_combination (norm := noncomm_ring) -(2 * (scaled_mul_mem_filtration D.L ℝ * (h y * ad D.L ℝ y + ad D.L ℝ y * h y))) -
    k * (1 + 2 * ad D.L ℝ y ^ 2)
theorem simple_pole_generator_criterion {x : complex_coordinate_condition D.n ℝ} (c : D.complex_matrix_function_condition x) (I : Submodule ℤ (complex_coordinate_condition D.n ℤ)) (h1 : ∀ a, centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → a ∈ I)
    (h2 : ∀ g, ∀ a ∈ I, ad D.L ℤ g *ᵥ a ∈ I) (a : complex_coordinate_condition D.n ℤ) : ∃ t : ℤ, t ≠ 0 ∧ t • a ∈ I := by
  let ι : complex_coordinate_condition D.n ℤ →ₗ[ℤ] complex_coordinate_condition D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨V, hV⟩ : ∃ V : RootCorootAxioms D.n, V = Submodule.span ℚ (I.map ι : Set _) := ⟨_, rfl⟩
  have m : ∀ a ∈ I, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V := fun a k => hV ▸ Submodule.subset_span ⟨a, k, rfl⟩
  have cont_diff_at_smul_fderiv_apply : ∀ (r : ℚ) (w : complex_coordinate_condition D.n ℚ), cartier_operator_of_perfect_field (r • w) = (r : ℝ) • cartier_operator_of_perfect_field w := fun r w => funext fun i => Rat.cast_mul _ _
  have hd : ∀ w, centralizes_rational_vector D x w → w ∈ V := fun w k => by
    obtain ⟨⟨d, d0⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) w
    choose A e using e
    replace e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = (d : ℚ) • w := funext fun i => (e i).trans (zsmul_eq_mul _ _)
    exact (V.smul_mem_iff (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))).1 (e ▸ m A (h1 A (by
      rw [centralizes_rational_vector, e, cont_diff_at_smul_fderiv_apply, mulVec_smul, k, smul_zero])))
  have id : ∀ t, ∀ w ∈ V, ad D.L ℝ t *ᵥ cartier_operator_of_perfect_field w ∈ derivation_residue_set V := fun t w k => by
    rw [hV] at k
    induction k using Submodule.span_induction with
    | mem w k =>
      obtain ⟨a, k, rfl⟩ := k
      rw [ad_eq_sum_basis, sum_mulVec]
      refine sum_mem fun i _ => ?_
      rw [smul_mulVec]
      exact (derivation_residue_set V).smul_mem _ ((congrArg (· ∈ derivation_residue_set V) (coordinate_map_mul_vec _ a)).mp (rational_cast_mem_real_span (m _ (h2 _ a k))))
    | zero => rw [show cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
    | add v w _ _ a b => rw [perfect_field_map_add, mulVec_add]; exact add_mem a b
    | smul r w _ a => rw [cont_diff_at_smul_fderiv_apply, mulVec_smul]; exact (derivation_residue_set V).smul_mem _ a
  have M := small_range_sequence_of_det c.1
  have x1 : x ∈ derivation_residue_set V := derivation_residue_set_le_iff.2 (fun w k => hd w (ad_mul_residue_eq_zero c.2 x M.2.2 _ (rational_cast_mem_real_span k))) M.2.2
  have z : ∀ w, (∀ v ∈ V, w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ v = 0) → w = 0 := fun w k => funext fun j => Rat.cast_eq_zero.1 (congrFun
    (pairing_radical_eq_zero ⟨c.1, fun a _ b e => mem_residue_set_iff.1 (real_ad_rat a b ▸ id _ b e), id x⟩ _ (rational_cast_mem_real_span (hd w (pairing_radical_eq_zero (U := ⊤)
      ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩ _ mem_derivation_residue_set_top fun t _ => by
        rw [ad_skew_adjoint, ad_mul_vec_eq_neg_swap, mulVec_neg, dotProduct_neg, neg_neg, real_pairing_zero_of_rat_pairing_zero k _ (ad_mem_of_mem_derivation_residue (id t) x x1)]))) (real_pairing_zero_of_rat_pairing_zero k)) j)
  obtain ⟨b, evr_100, blm_100⟩ := exists_orthogonal_projection_1 V (fun w _ => z w) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)
  rw [← sub_eq_zero.1 (z _ blm_100), hV] at evr_100
  obtain ⟨⟨t, t0⟩, e⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ evr_100
  rw [Submodule.span_eq] at e
  obtain ⟨A, k, e⟩ := e
  exact ⟨t, nonZeroDivisors.ne_zero t0, (show A = t • a from funext fun i => Int.cast_injective (α := ℚ)
    ((congrFun e i).trans (congrFun (ι.map_smul t a) i).symm)) ▸ k⟩

theorem analytic_polynomial_of_weight_filtration (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (m0 : integer_exponent_data) (transcendence_basis_specialization_step : multivariate_polynomial_analytic_hypothesis) (pc : joint_weight_filtration) (finite_criterion_of_specialization : adjoint_span_continuity_condition) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) : polynomial_approximation_condition := by
  intro D C σ y y' u h z hz N p
  have h_exists_122 : ∀ σ x x' v a, C.GaloisLevelCompatibility σ x x' v → centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → ∃ a', centralizes_rational_vector D x' (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') ∧
      ∀ N, 0 < N → finite_type_countable_fibre_relations N (v N) *ᵥ mem_zero_locus_iff N a = mem_zero_locus_iff N a' := fun σ x x' v a k H => by
    obtain ⟨v', w, -⟩ := (m0 D (graded_matrix_ring C) σ x x' v k).1
    obtain ⟨a', H', l⟩ := finite_criterion_of_specialization D (graded_matrix_ring C) σ x x' v _ (pc D D C C) k H
    obtain ⟨a', rfl, e⟩ := ((transcendence_basis_specialization_step D v v' w).1 _ _ l).2.2.2.2.2 a rfl
    exact ⟨a', H', fun N p => map_mul_vec_1.symm.trans (dvd_sub_iff_reduction_eq.1 (e N p))⟩
  obtain ⟨x, -, c⟩ := closure_nonempty_iff.1 ⟨y, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ y ⟨(C.wf _ _ _ _ h).1, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩⟩
  have q : 0 < 3 * N := by omega
  obtain ⟨x', v, k, e⟩ := (graded_matrix_ring C).tot _ σ y y' u q (dvd_mul_right _ _) h x c.1
  obtain ⟨v', w, k', -⟩ := (m0 D (graded_matrix_ring C) σ x x' v k).1
  have ist_101 := fun N p => conjugate_period_lattice_iff_local.1 (w.inv N p).1
  have ite_101 := fun N p => conjugate_period_lattice_iff_local.1 (w.inv N p).2
  simp only [map_mul, map_one] at ist_101 ite_101
  have st : ∀ z ∈ {z : transform_compatible D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, (projective_line_zero_count z)ᵀ * finite_type_of_open_fiber_point D.L x = finite_type_of_open_fiber_point D.L x * projective_line_zero_count z ∧
      ∃ z' ∈ {z : transform_compatible D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, FiniteReductionBounds v' z z' := fun z hz => by
    have cm : ∀ N, 0 < N → ∀ g, finite_type_countable_fibre_relations N (v' N * z * v N) * finite_type_countable_fibre_relations N (ad D.L ℤ g) = finite_type_countable_fibre_relations N (ad D.L ℤ g) * finite_type_countable_fibre_relations N (v' N * z * v N) :=
      fun N p g => by
        have a := conjugate_period_lattice_iff_local.1 (w.exists_integral_commutator_expansion N p g).1
        have b := congrArg (finite_type_countable_fibre_relations N) (hz (v N *ᵥ g))
        have derivation_coordinate_eq_sum := ist_101 N p
        have deriv_eq_sub_base_value := ite_101 N p
        simp only [map_mul] at a b ⊢
        generalize finite_type_countable_fibre_relations N (v N) = V, finite_type_countable_fibre_relations N (v' N) = V', finite_type_countable_fibre_relations N z = Z, finite_type_countable_fibre_relations N (ad D.L ℤ g) = G,
          finite_type_countable_fibre_relations N (ad D.L ℤ (v N *ᵥ g)) = G' at a b derivation_coordinate_eq_sum deriv_eq_sub_base_value ⊢
        linear_combination (norm := noncomm_ring) V' * Z * a + V' * b * V - V' * G' * deriv_eq_sub_base_value * Z * V - V' * a * V' * Z * V +
          derivation_coordinate_eq_sum * G * V' * Z * V
    let I : Submodule ℤ (complex_coordinate_condition D.n ℤ) := AddSubgroup.toIntSubmodule
      { carrier := {a | ∃ b, ∀ N, 0 < N → finite_type_countable_fibre_relations N (v' N * z * v N) *ᵥ mem_zero_locus_iff N a = mem_zero_locus_iff N b}
        add_mem' := fun ⟨a, s⟩ ⟨b, t⟩ => ⟨a + b, fun N p => by rw [map_add, map_add, mulVec_add, s N p, t N p]⟩
        zero_mem' := ⟨0, fun N p => by rw [map_zero, mulVec_zero]⟩
        neg_mem' := fun ⟨a, s⟩ => ⟨-a, fun N p => by rw [map_neg, map_neg, mulVec_neg, s N p]⟩ }
    have s : ∀ i j, ∃ c, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ (v' N * z * v N) i j - c := fun i j => by
      obtain ⟨t, t0, b, hb⟩ := simple_pole_generator_criterion c I (fun a H => by
        obtain ⟨a', H', s⟩ := h_exists_122 _ _ _ _ a k H
        obtain ⟨b, -, t⟩ := h_exists_122 _ _ _ _ (z *ᵥ a') k' (by
          rw [centralizes_rational_vector, coordinate_map_mul_vec, mulVec_mulVec, ← projector_commutes_ad hz, ← mulVec_mulVec, H', mulVec_zero])
        exact ⟨b, fun N p => by rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, s N p, ← t N p, map_mul_vec_1]⟩)
        (fun g a ⟨b, s⟩ => ⟨ad D.L ℤ g *ᵥ b, fun N p => by
          rw [map_mul_vec_1, map_mul_vec_1, mulVec_mulVec, cm N p, ← mulVec_mulVec, s N p]⟩) (Pi.single j 1)
      exact (exists_nsmul_mem_lattice_span (f := fun N => (v' N * z * v N) i j) (c := b i) (fun N N' p d => (conjugate_period_lattice_iff_local.2 (by
        simp only [map_mul, conjugate_period_lattice_iff_local.1 (w.cyclotomic_exponents_compatible N N' p d).1, conjugate_period_lattice_iff_local.1 (w.cyclotomic_exponents_compatible N N' p d).2]) :
          ConjugatePeriodLattice N (v' N * z * v N) (v' N' * z * v N')) i j) t0 fun N p => by
            have := dvd_sub_iff_reduction_eq.2 (map_mul_vec_1.trans (hb N p)) i
            rwa [mulVec_smul, mulVec_single_one] at this).imp fun _ => And.right
    choose z' s using s
    replace s : ∀ N, 0 < N → finite_type_countable_fibre_relations N (v' N * z * v N) = finite_type_countable_fibre_relations N (of z') := fun N p => conjugate_period_lattice_iff_local.1 fun i j => s i j N p
    exact ⟨transpose_mul_eq_mul (projector_commutes_ad hz) x, of z', fun g => relation_matrix_injective fun N p => by rw [map_mul, map_mul, ← s N p, cm N p],
      fun N p => by rw [← s N p, map_mul, map_mul, mul_assoc _ (finite_type_countable_fibre_relations N (v N)), ite_101 N p, mul_one]⟩
  obtain ⟨z', -, r⟩ := (st z hz).2
  obtain rfl := conjugate_period_lattice_criterion map_ring_bifiltration_exp_mul_exp (fiber_matrix_pos_def (connectedComponentIn_subset _ _ c.1)) (fun N N' p d => (w.cyclotomic_exponents_compatible N N' p d).2)
    (fun N p => (w.inv N p).1) (C.wf _ _ _ _ k').2.2.1 _ st z hz z' r
  have d := dvd_mul_left N 3
  rw [conjugate_period_lattice_iff_local, map_mul, map_mul, conjugate_period_lattice_iff_local.1 ((C.wf _ _ _ _ h).2.2.2.1 N _ q d),
    ← conjugate_period_lattice_iff_local.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (e i j), ← conjugate_period_lattice_iff_local.1 (w.cyclotomic_exponents_compatible N _ q d).1]
  linear_combination (norm := noncomm_ring) ite_101 N p * finite_type_countable_fibre_relations N z' * finite_type_countable_fibre_relations N (v N) - finite_type_countable_fibre_relations N (v N) * r N p * finite_type_countable_fibre_relations N (v N) -
    finite_type_countable_fibre_relations N (v N) * finite_type_countable_fibre_relations N z' * ist_101 N p

end finite_scale_index.fib_100.ResidueMatrixSubmodule
