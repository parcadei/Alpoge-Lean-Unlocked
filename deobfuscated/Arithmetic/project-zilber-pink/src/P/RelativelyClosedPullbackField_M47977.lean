import P.TraceBoundOfEntryBounds_M71210

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PolynomialMatrixIntegrals
open Matrix Finset
variable {n Q : ℕ} {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)} {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
  {S S' : Set (M n ℚ)}
def RelativelyClosedPullbackField (Q : ℕ) (A : Subalgebra ℚ (M n ℚ)) : Prop := ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, BoundedProjectionData A.toSubmodule b b' ∧ ∀ i, bounded_field_representation 7 Q (b i) ∧ bounded_field_representation 7 Q (b' i)
variable (g₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 Q) (h_loc_20795 : n * n ≤ Q) (lin : matrix_submodule_condition_3)
include g₀ h_loc_20795 lin
theorem scalar_extension_valuation_estimate (f : NondegenerateThetaFrame ψ a e A C U Ψ) (bilinear_mem_shifted_stage : RelativelyClosedPullbackField Q (B a)) (coordinate_row_pairing : RelativelyClosedPullbackField Q A) (period_series_value : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ bounded_field_representation 6 Q y})
    (matrix_transform_bound_mono_1 : bounded_field_representation 0 Q e) (h_loc_15993 : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) : ∃ (S S' : Set (M n ℚ)) (c₀ : ℕ),
    (∀ x ∈ S ∪ S', bounded_field_representation 15 Q x) ∧ c₀ ≤ PolynomialMatrix_4.E 8 Q ∧ S ⊆ B a ∧ S' ⊆ A ∧ 0 < c₀ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] (κ : M n ℚ →ₗ[ℚ] R) q Λ₀ Λ E tr,
    WeightedPullbackData ψ a κ → ConjugateIntegralOrder q Λ₀ Λ E tr → 0 < q → c₀ ∣ q → (∀ x ∈ S, q • κ x ∈ Λ₀ ∧ tr (κ x) ≤ q) → (∀ x ∈ S', q • κ x ∈ Λ) →
    ∀ (N : ℕ) (g u : R), 0 < N → g = 1 + (q ^ 8 * N) • u → u ∈ Λ → star g * g = 1 → g * star g = 1 → g * (1 - κ e) = 1 - κ e →
    (∀ c ∈ C, e * c * e = c → κ c ∈ E ∧ star g * κ c * g ∈ E) → ∃ G, ∃ v ∈ Λ, G = 1 + N • v ∧ star G * G = 1 ∧ G * κ e = g * κ e ∧
      (∀ c ∈ C, Commute (κ c) G) ∧ ∀ j (W : Submodule ℚ R), (∀ z, (∀ y, Commute y z) → ∀ y ∈ U j, (z + star z) * κ y ∈ W) →
        ∀ x ∈ U j, G * κ x * star G ∈ W := by
  have sk := f.fx.sk
  obtain ⟨AB, finite_size_condition_1, complex_structure_intertwine, UniformBounds_1⟩ := f.le
  obtain ⟨e1, e2, assemble_modular_levels⟩ := f.eval_product_coeff_relation
  obtain ⟨_, lb, b, b', hb, exists_subst_hom_preserving_constant⟩ := bilinear_mem_shifted_stage
  obtain ⟨ν, n1, power_growth_estimate_of_le_pow, h_loc_9762⟩ := theta_level_projection_bound g₀ h_loc_20795 lin f.fx lb hb exists_subst_hom_preserving_constant
  obtain ⟨dot_product_ad_eq, -, c, c', hc, rational_scale_1⟩ := coordinate_row_pairing
  let C₀ := C.toSubmodule ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℚ (e, e)) .id
  have bounded_relation_complexity_of_projection : ∀ x ∈ C₀, coefficient_bound_of_algebraic_independence ψ x ∈ C₀ := fun x p => ⟨f.bounded_relation_complexity_of_projection x p.1, by
    simpa only [sk.mul, e2, ← mul_assoc] using! congrArg (coefficient_bound_of_algebraic_independence ψ) (show e * x * e = x from p.2)⟩
  have nondegenerate_frame_of_lie_subalgebra : Non_101 C₀ := fun x p h => by_contra fun z => (f.pos x p.1 p.2 z).ne' ((trace_mul_comm _ _).trans (h _ (bounded_relation_complexity_of_projection x p)))
  obtain ⟨_, d, hd, d0⟩ := exists_bounded_projection (U := C₀) (coefficient_bound_of_algebraic_independence ψ) bounded_relation_complexity_of_projection sk.exists_continuous_polynomial_divided_difference (fun x y => by rw [← sk.trdeg_of_independent_coordinate_polynomials, sk.mul, sk.exists_continuous_polynomial_divided_difference]) nondegenerate_frame_of_lie_subalgebra
  have period_matrix_submodule : Submodule.span ℚ {y | y ∈ C₀ ∧ bounded_field_representation 8 Q y} = C₀ := le_antisymm (Submodule.span_le.2 fun _ p => p.1) fun x p => by
    rw [← show e * x * e = x from p.2]
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (LinearMap.mulLeftRight ℚ (e, e)) _)).2 (fun y r => ?_) (period_series_value x p.1))
    exact Submodule.subset_span ⟨⟨C.mul_mem (C.mul_mem assemble_modular_levels r.1) assemble_modular_levels, show e * (e * y * e) * e = e * y * e by
      rw [← mul_assoc, ← mul_assoc, e1, mul_assoc, e1]⟩, local_number_field_estimate g₀ h_loc_20795 (local_number_field_estimate g₀ h_loc_20795 matrix_transform_bound_mono_1.mono r.2) matrix_transform_bound_mono_1.mono⟩
  obtain ⟨_, ld, d₁, d₂, hd₁, sd⟩ := exists_bounded_basis_data g₀ h_loc_20795 lin period_matrix_submodule nondegenerate_frame_of_lie_subalgebra fun _ p => p.2
  have wei_121 : ∀ i, 0 < (coefficient_bound_of_algebraic_independence ψ (d i) * d i).trace⁻¹ := fun i => inv_pos.2 (f.pos _ (hd.m i).1 (hd.m i).2 fun z => d0 i (by simp [z]))
  generalize hw : (fun i => (coefficient_bound_of_algebraic_independence ψ (d i) * d i).trace⁻¹) = w
  simp only [congrFun hw] at hd wei_121
  have h_le_120 : ∀ y, (∀ x ∈ A, Commute x y) → ∀ x ∈ C₀, y * x ∈ C₀ ∧ x * y ∈ C₀ := fun y p x r => by
    have : e * x * e = x := r.2
    exact ⟨⟨C.mul_mem (f.adjoint_commutator_estimate y p).1 r.1, show e * (y * x) * e = y * x by
      rw [← mul_assoc, (f.adjoint_commutator_estimate y p).2, mul_assoc y, mul_assoc y, this]⟩, C.mul_mem r.1 (f.adjoint_commutator_estimate y p).1, show e * (x * y) * e = x * y by
      rw [← mul_assoc, mul_assoc _ y, ← (f.adjoint_commutator_estimate y p).2, ← mul_assoc, this]⟩
  have modular_divisibility : ∀ x, ∑ i, d i * x * w i • coefficient_bound_of_algebraic_independence ψ (d i) ∈ A := fun x => mem_of_mem_bicommutant f.nd fun y p => (hd.adjoint_commutator_estimate (h_le_120 y p) x).symm
  have h_le_1636 : ∀ i, d i ∈ B a ∧ w i • coefficient_bound_of_algebraic_independence ψ (d i) ∈ B a := fun i => ⟨finite_size_condition_1 (hd.m i).1, finite_size_condition_1 (hd.m' i).1⟩
  obtain ⟨c₁, c1, hc1, s1⟩ : ∃ c₁ : ℕ, 0 < c₁ ∧ (∀ i : (Fin dot_product_ad_eq ⊕ Fin dot_product_ad_eq) × Fin n × Fin n, ∃ z : ℤ, c₁ • i.1.elim c c' i.2.1 i.2.2 = z) ∧
      c₁ = (PolynomialMatrix_4.E 7 Q).factorial := ⟨_, Nat.factorial_pos _, fun ⟨i, j, l⟩ => exists_denominator_in_power (by
        cases i; exacts [((rational_scale_1 _).1 j l).2, ((rational_scale_1 _).2 j l).2]), rfl⟩
  let c₂ := fun _ : Fin n × Fin n => Q.factorial
  have c2 : ∀ i, 0 < c₂ i := fun _ => Q.factorial_pos
  have nor_101 := fun i : Fin n × Fin n => factorial_smul_aeval_mem_subring (h_loc_15993 i.1 i.2)
  refine ⟨{1, ∑ i, w i • coefficient_bound_of_algebraic_independence ψ (d i) * d i} ∪ (Set.range b ∪ Set.range fun i => b' i * ν), Set.range c ∪ (Set.range c' ∪ Set.range
    fun j => ∑ i, d i * c' j * w i • coefficient_bound_of_algebraic_independence ψ (d i)), 3 * (c₁ * ∏ i, c₂ i), ?_, ?_, ?_, ?_,
    mul_pos three_pos (mul_pos c1 (prod_pos fun i _ => c2 i)), ?_⟩
  · rintro _ (((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact bounded_field_representation_one g₀
    · exact (congrArg (bounded_field_representation 15 Q) (hd.symm.analytic_growth_of_local_bounds hd₁.symm (LinearMap.mul ℚ _))).mpr (sum_mul_pow_eq_pow_mul_sum g₀ ld fun i => local_number_field_estimate g₀ h_loc_20795 (sd i).2 (sd i).1.2.mono)
    · exact (exists_subst_hom_preserving_constant i).1.mono
    · exact (local_number_field_estimate g₀ h_loc_20795 (exists_subst_hom_preserving_constant i).2.mono h_loc_9762).mono
    · exact (rational_scale_1 i).1.mono
    · exact (rational_scale_1 i).2.mono
    exact (congrArg (bounded_field_representation 15 Q) (hd.projection_sum_independent_of_basis hd₁ (c' i))).mpr (sum_mul_pow_eq_pow_mul_sum g₀ ld fun j => local_number_field_estimate g₀ h_loc_20795 (local_number_field_estimate g₀ h_loc_20795 (sd j).1.2 (rational_scale_1 i).2.mono).mono (sd j).2)
  · rw [s1, prod_const, card_univ]
    exact PolynomialMatrix_4.con_101 g₀ (PolynomialMatrix_4.Le.mono (j := 6) (.mul .exists_exponential_counting_parameters (.mul (.norm_group_error_le (.measure_singleton_eq_zero le_rfl)) (.pow (.norm_group_error_le (.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 7 Q)))
      (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 7 (by simpa using h_loc_20795)))))))
  · rintro _ ((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [one_mem _, sum_mem fun i _ => mul_mem (h_le_1636 i).2 (h_le_1636 i).1, hb.m i, (B a).mul_mem (hb.m' i) (power_growth_estimate_of_le_pow a (Commute.refl a))]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc.m i, hc.m' i, modular_divisibility _]
  intro R _ _ _ _ _ _ κ q Λ₀ Λ E tr k r q0 exists_monic_division_degree_bound hS hS' N g u is_compatible_lie_extension eg h_arg_3939 g1 g2 lift_compatibility_of_intertwining pow_mul_pow_mem
  obtain ⟨Z, _, _, _, _, _, _, τ, inj, lie_bracket_intertwining⟩ := star_algebra_tower_compatibility R
  obtain ⟨s, π, t, hT⟩ := exists_rational_intertwiner_of_weight_vanishing f.fx hb n1 power_growth_estimate_of_le_pow k inj lie_bracket_intertwining
  obtain ⟨q', hq⟩ := (dvd_mul_right _ _).trans exists_monic_division_degree_bound
  have exi_138 : ∀ x ∈ _, ∀ j, 2 * tr (κ x) < (q ^ (j + 2) * N : ℕ) := fun x p j => (mul_le_mul_of_nonneg_left (hS x p).2 two_pos.le).trans_lt (by
    have := mul_pos (pow_pos q0 j) is_compatible_lie_extension
    have : 3 ≤ q := by omega
    exact_mod_cast (by rw [pow_add, mul_right_comm, sq]; nlinarith : 2 * q < q ^ (j + 2) * N))
  let O := Λ.comap (algebraMap Z R)
  have cm : ∀ {j}, c j ∈ B a ∧ c' j ∈ B a := ⟨AB (hc.m _), AB (hc.m' _)⟩
  have T1 : ∀ x y, (s (x * y)).trace = (s (y * x)).trace := fun x y => by rw [t.cont_diff_at_smul_fderiv_apply, t.cont_diff_at_smul_fderiv_apply, trace_mul_comm]
  have adjoint_translation_formula : ∀ x ∈ Λ, q ^ 2 • (s x).trace ∈ O := fun x p => by
    obtain ⟨A, A', i, i', h⟩ := r.exists_alg_equiv_of_fixed_values
    refine (h _).2 ?_
    rw [← Algebra.commutes, mul_assoc, i', mul_one, ← one_mul x, ← i, mul_assoc, T1, map_nsmul, hT, smul_sum]
    refine sum_mem fun i _ => ?_
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (hS _ (.inr (.inl ⟨i, rfl⟩))).1 ((h x).1 p)) (hS _ (.inr (.inr ⟨i, rfl⟩))).1
  have AdjointGeneratingTriple : ∀ y ∈ _, ∀ x ∈ Λ, q ^ 3 • (s (κ y * x)).trace ∈ O := fun y p x m => by
    simpa only [smul_mul_assoc, map_nsmul, trace_smul, smul_smul, ← pow_succ] using adjoint_translation_formula _ (mul_mem (hS' y p) m)
  have multivariate_polynomial_condition_29 : ∀ (z : Fin dot_product_ad_eq → Z) j, (∀ i, q ^ j • z i ∈ O) → q ^ (j + 1) • π (∑ i, z i • up Z (c i)) ∈ Λ := fun z j h => by
    simpa only [map_sum, map_smul, t.pu cm.1, smul_sum, map_nsmul, smul_mul_smul_comm, ← pow_succ, ← Algebra.smul_def] using
      Λ.sum_mem (t := univ) fun i _ => mul_mem (show algebraMap Z R _ ∈ Λ from h i) (hS' _ (.inl ⟨i, rfl⟩))
  have h_mem_1919 : ∀ (i : Fin dot_product_ad_eq ⊕ Fin dot_product_ad_eq) j l, q • up Z (i.elim c c') j l ∈ O := fun i j l => by
    obtain ⟨_, rfl⟩ := ((dvd_mul_right _ _).mul_left 3).trans exists_monic_division_degree_bound
    obtain ⟨z, h⟩ := hc1 (i, j, l)
    rw [mul_comm, mul_smul, matrix_lift_apply, ← map_nsmul, h, map_intCast]
    exact nsmul_mem (intCast_mem O z) _
  have sc : ∀ {y x}, y ∈ B a → Commute (κ y) x → Commute (up Z y) (s x) := fun p h =>
    (t.sl p _).1.symm.trans ((congrArg s h).trans (t.sl p _).2)
  have ex : ∀ x, (∀ y, (∀ x ∈ A, Commute x y) → Commute (κ y) x) → ∑ j, (s (κ (c' j) * x)).trace • up Z (c j) = s x := fun x h => by
    simpa only [t.sl cm.2] using hc.trace_dual_basis_reconstruction fun y p => (sc (finite_size_condition_1 (f.adjoint_commutator_estimate y p).1) (h y p)).symm
  obtain ⟨P, hP⟩ : ∃ P : R →+ R, ∀ x, ∑ i, κ (w i • coefficient_bound_of_algebraic_independence ψ (d i)) * (x * κ (d i)) = P x := ⟨AddMonoidHom.mk'
    (fun x => ∑ i, κ (w i • coefficient_bound_of_algebraic_independence ψ (d i)) * (x * κ (d i))) fun x y => by
    simp only [mul_add, add_mul, sum_add_distrib], fun _ => rfl⟩
  have scaled_corrections_mem_valuation_subring : ∀ x ∈ Λ, q ^ 4 • P x ∈ Λ := fun x m => by
    rw [← t.zero_free_polydisc_iff_ring_bifiltration (P x), ← ex _ fun y p => ?_]
    · refine multivariate_polynomial_condition_29 _ 3 fun j => ?_
      convert AdjointGeneratingTriple _ (.inr (.inr ⟨j, rfl⟩)) x m using 2
      simp only [← hP, mul_sum, sum_mul, map_sum, trace_sum, k.mul (h_le_1636 _).1 (mul_mem cm.2 (h_le_1636 _).2), k.mul cm.2 (h_le_1636 _).2, mul_assoc,
        T1 (κ (d _))]
    have : ∑ i, κ (y * w i • coefficient_bound_of_algebraic_independence ψ (d i)) * (x * κ (d i)) = ∑ i, κ (w i • coefficient_bound_of_algebraic_independence ψ (d i)) * (x * κ (d i * y)) :=
      hd.symm.adjoint_rationality_of_fixed_field (((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeft ℚ x)).compl₁₂ κ κ) (h_le_120 y p)
    simpa only [Commute, SemiconjBy, ← hP, mul_sum, sum_mul, mul_assoc, k.mul (finite_size_condition_1 (f.adjoint_commutator_estimate y p).1) (h_le_1636 _).2,
      k.mul (h_le_1636 _).1 (finite_size_condition_1 (f.adjoint_commutator_estimate y p).1)] using this
  have h_mem_496 : g ∈ Λ := eg ▸ add_mem (one_mem _) (nsmul_mem h_arg_3939 _)
  have sg : star g = 1 + (q ^ 8 * N) • star u := by rw [eg, star_add, star_one, star_nsmul]
  have scaled_degree_difference_correction : ∀ x ∈ C₀, Commute (κ x) g := fun x p => by
    obtain ⟨-, -, j, hj⟩ := r.st _ (add_mem (mul_mem (scaled_corrections_mem_valuation_subring _ (r.st u h_arg_3939).1) h_mem_496) (nsmul_mem (mul_mem (scaled_corrections_mem_valuation_subring 1 (one_mem _)) h_arg_3939) q))
    have := weighted_trace_comparison r.residue_approximation_of_discrete_norm r.pos (w := w) (k := fun i => κ (d i)) (k' := fun i => star g * κ (d i) * g) (N := q ^ 3 * N) (t := -j)
      (fun i => ⟨wei_121 i, (pow_mul_pow_mem _ (hd.m i).1 (hd.m i).2).1, (pow_mul_pow_mem _ (hd.m i).1 (hd.m i).2).2, by
        simp only [star_mul, star_star, mul_assoc, r.scaled_matrix_product_expansion (star g), g2, mul_one, ← mul_assoc g, one_mul]⟩) (by
        have p1 := hP 1
        have p2 := congrArg (· * g) (hP (star g))
        simp only [map_smul, k.st (h_le_1636 _).1, one_mul, sum_mul, mul_assoc _ _ g] at p1 p2
        simp only [mul_assoc _ _ g, p1, p2, Int.cast_neg, ← hj, mul_neg, ← nsmul_eq_mul, ← map_nsmul tr, ← map_sub, ← map_neg]
        rw [sg, map_add, add_mul, show P 1 * g = P 1 + (q ^ 8 * N) • (P 1 * u) by
          rw [eg, mul_add, mul_one, mul_smul_comm]]
        simp only [smul_mul_assoc, map_nsmul P]
        congr 1
        module) (by simpa only [map_sum, k.mul (h_le_1636 _).2 (h_le_1636 _).1, map_smul, k.st (h_le_1636 _).1] using exi_138 _ (.inl (.inr rfl)) 1)
    rw [← hd.e x p, map_sum]
    refine Commute.sum_left _ _ _ fun i _ => map_smul κ _ _ ▸ Commute.smul_left ?_ _
    simpa only [← mul_assoc, g2, one_mul] using! (congrArg (g * ·) (this i)).symm
  have h_loc_19327 := mul_pos (pow_pos q0 8) is_compatible_lie_extension
  have unit_of_sub_mem_nonunits : ∀ {x}, Commute x g → Commute x u := fun h => eq_of_nsmul_eq_of_pos h_loc_19327 (by
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using h.eq)
  have valuation_eq_of_uniformization : u * κ e = u := (sub_eq_zero.1 (eq_of_nsmul_eq_of_pos h_loc_19327 (by
    rwa [eg, add_mul, one_mul, smul_mul_assoc, add_eq_left, mul_one_sub, ← smul_zero (q ^ 8 * N)] at lift_compatibility_of_intertwining))).symm
  have definable_exists_bounded_degree := ex u fun y p => by
    have h1 := unit_of_sub_mem_nonunits (scaled_degree_difference_correction e ⟨assemble_modular_levels, show e * e * e = e by rw [e1, e1]⟩)
    have h2 := (unit_of_sub_mem_nonunits (scaled_degree_difference_correction _ (h_le_120 y p e ⟨assemble_modular_levels, show e * e * e = e by rw [e1, e1]⟩).1)).eq
    rwa [k.mul (finite_size_condition_1 (f.adjoint_commutator_estimate y p).1) (finite_size_condition_1 assemble_modular_levels), mul_assoc, h1.eq, valuation_eq_of_uniformization, ← k.mul (finite_size_condition_1 (f.adjoint_commutator_estimate y p).1) (finite_size_condition_1 assemble_modular_levels), ← (f.adjoint_commutator_estimate y p).2,
      k.mul (finite_size_condition_1 assemble_modular_levels) (finite_size_condition_1 (f.adjoint_commutator_estimate y p).1), ← mul_assoc, valuation_eq_of_uniformization] at h2
  have mixed_anticommutator_eq_scaled_delta : ∀ i j, (q ^ 4 • s u) i j ∈ O := fun i j => by
    simpa only [← definable_exists_bounded_degree, Matrix.smul_apply, Matrix.sum_apply, smul_sum, smul_mul_smul_comm, ← pow_succ, smul_eq_mul] using!
      O.sum_mem (t := univ) fun l _ => mul_mem (AdjointGeneratingTriple _ (.inr (.inl ⟨l, rfl⟩)) u h_arg_3939) (h_mem_1919 (.inl l) i j)
  have y2 : ∀ i j, (q ^ 5 • (s u + disjoint_average_norm_dist_bounds (s u))) i j ∈ O := fun i j => by
    have : q • star ((q ^ 4 • s u) i j) ∈ O := by
      simpa only [← algebraMap_star_comm, ← map_nsmul] using! (r.st _ (mixed_anticommutator_eq_scaled_delta i j)).1
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_add, star_nsmul, smul_smul, ← pow_succ'] using!
      add_mem (nsmul_mem (mixed_anticommutator_eq_scaled_delta i j) q) this
  have integral_mem_local_ring : a ∈ B a := Commute.refl a
  obtain ⟨l, hl⟩ := lie_bracket_intertwining (κ a) (k.lie_bracket_intertwining _ fun y p => (k.mul p integral_mem_local_ring).symm.trans ((congrArg κ (Commute.symm p)).trans (k.mul integral_mem_local_ring p)))
  have a1 : ∀ x, up Z a * s x = l • s x ∧ s x * up Z a = l • s x := fun x => by
    simp only [← (t.sl integral_mem_local_ring x).1, ← (t.sl integral_mem_local_ring x).2, ← hl, ← Algebra.commutes, ← Algebra.smul_def, map_smul, and_self]
  have a2 : ∀ x, up Z a * disjoint_average_norm_dist_bounds (s x) = -l • disjoint_average_norm_dist_bounds (s x) := fun x => by
    simpa only [map_mul, map_matrix_up, finite_support_map_smul, show star l = -l from inj (by
      rw [algebraMap_star_comm, map_neg, hl, ← k.st integral_mem_local_ring, f.fx.as, map_neg])] using congrArg disjoint_average_norm_dist_bounds (a1 x).1
  have def_101 : ∀ x y, s x * disjoint_average_norm_dist_bounds (s y) = 0 := fun x y => by
    refine (((f.fx.exists_bounded_conjugate_fields a fun _ p => Commute.symm p).2 f.fx.a0).map (up Z)).mul_right_eq_zero.1 (eq_of_nsmul_eq_of_pos two_pos ?_)
    have := mul_assoc (s x) (up Z a) (disjoint_average_norm_dist_bounds (s y))
    rw [(a1 x).2, a2, smul_mul_assoc, mul_smul_comm, neg_smul] at this
    rw [← mul_assoc, (a1 x).1, smul_mul_assoc, two_smul, smul_zero, add_eq_zero_iff_eq_neg, ← this]
  have ist_100 : ∀ x y, disjoint_average_norm_dist_bounds (s x) * s y = 0 := fun x y => by simpa only [map_mul, witt_lift_involution, map_zero] using congrArg disjoint_average_norm_dist_bounds (def_101 x y)
  have uniform_bound_self_adjoint_integral_matrix : ∀ x, Commute (up Z a) (s x) := fun x => (a1 x).1.trans (a1 x).2.symm
  obtain ⟨x, hx⟩ : ∃ x, (q ^ 8 * N) • u = x := ⟨_, rfl⟩
  have m1 : (1 + s (star x)) * (1 + s x) = 1 := by
    have : star x + x + star x * x = 0 := by
      rw [eg, hx, star_add, star_one] at g1
      linear_combination (norm := noncomm_ring) g1
    have := congrArg s this
    rw [map_add, map_add, t.cont_diff_at_smul_fderiv_apply, map_zero] at this
    linear_combination (norm := noncomm_ring) this
  have d2 : (1 + disjoint_average_norm_dist_bounds (s x)).det = star (1 + s x).det := by
    rw [show 1 + disjoint_average_norm_dist_bounds (s x) = disjoint_average_norm_dist_bounds (1 + s x) by rw [map_add, map_one]]; exact ((starRingEnd Z).map_det _).symm
  have d1 : (1 + s x).det = 1 := by
    obtain ⟨z, m, h⟩ := bordered_matrix_identity mixed_anticommutator_eq_scaled_delta (q ^ 4 * N)
    rw [smul_smul, mul_right_comm, ← pow_add, ← map_nsmul, hx] at h
    obtain ⟨-, -, j, hj⟩ := r.st _ m
    refine inj ((weighted_trace_comparison r.residue_approximation_of_discrete_norm r.pos (w := fun _ : Unit => 1) (k := fun _ => algebraMap Z R 1) (N := q ^ 4 * N) (t := -j) (fun _ =>
      ⟨one_pos, (r.exists_common_valuation_denominator _ fun _ => (Algebra.commutes _ _).symm).1, (r.exists_common_valuation_denominator _ fun _ => (Algebra.commutes _ _).symm).1, by
        simp only [← algebraMap_star_comm, ← map_mul, ← d2]
        rw [← sk.det, map_add, sk.tendsto_of_flat_valuation_transfer, ← t.section_star, ← det_mul, m1, det_one, star_one, one_mul]⟩) ?_ ?_ ()).symm)
    · simp only [h, univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, map_add, map_nsmul, hj, Int.cast_neg]
      push_cast; ring
    simpa only [univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, k.one] using exi_138 _ (.inl (.inl rfl)) 2
  have spe_100 : 1 + s x + disjoint_average_norm_dist_bounds (s x) = 1 + (q ^ 3 * N) • q ^ 5 • (s u + disjoint_average_norm_dist_bounds (s u)) := by
    simp only [← hx, map_nsmul]; module
  have commute_ad : s x * up Z e = s x := by rw [← (t.sl (finite_size_condition_1 assemble_modular_levels) x).2, ← hx, smul_mul_assoc, valuation_eq_of_uniformization]
  obtain ⟨h1, h2, h3, h4⟩ := f.pull (O := O) τ (fun z m => ⟨(isIntegral_algHom_iff (algebraMap Z R).toIntAlgHom inj).1 (r.st _ m).2.1,
    fun h => by_contra fun z0 => by
      obtain ⟨v, wed_100⟩ := (r.exists_common_valuation_denominator _ fun _ => (Algebra.commutes z _).symm).2 m ((map_ne_zero_iff _ inj).2 z0)
      obtain ⟨z', hz⟩ := lie_bracket_intertwining ↑v⁻¹ fun y => Commute.units_inv_right (wed_100 ▸ (Algebra.commutes z y).symm)
      simpa [h] using congrArg τ (inj (by rw [map_mul, hz, ← wed_100, v.mul_inv, map_one]) : z * z' = 1)⟩)
    (y := (q ^ 2 * q' * N) • q ^ 5 • (s u + disjoint_average_norm_dist_bounds (s u))) rfl (by rw [spe_100, smul_smul 3, pow_succ q 2]; congr 2; rw [hq]; ring)
    (fun i j => nsmul_mem (y2 i j) _) (def_101 x x) (a1 x).1 (a2 x) d1 (by rw [d2, d1, star_one]) (by
      have dot_product_singleton_words := congrArg disjoint_average_norm_dist_bounds m1
      simp only [map_mul, map_add, map_one] at dot_product_singleton_words
      rw [map_add, map_add, sk.tendsto_of_flat_valuation_transfer, ← t.section_star, show coefficient_bound_of_algebraic_independence ψ (s x) = disjoint_average_norm_dist_bounds (s (star x)) by rw [t.section_star, coefficient_bound_map_1, witt_lift_involution]]
      linear_combination (norm := noncomm_ring) m1 + dot_product_singleton_words + def_101 (star x) x + ist_100 (star x) x) (by
      have := congrArg disjoint_average_norm_dist_bounds commute_ad
      rw [map_mul, map_matrix_up] at this
      linear_combination (norm := noncomm_ring) -commute_ad - this) fun y p h => by
      have := sc (finite_size_condition_1 p) (hx ▸ (unit_of_sub_mem_nonunits (scaled_degree_difference_correction y ⟨p, h⟩)).smul_right _ : Commute (κ y) x)
      exact ((Commute.one_right _).add_right this).add_right (by simpa only [map_matrix_up] using this.map disjoint_average_norm_dist_bounds)
  have bG : disjoint_average_norm_dist_bounds (IntegralMatrixHypotheses Ψ (1 + s x + disjoint_average_norm_dist_bounds (s x))) = IntegralMatrixHypotheses Ψ (1 + s x + disjoint_average_norm_dist_bounds (s x)) := by
    rw [eval_frobenius_scaling, map_add, map_add, map_one, witt_lift_involution, add_right_comm]
  obtain ⟨y, h_le_4472, distinguished_value_2⟩ : ∃ y : M n Z, (∀ i j, y i j ∈ O) ∧ IntegralMatrixHypotheses Ψ (1 + s x + disjoint_average_norm_dist_bounds (s x)) = 1 + (q ^ 2 * N) • y := by
    choose y h_le_4472 distinguished_value_2 using fun i => (nor_101 i Z O (q ^ 3 * N) (fun j => (1 : M n Z) j.1 j.2) (fun j => (q ^ 5 • (s u + disjoint_average_norm_dist_bounds (s u))) j.1 j.2)
      fun j => ⟨O.matrix.one_mem j.1 j.2, y2 _ _⟩).2
    choose v wed_100 using fun i => (((dvd_prod_of_mem c₂ (mem_univ i)).mul_left c₁).mul_left 3).trans exists_monic_division_degree_bound
    refine ⟨of fun i j => v (i, j) • y (i, j), fun i j => nsmul_mem (h_le_4472 _) _, ?_⟩
    rw [spe_100]
    nth_rw 2 [← f.tendsto_of_flat_valuation_transfer]
    ext i j
    refine eq_of_nsmul_eq_of_pos (c2 (i, j)) ((distinguished_value_2 (i, j)).trans ?_)
    rw [Matrix.add_apply, smul_add, Matrix.smul_apply, of_apply, smul_smul, smul_smul, mul_right_comm (c₂ (i, j)), ← wed_100 (i, j), ← mul_assoc, ← pow_succ']
    rfl
  generalize IntegralMatrixHypotheses Ψ (1 + s x + disjoint_average_norm_dist_bounds (s x)) = G at h1 h2 h3 h4 bG distinguished_value_2
  have aG := h3 a complex_structure_intertwine
  have p1 : π 1 = 1 := by rw [← map_one (up Z), t.pu (one_mem _), k.one]
  have product_coordinate_model_of_automorphic_norm : star (π G) = π (coefficient_bound_of_algebraic_independence ψ G) := by rw [← t.proj_transform_eq_star aG, bG]
  refine ⟨π G, q ^ 2 • π y, ?_, by rw [distinguished_value_2, map_add, p1, map_nsmul, smul_smul, mul_comm], by
    rw [product_coordinate_model_of_automorphic_norm, ← t.pm (sk.adjoint_commutator_estimate (by rw [coefficient_map_upper_block, f.fx.as, map_neg]) aG), h2, p1], ?_, fun y p => ?_, fun j W h y p => ?_⟩
  · rw [← hc.trace_dual_basis_reconstruction (X := y) fun z p => eq_of_nsmul_eq_of_pos (mul_pos (pow_pos q0 2) is_compatible_lie_extension) (by
      simpa only [distinguished_value_2, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using (h3 z (f.adjoint_commutator_estimate z p).1).symm.eq)]
    refine multivariate_polynomial_condition_29 _ 1 fun i => ?_
    simpa only [pow_one, trace, diag_apply, mul_apply, smul_sum, smul_mul_assoc] using!
      O.sum_mem (t := univ) fun j _ => O.sum_mem (t := univ) fun l _ => mul_mem (h_mem_1919 (.inr i) j l) (h_le_4472 l j)
  · have : π (disjoint_average_norm_dist_bounds (s x) * up Z e) = 0 := by rw [← one_mul (π _), ← t.zero_free_polydisc_iff_ring_bifiltration 1, ← t.pm (uniform_bound_self_adjoint_integral_matrix 1), ← mul_assoc, def_101, zero_mul, map_zero]
    rw [← t.pu (finite_size_condition_1 assemble_modular_levels), ← t.pm aG, h1, add_mul, map_add, this, add_zero, t.pm ((Commute.one_right _).add_right (uniform_bound_self_adjoint_integral_matrix x)), map_add, p1,
      t.zero_free_polydisc_iff_ring_bifiltration, eg, hx]
  · rw [← t.pu (finite_size_condition_1 p), Commute, SemiconjBy, ← t.pm aG, ← t.pm (Commute.map (finite_size_condition_1 p) (up Z)), (h3 y p).eq]
  obtain ⟨z, v, wed_100, specialize_integer_variables⟩ := h4 j y p
  have h_loc_5276 := congrArg disjoint_average_norm_dist_bounds specialize_integer_variables
  simp only [map_mul, coefficient_bound_map_1, bG, map_matrix_up, map_sum, finite_support_map_smul] at h_loc_5276
  refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
  rw [product_coordinate_model_of_automorphic_norm, ← t.pu (UniformBounds_1 j y p), ← t.pm aG, ← t.pm (aG.mul_right (Commute.map (UniformBounds_1 j y p) (up Z))), two_smul, ← map_add,
    congrArg₂ (· + ·) specialize_integer_variables h_loc_5276, ← sum_add_distrib, map_sum]
  exact sum_mem fun i _ => by simpa only [← add_smul, map_smul, t.pu (UniformBounds_1 j _ (wed_100 i)), ← algebraMap_star_comm, ← map_add,
    ← Algebra.smul_def] using h _ (fun _ => (Algebra.commutes (z i) _).symm) _ (wed_100 i)

theorem span_of_bounded_representations (f : NondegenerateThetaFrame ψ a e (Algebra.adjoin ℚ S') C U Ψ) (hS : B a = Algebra.adjoin ℚ S) (complex_transform : ∀ s ∈ S, bounded_field_representation 0 Q s) (h_le_5577 : ∀ s ∈ S', bounded_field_representation 0 Q s)
    (period_series_value : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ bounded_field_representation 6 Q y}) (matrix_transform_bound_mono_1 : bounded_field_representation 0 Q e) (h_loc_15993 : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) :
    ∃ c ≤ PolynomialMatrix_4.E 18 Q, 0 < c ∧ ∀ m ψ' a' κ (P : M m ℝ) q (θ : M n ℚ → _),
    InvolutionPreservingRepresentation ψ a S S' ψ' a' κ P q → c.factorial ∣ q → (∀ x, P * up ℝ (κ x) * coefficient_bound_of_algebraic_independence ψ' P = θ x) → q ^ c • θ e ∈ Λ m ∧ ∀ (N : ℕ) J g u, ZeroFreePolydisc ψ' J →
    Commute (up ℝ a') J → 0 < N → g = 1 + ((q ^ c) ^ 8 * N) • u → u ∈ Λ m → Commute (up ℝ a') u → coefficient_bound_of_algebraic_independence ψ' g * g = 1 → g * (1 - θ e) = 1 - θ e →
    (∀ c ∈ C, e * c * e = c → Commute J (θ c) ∧ Commute J (coefficient_bound_of_algebraic_independence ψ' g * θ c * g)) → ∃ G, ∃ v ∈ Λ m, G = 1 + N • v ∧ coefficient_bound_of_algebraic_independence ψ' G * G = 1 ∧
      Commute (up ℝ a') G ∧ G * θ e = g * θ e ∧ (∀ c ∈ C, Commute (θ c) G) ∧ ∀ j (W : Submodule ℝ (M m ℝ)),
        (∀ y ∈ W, up ℝ a' * up ℝ a' * y ∈ W) → (∀ y ∈ U j, θ y ∈ W) → ∀ x ∈ U j, G * θ x * coefficient_bound_of_algebraic_independence ψ' G ∈ W := by
  have scale_cutoff_1 : Non_101 (Algebra.adjoin ℚ S).toSubmodule := hS ▸ f.fx.nd
  have cont_diff_at_smul_fderiv_apply : ∀ {S}, Non_101 (Algebra.adjoin ℚ S).toSubmodule → (∀ s ∈ S, bounded_field_representation 0 Q s) → RelativelyClosedPullbackField Q (Algebra.adjoin ℚ S : Subalgebra ℚ (M n ℚ)) := fun p r =>
    (exists_bounded_basis_of_products g₀ h_loc_20795 lin p r).imp fun _ k => ⟨k.1, k.2.imp fun _ k => k.imp fun _ k => ⟨k.1, fun i => (k.2 i).2⟩⟩
  obtain ⟨T, T', c₀, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, c0, h⟩ := scalar_extension_valuation_estimate g₀ h_loc_20795 lin f (hS ▸ cont_diff_at_smul_fderiv_apply scale_cutoff_1 complex_transform) (cont_diff_at_smul_fderiv_apply f.nd h_le_5577) period_series_value matrix_transform_bound_mono_1 h_loc_15993
  obtain ⟨c, block_matrix_complexity_bound, cl⟩ : ∃ c, c ≤ PolynomialMatrix_4.E 18 Q ∧ PolynomialMatrix_4.E 17 Q < c :=
    ⟨_, le_rfl, PolynomialMatrix_4.con_101 g₀ (PolynomialMatrix_4.Le.mono (j := 1) (.add (.measure_singleton_eq_zero le_rfl) (b := 1) .exists_exponential_counting_parameters))⟩
  have c1 : c₀ ≤ c := (PolynomialMatrix_4.up t2).trans cl.le
  have c2 : 2 ≤ c := (le_trans (by norm_num) (g₀.E 17)).trans cl.le
  obtain ⟨tb, valuation_of_lie_reduction_1, denominator_mul_height_le_prod⟩ : ∃ tb ≤ c, ∀ x ∈ T, ∀ m (X : M m ℚ), x.charpoly.aeval X = 0 → X.trace ≤ m * tb :=
    ⟨n * PolynomialMatrix_4.E 15 Q, (PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 g₀ (PolynomialMatrix_4.Le.mono (j := 1) (.mul (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 15 ((Nat.le_mul_self n).trans h_loc_20795)))
      (.measure_singleton_eq_zero le_rfl))))).trans cl.le, fun x p m => trace_le_of_charpoly_annihilates fun i j => PolynomialMethods.B.height_discrepancy_bounded (t1 x (.inl p) i j)⟩
  have d1 := fun x p => bounded_matrix_representation_of_adjoin g₀ h_loc_20795 lin hS.ge scale_cutoff_1 complex_transform (hS.le (matrix_submodule_bound_combined p)) (t1 x (.inl p)) cl
  have d2 := fun x p => bounded_matrix_representation_of_adjoin g₀ h_loc_20795 lin f.le.1 f.nd h_le_5577 (integral_base_of_positive_level p) (t1 x (.inr p)) cl
  have d3 := bounded_matrix_representation_of_adjoin g₀ h_loc_20795 lin f.le.1 f.nd h_le_5577 (mem_of_mem_bicommutant f.nd fun y p => (f.adjoint_commutator_estimate y p).2) matrix_transform_bound_mono_1.mono cl
  refine ⟨c, block_matrix_complexity_bound, two_pos.trans_le c2, fun m ψ' a' κ P q θ k exists_monic_division_degree_bound hθ => ?_⟩
  obtain rfl := funext hθ
  obtain ⟨sk, s, a0⟩ := k.sk
  obtain ⟨q0, minpoly_eq_of_monic_irreducible, e1, e2, spe_100⟩ := k.den
  replace s : coefficient_bound_of_algebraic_independence ψ' (up ℝ a') = -up ℝ a' := by rw [coefficient_map_upper_block, s, map_neg]
  letI := minor_function_star_ring sk s
  have i := mul_eq_one_comm.1 k.u.1
  haveI : Nontrivial (minor_function_space (up ℝ a')) := ⟨⟨⟨_, Commute.refl _⟩, 0, fun z => a0 (up_injective_2 ((congrArg Subtype.val z).trans (map_zero _).symm))⟩⟩
  let V := (minor_function_space (up ℝ a')).val
  obtain ⟨θ, hθ⟩ : ∃ θ : M n ℚ →ₗ[ℚ] minor_function_space (up ℝ a'), ∀ x, (θ x).1 = P * up ℝ (κ x) * coefficient_bound_of_algebraic_independence ψ' P := ⟨⟨⟨fun x => ⟨_, (k.u.2.mul_right
    ((k.coeff_add_2 x).map (up ℝ))).mul_right (sk.adjoint_commutator_estimate s k.u.2)⟩, fun _ _ => Subtype.ext (by simp [mul_add, add_mul])⟩,
    fun _ _ => Subtype.ext (by simp)⟩, fun _ => rfl⟩
  have zc : ∀ x : minor_function_space (up ℝ a'), (∀ y ∈ B a, Commute (θ y) x) → x.1 ∈ Algebra.adjoin ℝ {up ℝ a'} := fun x r =>
    k.lie_bracket_intertwining _ x.2 fun y p => hθ y ▸ (r y p).map V
  have hk : WeightedPullbackData ψ a θ := ⟨Subtype.ext (by rw [hθ, k.one, map_one, mul_one, i]; rfl), fun p r => Subtype.ext (by
      simp only [Subalgebra.coe_mul, hθ, k.mul p r, map_mul, mul_assoc, ← mul_assoc _ P, k.u.1, one_mul]),
    fun p => Subtype.ext (show _ = coefficient_bound_of_algebraic_independence ψ' _ by simp only [hθ, sk.mul, sk.exists_continuous_polynomial_divided_difference, k.st p, coefficient_map_upper_block, mul_assoc]), fun x r y =>
      Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute (zc x r) (Commute.symm y.2))⟩
  let exists_alg_equiv_of_fixed_values : M m ℝ →+* M m ℝ := ⟨⟨⟨fun x => coefficient_bound_of_algebraic_independence ψ' P * x * P, by rw [mul_one, k.u.1]⟩, fun x y => by
    simp only [mul_assoc, ← mul_assoc P, i, one_mul]⟩, by simp, fun x y => by simp only [mul_add, add_mul]⟩
  have cc : ∀ x, exists_alg_equiv_of_fixed_values (P * x * coefficient_bound_of_algebraic_independence ψ' P) = x := fun x => show coefficient_bound_of_algebraic_independence ψ' P * _ * P = _ by
    simp only [mul_assoc, k.u.1, mul_one]; rw [← mul_assoc, k.u.1, one_mul]
  have finite_prime_condition_of_max_valuation_diff : ∀ s ∈ S', q • θ s ∈ (Λ m).comap V.toRingHom := fun s p => show q • (θ s).1 ∈ Λ m from hθ s ▸ spe_100 s p
  simp only [← hθ]
  refine ⟨d3 _ _ θ q hk.one hk.mul exists_monic_division_degree_bound finite_prime_condition_of_max_valuation_diff, fun N J g u zero_free_polydisc_iff_ring_bifiltration combine_residue_coordinates_with_add_hom is_compatible_lie_extension eg h_arg_3939 weighted_projectors_mul_inverse g1 g2 lift_compatibility_of_intertwining => ?_⟩
  have integral_projection_criterion : Commute (up ℝ a') g := eg ▸ (Commute.one_right _).add_right (weighted_projectors_mul_inverse.smul_right _)
  obtain ⟨G, v, h1, h2, h3, h4, h5, abv_100⟩ := h (minor_function_space (up ℝ a')) θ (q ^ c) ((Λ m).comap (exists_alg_equiv_of_fixed_values.comp V.toRingHom)) ((Λ m).comap V.toRingHom)
    ((minor_function_space J).toSubring.toAddSubgroup.comap V.toAddMonoidHom) ((traceLinearMap _ ℝ ℝ ∘ₗ V.toLinearMap).restrictScalars ℚ) hk
    ⟨⟨⟨P, k.u.2⟩, star ⟨P, k.u.2⟩, Subtype.ext k.u.1, Subtype.ext i, fun x => (congrArg (· ∈ Λ m) (cc x.1)).to_iff.symm⟩, fun x p => ⟨by
      simpa only [smul_smul, ← pow_succ, Nat.sub_add_cancel (one_le_two.trans c2)] using! nsmul_mem (e1 _ p) (q ^ (c - 1)),
      (isIntegral_algHom_iff V.toRingHom.toIntAlgHom Subtype.val_injective).1 (lam p).1, (lam p).2.1⟩, fun x y => trace_mul_comm x.1 y.1,
      fun _ => sk.trdeg_of_independent_coordinate_polynomials _, fun x r => (zero_free_polydisc_iff_ring_bifiltration x r).imp_right fun k z => Subtype.ext (k z), fun x r => ⟨(r ⟨J, combine_residue_coordinates_with_add_hom⟩).map V, fun p z => by
        obtain ⟨y, hy⟩ := (lam p).2.2.2
        obtain ⟨w, hw⟩ := (k.exists_bounded_conjugate_fields y (hy ▸ zc x fun _ _ => r _) fun d => z (Subtype.ext (hy.symm.trans (by rw [d, map_zero]; rfl)))).map (up ℝ)
        replace hw : w.1 = x.1 := hw.trans hy
        exact ⟨⟨x, ⟨w⁻¹.1, Commute.units_inv_right (hw ▸ x.2)⟩, Subtype.ext (hw ▸ w.mul_inv :), Subtype.ext (hw ▸ w.inv_mul :)⟩, rfl⟩⟩⟩
    (pow_pos q0 c) (((Nat.dvd_factorial c0 c1).trans exists_monic_division_degree_bound).pow (by omega)) (fun x p => ⟨d1 x p _ _ θ q hk.one hk.mul exists_monic_division_degree_bound fun s r =>
      show exists_alg_equiv_of_fixed_values (q • (θ s).1) ∈ Λ m by rw [map_nsmul, hθ, cc]; exact e2 s r, show (θ x).1.trace ≤ _ by
        rw [hθ, trace_mul_cycle, k.u.1, one_mul, trace_up]
        have := denominator_mul_height_le_prod x p m (κ x) ((Polynomial.aeval_algHom_apply (AlgHom.ofLinearMap (κ ∘ₗ (B a).val.toLinearMap) k.one fun x y =>
          k.mul x.2 y.2) ⟨x, matrix_submodule_bound_combined p⟩ _).trans ((congrArg κ ((Polynomial.aeval_algHom_apply (B a).val _ _).symm.trans
            (aeval_self_charpoly x))).trans (map_zero κ)))
        have l : m * tb ≤ q ^ c := (Nat.mul_le_mul minpoly_eq_of_monic_irreducible ((valuation_of_lie_reduction_1.trans c.self_le_factorial).trans (Nat.le_of_dvd q0 exists_monic_division_degree_bound))).trans
          ((sq q).ge.trans (Nat.pow_le_pow_right q0 c2))
        exact (Rat.cast_le.2 this).trans (by exact_mod_cast l)⟩) (fun x p => d2 x p _ _ θ q hk.one hk.mul exists_monic_division_degree_bound finite_prime_condition_of_max_valuation_diff) N ⟨g, integral_projection_criterion⟩ ⟨u, weighted_projectors_mul_inverse⟩ is_compatible_lie_extension
    (Subtype.ext eg) h_arg_3939 (Subtype.ext g1) (Subtype.ext (mul_eq_one_comm.1 g1)) (Subtype.ext g2) lift_compatibility_of_intertwining
  exact ⟨G, v, h1, congrArg V h2, congrArg V h3, G.2, congrArg V h4, fun c p => (h5 c p).map V, fun j W p r =>
    abv_100 j ((W.comap V.toLinearMap).restrictScalars ℚ) fun z w y t => eventually_of_chart_intersection sk s (zc z fun _ _ => w _) p (r y t)⟩

end finite_scale_index.PolynomialMatrixIntegrals
