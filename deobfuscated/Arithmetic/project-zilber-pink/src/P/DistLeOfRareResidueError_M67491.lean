import P.IterateGrowthBounds_M41225
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.ResidueMatrices
open Matrix Complex Filter Topology finite_scale_index.L PolynomialMatrixEvaluation_1 MatrixIdeal_1 Polynomial
variable {D : IsHypersurfacePresentation} {e : transform_compatible D.n ℝ} {π g : transform_compatible D.n ℚ}

theorem dist_le_of_rare_residue_error {R : Type} [CommRing R] {p c : transform_compatible D.n R} (h : ind_102 p) (hc : c ∈ matrix_analytic_at D R) :
    ∃ b ∈ Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)), p * b = p * c :=
  h.algebraic_independent_of_adjoin_eq_top ((Subalgebra.toSubmodule (Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)))).map (LinearMap.mulLeft R p))
    ⟨1, Subalgebra.one_mem _, mul_one p⟩
    (fun x => ⟨_, Algebra.subset_adjoin (R := R) ⟨x, rfl⟩, by
      show p * ad D.L R _ = _
      rw [← h.l, ← mul_assoc, h.id]⟩)
    (fun _ _ _ _ ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ ⟨v, v1, v2⟩ => ⟨u * v, Subalgebra.mul_mem _ u1 v1, by
      rw [← mem_subfield_of_algebraic_sequence, ← v2]; exact h.mul (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) u1) v⟩) hc
theorem sym {R : Type} [CommRing R] {p : transform_compatible D.n R} (h : ind_102 p) : pᵀ * scaled_mul_mem_filtration D.L R = scaled_mul_mem_filtration D.L R * p := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ← h.r, ← h.l, mul_assoc]
theorem map_mul_lift (l : ℝ →ₗ[ℚ] ℚ) (a : transform_compatible D.n ℚ) : (e * exists_positive_trace_ratio a).map l = e.map l * a := Matrix.ext fun i j => by
  simp [mul_apply, exists_positive_trace_ratio, mul_comm (e _ _), ← Rat.smul_def, mul_comm (l _)]
theorem map_scalar_matrix_mul (l : ℝ →ₗ[ℚ] ℚ) (a : transform_compatible D.n ℚ) : (exists_positive_trace_ratio a * e).map l = a * e.map l := Matrix.ext fun i j => by
  simp [mul_apply, exists_positive_trace_ratio, ← Rat.smul_def]
theorem trace_pairing_map (l : ℝ →ₗ[ℚ] ℚ) (a : transform_compatible D.n ℚ) : (e.map l * a).trace = l (e * exists_positive_trace_ratio a).trace := by
  rw [← map_mul_lift]; exact (AddMonoidHom.map_trace l _).symm
structure IsScaledOrthogonalProjection (e : transform_compatible D.n ℝ) (π : transform_compatible D.n ℚ) : Prop where
  contract_wedge : admissible_transform D e
  ce : ind_102 π
  f670928 : e * exists_positive_trace_ratio π = e
  z : ∀ v, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field v = 0) → π *ᵥ v = 0
  inj : ∀ B B', e.map (algebraMap ℝ ℂ) * minpoly_eq_of_monic_irreducible ℂ B = e.map (algebraMap ℝ ℂ) * minpoly_eq_of_monic_irreducible ℂ B' → π * B = π * B'
theorem weighted_derivative_sequence (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (h : admissible_transform D e) {U : RootCorootAxioms D.n} (t : D.ultrafilter_bounded U D.y₀) (s : D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X) :
    ∃ π, IsScaledOrthogonalProjection e π ∧ ∀ v, π *ᵥ v ∈ U := by
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := MatrixNorms_1.proj_comp_smul_add count_le_succ_height_mul_pi f670928 real_matrix_estimate_1 h t s
  exact ⟨π, ⟨h, ⟨(transpose_mul_form_eq_form_mul π 1 (by rw [p2, map_one, mul_one])).trans (mul_one π), fun v => (closed_pair_orbit_bound v).2.symm, fun v => ((closed_pair_orbit_bound v).2.trans (closed_pair_orbit_bound v).1).symm⟩,
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (by rwa [← MatrixNorms_1.map_positive_trace_ratio] at p2)),
    fun v k => projection_eq_of_bracket_eq_zero v (MatrixNorms_1.aeval_sum_eq_zero_iff_coeff real_matrix_estimate_1 h k), transpose_mul_form_eq_form_mul⟩, p1⟩
theorem IsScaledOrthogonalProjection.exists_base_coordinates_of_galois_stable_line (h : IsScaledOrthogonalProjection e π) (a : rational_transform_condition_1 D g) : g * (1 - π) = 1 - π := mulVec_injective (funext fun v => by
  rw [← mulVec_mulVec]
  refine a.2 _ fun y hy => ?_
  have := (h.contract_wedge.2 (cartier_operator_of_perfect_field ((1 - π) *ᵥ v))).2 y hy
  rwa [← lifted_matrix_mul_vec, mulVec_mulVec _ e, show exists_positive_trace_ratio (1 - π) = exists_positive_trace_ratio 1 - exists_positive_trace_ratio π from map_sub (minpoly_eq_of_monic_irreducible ℝ) _ _, trace_ratio_one, mul_sub, mul_one, h.f670928, sub_self,
    zero_mulVec, sub_zero, ← trace_ratio_one, ← show exists_positive_trace_ratio (1 - π) = exists_positive_trace_ratio 1 - exists_positive_trace_ratio π from map_sub (minpoly_eq_of_monic_irreducible ℝ) _ _, lifted_matrix_mul_vec] at this)
theorem IsScaledOrthogonalProjection.adjoint_commutator_estimate (el : orthogonal_splitting_polynomial_estimate) (h : IsScaledOrthogonalProjection e π) (a : rational_transform_condition_1 D g) : g * π = π * g := by
  have b := product_field_automorphism_of_rational el a
  have k : (1 - π)ᵀ * scaled_mul_mem_filtration D.L ℚ = scaled_mul_mem_filtration D.L ℚ * (1 - π) := by rw [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one, sym h.ce]
  have : (1 - π) * g = 1 - π := ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← k]
    conv_lhs => rw [← h.exists_base_coordinates_of_galois_stable_line a, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc gᵀ, SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration b.2 (mul_nonsing_inv _ b.1)])
  have := this.trans (h.exists_base_coordinates_of_galois_stable_line a).symm
  rwa [sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, eq_comm] at this
theorem IsScaledOrthogonalProjection.complex_minpoly_factorization (h : IsScaledOrthogonalProjection e π) : e.map (algebraMap ℝ ℂ) * minpoly_eq_of_monic_irreducible ℂ π = e.map (algebraMap ℝ ℂ) := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix h.f670928
  rwa [map_mul, show exists_positive_trace_ratio π = minpoly_eq_of_monic_irreducible ℝ π from rfl, map_rational_matrix_scalar_extension] at this

theorem IsScaledOrthogonalProjection.faithful_killing_representation (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (h : IsScaledOrthogonalProjection e π) : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
    (∀ ε ∈ Set.range fun l : ℝ →ₗ[ℚ] ℚ => e.map l, ∀ b' ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
      (ε * π * b' * b).trace = 0) → π * b = 0 := fun b hb k => by
  obtain ⟨V, t, s⟩ := exists_bounded_galois_extension lie_normalizer_reduction_1 D
  obtain ⟨e', i, -, -, n⟩ := f670928 D
  rw [← MatrixNorms_1.admissible_transform_unique real_matrix_estimate_1 h.contract_wedge i, ← exists_spanning_families_of_power_bound h.contract_wedge] at n
  have nat_matrix_to_real := MatrixIdeal_1.conjugate_commutation_criterion real_matrix_estimate_1 h.contract_wedge
  have m : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)), exists_positive_trace_ratio b ∈ matrix_analytic_at D ℝ := fun b hb =>
    map_mem_of_mem_adjoin_2 (matrix_analytic_at D ℝ) (by rintro _ ⟨x, rfl⟩; rw [adjoint_base_change]; exact lie_submodule_of_normalizer_reduction _) hb
  obtain ⟨a, a1, a2⟩ := dist_le_of_rare_residue_error nat_matrix_to_real (m b hb)
  let W := Submodule.span ℝ ((fun b => e * exists_positive_trace_ratio b) '' (Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)) : Set (transform_compatible D.n ℚ)))
  have w : W * W ≤ W := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨u, u1, rfl⟩, _, ⟨v, v1, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, mul_mem u1 v1, by simp only [matrix_transform_mul_1]; exact nat_matrix_to_real.mul (m u u1) _⟩
  have := (n V t s).2 a a1 fun c hc => by
    have hc : c ∈ matrix_analytic_at D ℝ := Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hc
    rw [a2, trace_mul_comm, ← mul_assoc, ← nat_matrix_to_real.adjoint_commutator_estimate hc]
    refine Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (exists_positive_trace_ratio b))) |>.2 ?_
      (nat_matrix_to_real.algebraic_independent_of_adjoin_eq_top W (Submodule.subset_span ⟨1, one_mem _, by simp only [trace_ratio_one, mul_one]⟩)
        (PolynomialMatrixEvaluation_1.top (W.comap (LinearMap.mulLeft ℝ e ∘ₗ matrix_to_derivation_polynomial D.L ℝ)) (algebraMap ℚ ℝ) fun x => Submodule.subset_span
          ⟨_, Algebra.subset_adjoin ⟨x, rfl⟩, by
            show e * exists_positive_trace_ratio (ad D.L ℚ _) = e * ad D.L ℝ (cartier_operator_of_perfect_field x)
            rw [← h.ce.l, matrix_transform_mul_1, ← mul_assoc, h.f670928, ad_rat_cast_2]⟩) (fun _ _ _ _ u v => w (Submodule.mul_mem_mul u v)) hc)
    rintro _ ⟨u, u1, rfl⟩
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (e * exists_positive_trace_ratio u * exists_positive_trace_ratio b).trace).1 fun l => ?_
    rw [← k _ ⟨l, rfl⟩ u u1, mul_assoc (e.map l * π), mul_assoc (e.map l), trace_pairing_map, matrix_transform_mul_1, ← mul_assoc, h.f670928, matrix_transform_mul_1, mul_assoc]
  refine (h.inj b 0 ?_).trans (mul_zero π)
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (a2.symm.trans this)
  rwa [map_mul, show exists_positive_trace_ratio b = minpoly_eq_of_monic_irreducible ℝ b from rfl, map_rational_matrix_scalar_extension, map_zero, ← mul_zero (e.map (algebraMap ℝ ℂ)), ← map_zero (minpoly_eq_of_monic_irreducible ℂ)] at this

theorem IsScaledOrthogonalProjection.is_algebraic_of_mem_adjoin_1 (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (el : orthogonal_splitting_polynomial_estimate) (h : IsScaledOrthogonalProjection e π) {δ δ' : transform_compatible D.n ℚ} {y x} {η : transform_compatible D.n ℂ} (a : HasComplexityBound D δ y x) (a' : rational_transform_condition_1 D δ')
    (b : N.ProductFieldAutomorphism D η) (c : η * e.map ofReal = e.map ofReal * η) (d : (e * exists_positive_trace_ratio δ').map ofReal * η = η * (e * exists_positive_trace_ratio δ).map ofReal) :
    ∃ x', SubspaceDivisorData π δ x (π * δ') x' := by
  have tot_100 : ind_102 (e.map (algebraMap ℝ ℂ)) := (MatrixIdeal_1.conjugate_commutation_criterion real_matrix_estimate_1 h.contract_wedge).map (algebraMap ℝ ℂ)
  have g1 := exists_generic_point_of_prime f670928 real_matrix_estimate_1 el h.contract_wedge ℂ a.1
  have g2 := exists_generic_point_of_prime f670928 real_matrix_estimate_1 el h.contract_wedge ℂ a'
  have f : ∀ g, (e * exists_positive_trace_ratio g).map ofReal = e.map (algebraMap ℝ ℂ) * minpoly_eq_of_monic_irreducible ℂ g := fun g => by
    rw [← map_rational_matrix_scalar_extension (F := ℝ)]; exact map_mul (algebraMap ℝ ℂ).mapMatrix _ _
  rw [f, f] at d
  have k := SubspaceDivisorData.conj (x := x) tot_100 b c (by rw [mul_assoc, g1]) (by rw [mul_assoc, g2]) d (SubspaceDivisorData.self tot_100 g1.symm)
  have e1 := h.complex_minpoly_factorization
  have e2 : minpoly_eq_of_monic_irreducible ℂ π * e.map (algebraMap ℝ ℂ) = e.map (algebraMap ℝ ℂ) := ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← sym (p := minpoly_eq_of_monic_irreducible ℂ π) (h.ce.map (algebraMap ℚ ℂ)), mul_assoc, ← sym tot_100, ← mul_assoc, ← transpose_mul, e1])
  have hi := h.inj
  generalize e.map (algebraMap ℝ ℂ) = p at *
  generalize η *ᵥ _ = z at k
  have q : ∀ P, p * aeval (p * minpoly_eq_of_monic_irreducible ℂ δ') P = p * minpoly_eq_of_monic_irreducible ℂ (aeval (π * δ') P) := fun P => by
    have := semiconj_scaled_aeval (η := 1) (r := p * minpoly_eq_of_monic_irreducible ℂ δ') (r' := minpoly_eq_of_monic_irreducible ℂ (π * δ')) (by simp) tot_100.id (by rw [mul_assoc, g2]) (by
      rw [map_mul, mul_assoc, g2, ← mul_assoc, ← mul_assoc, e1, e2]) (by
      rw [one_mul, mul_one, map_mul, ← mul_assoc, ← mul_assoc, tot_100.id, e1]) P
    rwa [one_mul, mul_one, aeval_algHom_apply] at this
  obtain ⟨P₀, h0⟩ := lift_zero_blocks a
  obtain ⟨m, m1, dot_product_singleton_words⟩ : ∃ m, π * m = m ∧ p * minpoly_eq_of_monic_irreducible ℂ m = p * ad D.L ℂ z :=
    ⟨π * aeval (π * δ') P₀, by rw [← mul_assoc, h.ce.id], by rw [map_mul, ← mul_assoc, e1, ← q, (k P₀).2 h0]⟩
  obtain ⟨x', rfl⟩ := exists_ad_eq_of_derivation D.mem (δ := m) fun v => by
    have := hi (ad D.L ℚ (m *ᵥ v)) (m * ad D.L ℚ v - ad D.L ℚ v * m) (by
      rw [map_sub, map_mul, map_mul, adjoint_base_change, adjoint_base_change, ← map_matrix_mul_vec_1, tot_100.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc,
        tot_100.adjoint_commutator_estimate (lie_submodule_of_normalizer_reduction _), mul_assoc _ p, show (algebraMap ℚ ℂ).mapMatrix m = minpoly_eq_of_monic_irreducible ℂ m from rfl, dot_product_singleton_words, tot_100.l, ad_mul_vec_eq_commutator])
    rwa [h.ce.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc, h.ce.adjoint_commutator_estimate (lie_submodule_of_normalizer_reduction _), mul_assoc _ π, m1] at this
  refine ⟨x', fun P => ⟨fun u => hi _ _ ?_, fun u => hi _ _ (by rw [dot_product_singleton_words, (k P).2 u, q])⟩⟩
  have := semiconj_scaled_aeval (η := 1) (r := ad D.L ℂ z) (r' := minpoly_eq_of_monic_irreducible ℂ (ad D.L ℚ x')) (by simp) tot_100.id (tot_100.adjoint_commutator_estimate (lie_submodule_of_normalizer_reduction _)) (by
    rw [adjoint_base_change]; exact tot_100.adjoint_commutator_estimate (lie_submodule_of_normalizer_reduction _)) (by rw [one_mul, mul_one, dot_product_singleton_words]) P
  rwa [one_mul, mul_one, aeval_algHom_apply, ← (k P).1 u] at this
theorem minpoly_relation_base_change (K : Type) [CommRing K] [Algebra ℚ K] {α r x x'} (h : SubspaceDivisorData π α x r x') :
    SubspaceDivisorData (minpoly_eq_of_monic_irreducible K π) α x (minpoly_eq_of_monic_irreducible K r) (algebraMap ℚ K ∘ x') := fun P =>
  ⟨fun u => by rw [← adjoint_base_change, aeval_algHom_apply, ← map_mul, ← (h P).1 u], fun u => by
    rw [← adjoint_base_change, aeval_algHom_apply, ← map_mul, ← map_mul, (h P).2 u]⟩

end finite_scale_index.analytic_matrix_data.ResidueMatrices
