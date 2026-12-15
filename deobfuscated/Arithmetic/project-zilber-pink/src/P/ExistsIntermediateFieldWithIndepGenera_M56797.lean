import P.ExistsUniformValuationBoundOfIsAlgebra_M47577
import P.ExistsIntegralTupleNonvanishing_M09199
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.X
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations NumberField
open integral_matrix_polynomial_bound (WeightedPullbackData Eqv pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)
open InvariantOrthogonalityConditions (NumberFieldGenerationBounds parabolic_lie_automorphism_map)
variable {r m : ℕ} (K : BoundedLieFiltration) [FiniteDimensional ℚ K]

theorem exists_residue_specialization (p : r.Prime) (z : 0 < m) : ∃ (F : Type) (_ : Finite F) (c : ℂ → F), ∀ x ∈ K, ∀ y ∈ K, x ∈ NumberFieldGenerationBounds ℂ r → y ∈ NumberFieldGenerationBounds ℂ r → c x = c y →
    (x - y) / m ∈ NumberFieldGenerationBounds ℂ r := by
  haveI : NumberField K := {}
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  choose! t h using fun x (a : x ∈ K ∧ x ∈ NumberFieldGenerationBounds ℂ r) => show ∃ t : 𝓞 K, (x - (t : K)) / m ∈ NumberFieldGenerationBounds ℂ r by
    obtain ⟨a, k, b⟩ := a
    obtain ⟨e, s, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' r p.one_lt.ne'
    obtain ⟨u, v, w⟩ := (Nat.isCoprime_iff_coprime.2 (p.coprime_iff_not_dvd.2 q)).pow_left (m := k)
    refine ⟨⟨⟨_, mul_mem (intCast_mem K u) (mul_mem (pow_mem (natCast_mem K r) k) a)⟩, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom)
      Subtype.val_injective).1 ((isIntegral_intCast u).mul b)⟩, k + e, ?_⟩
    convert (isIntegral_intCast v).mul b using 1
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [← mul_div_assoc, div_eq_iff m0]
    change _ * (x - u * (r ^ k * x)) = _
    simp at w ⊢
    linear_combination -r ^ (k + e) * x * w
  refine ⟨_, Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(m : 𝓞 K)}) (by simp [z.ne']), fun x => Ideal.Quotient.mk _ (t x),
    fun x a y b a' b' e => ?_⟩
  obtain ⟨s, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have e := congrArg (fun t : 𝓞 K => ((t : K) : ℂ)) e
  convert add_mem (sub_mem (h x ⟨a, a'⟩) (h y ⟨b, b'⟩)) (show ((s : K) : ℂ) ∈ NumberFieldGenerationBounds ℂ r from ⟨0, by
    simpa using map_isIntegral_int K.val s.isIntegral_coe⟩) using 1
  simp at e
  field_simp; linear_combination e
theorem exists_intermediate_field_with_indep_generators : ∃ τ : (K →ₐ[ℚ] ℂ) → ℂ →+* ℂ, ∀ x ∈ K, (∀ ι, τ ι x = x) → ∃ q, Rat.castHom ℂ q = x := by
  haveI : NumberField K := {}
  choose τ h using fun ι : K →ₐ[ℚ] ℂ => SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem SiegelGeometry.F.siegel_zilber_pink_height_bound_1 K.toSubfield (SiegelGeometry.ArithmeticMatrixTheory.countable_algebraic_subfield _ fun _ => SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 K) ι.toRingHom
  refine ⟨fun ι => τ ι, fun x a e => ⟨Algebra.trace ℚ K ⟨x, a⟩ / Fintype.card (K →ₐ[ℚ] ℂ), ?_⟩⟩
  rw [map_div₀, show Rat.castHom ℂ _ = _ from trace_eq_sum_embeddings ℂ, Finset.sum_congr rfl fun ι _ => show ι ⟨x, a⟩ = x from (h ι ⟨x, a⟩).symm.trans (e ι)]
  simp [Module.finrank_pos.ne']

theorem ext (transformed_chart_value : analytic_regularity_1) (matrix_transform_bound_mono_1 : intermediate_field_valuation_bounds_1) (partial_derivative_relations : repeated_block_matrix) : intermediate_field_matrix_condition_4 := by
  intro D c 𝔱 U D₁ h_arg_2064 φ z r M f p q M0
  obtain ⟨K, d, _, d0, h⟩ := complexified_witness_commutes f transformed_chart_value matrix_transform_bound_mono_1 p q
  choose! g g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial using h
  obtain ⟨F, _, cl, hc⟩ := exists_residue_specialization K p (mul_pos M0 (mul_pos d0 d0))
  obtain ⟨τ, hτ⟩ := exists_intermediate_field_with_indep_generators K
  obtain ⟨-, -, e, -, he⟩ := partial_derivative_relations D c 𝔱 f.one.2.1
  have i := fun α a => (exists_centralizer_in_adjoin (g1 α a)).2.1
  have st := ad_mem_of_subspace_bound (W := exists_uniform_bound_of_small_sq_integral U) fun v a x b => Submodule.subset_span ⟨_, f.one.2.2.1.1.2.1 x b v a, rfl⟩
  have mul_le_small_rpow := ad_mem_of_subspace_bound (W := exists_uniform_bound_of_small_sq_integral U) fun v a x b => Submodule.subset_span ⟨_, (ad_mul_vec_eq_neg_swap x v).symm ▸ neg_mem (f.one.2.2.2.1 v a x b), rfl⟩
  have exists_congruent_lift_of_small_coordinates := fun ι α a => generic_point_map_mk (g1 α a) (τ ι) fun x m => by
    obtain ⟨x, rfl⟩ := mem_adjoin_iff_exists_preimage f ▸ m
    exact mem_adjoin_iff_exists_preimage f ▸ ⟨τ ι ∘ x, .trans (by simp [Function.comp_def]) (aeval_preserves_congruence (τ ι) (φ.map Int.cast) x)⟩
  let cs := fun α => (fun ι => (g α)⁻¹ * (g α).map (τ ι), fun i j => cl (d * g α i j))
  have fin : (cs '' {α | bounded_hypersurface_transform D₁ r 3 α}).Finite := ((Set.Finite.pi' fun _ => eventually_eigenspace_eq_bot (L := D.L) (W := finite_scale_index.exists_uniform_bound_of_small_sq_integral U) e).prod Set.finite_univ).subset (by
    rintro _ ⟨α, a, rfl⟩
    refine ⟨fun ι => ?_, trivial⟩
    have m := mul_mem (exists_centralizer_in_adjoin (g1 α a)).2.2.1 (exists_congruent_lift_of_small_coordinates ι α a)
    have u : (g α)⁻¹ * (g α).map (τ ι) * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) := by
      have := congrArg (·.map (τ ι)) (g2 α a)
      simp only [Matrix.map_mul, map_map, Function.comp_def, map_intCast, map_ratCast] at this
      rw [Matrix.mul_assoc, this, ← g2 α a, nonsing_inv_mul_cancel_left _ _ (i α a)]
    dsimp only [cs]
    generalize (g α)⁻¹ * (g α).map (τ ι) = w at m u
    have u' : ∀ x ∈ finite_scale_index.exists_uniform_bound_of_small_sq_integral U, w *ᵥ x = x := fun x m => by
      obtain ⟨x, rfl⟩ := mem_adjoin_iff_exists_preimage f ▸ m
      exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) u)
    refine ⟨m, u', fun j => (he j).2 w (exists_centralizer_in_adjoin m).1 fun y k => ?_⟩
    obtain ⟨v, b⟩ := mem_adjoin_iff_exists_preimage f ▸ sub_mem_of_ad_mem m st y (mul_le_small_rpow y k)
    rw [← sub_eq_zero, ← b, eq_zero_of_ad_eq_zero D₁.mem (x := v) (mulVec_injective (funext fun x => eq_zero_of_mulVec_eq_zero
      (M := (Int.castRingHom ℂ).mapMatrix (φᴴ * φ)) (fun o => ?_) ?_ |>.trans (zero_mulVec x).symm)), map_zero]
    · obtain ⟨v, v0, o⟩ := exists_mulVec_eq_zero_iff.2 (Int.cast_eq_zero.1 ((RingHom.map_det _ _).trans o))
      exact v0 (f.affine_lie_morphism_of_torsion_fixed.2.1 (((conjTranspose_mul_self_mulVec_eq_zero φ v).1 o).trans (mulVec_zero _).symm))
    have k' : φ.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ finite_scale_index.exists_uniform_bound_of_small_sq_integral U := mem_adjoin_iff_exists_preimage f ▸ ⟨x, rfl⟩
    have := (exists_centralizer_in_adjoin m).1.exists_integral_commutator_expansion y (φ.map Int.cast *ᵥ x)
    rw [u' _ k', u' _ ((ad_mul_vec_eq_neg_swap y _).symm ▸ neg_mem (mul_le_small_rpow y k _ k')), eq_comm, ← sub_eq_zero, ← sub_mulVec, ← ad_sub_1, ← b, mulVec_mulVec,
      mulVecLin_apply, ← exists_simple_lie_retract f, ← mulVec_mulVec] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← mulVec_mulVec, Int.coe_castRingHom, this, mulVec_zero])
  have key : ∀ s t, bounded_hypersurface_transform D₁ r 3 s → bounded_hypersurface_transform D₁ r 3 t → cs s = cs t → ∃ α : transform_compatible D.n ℚ, α.map (Rat.castHom ℂ) = g s * (g t)⁻¹ ∧
      g s * (g t)⁻¹ ∈ InvariantOrthogonalityConditions.Adj_101 D.L ℂ (D.exists_common_valuation_denominator U) r M ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s ∧
      (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ β, α * β = 1 → D.Hom D α := fun s t a b u => by
    obtain ⟨u, u'⟩ := Prod.ext_iff.1 u
    have m := mul_mem (g1 s a) (exists_centralizer_in_adjoin (g1 t b)).2.2.1
    choose α hα using fun x y => hτ _ (show (g s * (g t)⁻¹) x y ∈ K by simpa using mul_mem (lift_compatibility_of_intertwining s a).1 (lift_compatibility_of_intertwining t b).2 x y) fun ι => zpow_mul_mem_padic_int_iff
      (show (g s * (g t)⁻¹).map (τ ι) = _ from ((isUnit_iff_isUnit_det _).2 (exists_centralizer_in_adjoin (exists_congruent_lift_of_small_coordinates ι t b)).2.1).mul_right_cancel (by
        rw [← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (i t b), mul_assoc, ← show _ * _ = (g t)⁻¹ * _ from congrFun u ι,
          mul_nonsing_inv_cancel_left _ _ (i s a)])) x y
    replace hα : (of α).map (Rat.castHom ℂ) = _ := Matrix.ext hα
    generalize of α = α at hα
    have w : α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s := map_injective (Rat.castHom ℂ).injective (by
      simp only [Matrix.map_mul, hα, map_map, Function.comp_def, map_intCast]
      erw [Matrix.mul_assoc, ← g2 t b, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (i t b), g2 s a]; rfl)
    have k := fun α a x y => mul_mem (natCast_mem K d) (show g α x y ∈ K by simpa using (lift_compatibility_of_intertwining α a).1 x y)
    refine ⟨α, hα, ⟨(exists_centralizer_in_adjoin m).1, fun x n => fixes_vectors_of_stabilizer m _ (Submodule.subset_span ⟨x, n, complex_coordinates_of_rat x⟩), _, ?_, matrix_mul_entry_mem_1 (A := ((M * (d * d) : ℕ) : ℂ)⁻¹ •
      (d : ℂ) • (g s - g t)) (fun x y => ?_) (level_subgroup_of_matrix_and_polynomial t b).2⟩, w, fun x n => ?_, fun β o => ?_⟩
    · rw [smul_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, show (_ * _ : ℂ) = 1 by
        have := Nat.cast_ne_zero (R := ℂ).2 M0.ne'; have := Nat.cast_ne_zero (R := ℂ).2 d0.ne'; push_cast; field_simp, one_smul, sub_mul,
        mul_nonsing_inv _ (i t b), add_sub_cancel]
    · convert hc _ (k s a x y) _ (k t b x y) ((level_subgroup_of_matrix_and_polynomial s a).1 x y) ((level_subgroup_of_matrix_and_polynomial t b).1 x y) (congrFun₂ u' x y) using 1
      simp [div_eq_inv_mul, mul_sub]
    · obtain ⟨π, o⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := mul_vec_mem_invariant_space m st _ (Submodule.subset_span ⟨x, n, complex_coordinates_of_rat x⟩)
      rw [← hα, aeval_preserves_congruence] at this
      convert mem_cell_iff_scaled_bounds.1 this π using 1
      exact funext fun j => (LinearMap.congr_fun o _).symm
    have hm := fib_100.ProjectivePolynomials.map_ad_intertwining _ (hα ▸ (exists_centralizer_in_adjoin m).1)
    have y : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
    refine ⟨hm, fun _ => analytic_matrix_data.MatrixNorms.completion_limit_of_lie_relations (parabolic_lie_automorphism_map (Rat.castHom ℝ) hm) ((matrix_transform_mul_1 α β).symm.trans ((congrArg exists_positive_trace_ratio o).trans trace_ratio_one))
      (f.affine_lie_morphism_of_torsion_fixed.1.mem _ (b.1.choose_spec.2.1.2 _ y)) (Set.mem_of_eq_of_mem ?_ (f.affine_lie_morphism_of_torsion_fixed.1.mem _ (a.1.choose_spec.2.1.2 _ y)))⟩
    have : block_mem_lie_algebra_iff (exists_positive_trace_ratio α *ᵥ z) = block_mem_lie_algebra_iff z := (complexify_mul_vec_1 _ _).trans ((congrArg (· *ᵥ block_mem_lie_algebra_iff z) ((Matrix.ext fun _ _ => Complex.ofReal_ratCast _).trans hα)).trans
      (sub_eq_zero.1 (sub_mem_of_ad_mem (W' := ⊥) m (by simp) _ fun x n => by
        obtain ⟨x, rfl⟩ := mem_adjoin_iff_exists_preimage f ▸ n
        have := congrArg (·.map Complex.ofRealHom) f.affine_lie_morphism_of_torsion_fixed.1.exists_common_valuation_denominator.1
        simp only [Matrix.map_mul, exists_positive_trace_ratio, map_map, Function.comp_def, map_intCast, Rat.cast_intCast, Matrix.map_zero _ (map_zero _)] at this
        erw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ad_complexification, this, zero_mulVec, neg_zero]; rfl)))
    change exists_positive_trace_ratio α *ᵥ (_ *ᵥ exists_positive_trace_ratio t *ᵥ _ + z) = _ *ᵥ exists_positive_trace_ratio s *ᵥ _ + z
    rw [mulVec_add, show exists_positive_trace_ratio α *ᵥ z = z from funext fun j => Complex.ofReal_injective (congrFun this j), mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← matrix_transform_mul_1, ← matrix_transform_mul_1, ← matrix_transform_mul_1, w]
  refine ⟨_, fin.image (Function.invFunOn cs {α | bounded_hypersurface_transform D₁ r 3 α}), fun s a => ⟨_, ⟨_, ⟨s, a, rfl⟩, rfl⟩, ?_⟩⟩
  obtain ⟨b, u⟩ := Function.invFunOn_pos (f := cs) (s := {α | bounded_hypersurface_transform D₁ r 3 α}) ⟨s, a, rfl⟩
  obtain ⟨α, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := key _ _ a b u.symm
  obtain ⟨β, evr_100, blm_100, -, -, auxiliary_height_bound⟩ := key _ _ b a u
  have exists_uniform_adjoint_residual_bound : α * β = 1 := map_injective (Rat.castHom ℂ).injective (by
    simp only [Matrix.map_mul, a1, evr_100, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (i _ b), mul_nonsing_inv _ (i _ a)])
  have translation_operator := mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound
  obtain ⟨-, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := InvariantOrthogonalityConditions.eventually_exists_integral_scaled_difference M0 (a1 ▸ a2)
  obtain ⟨j, ⟨A, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩, -, -, analytic_complexity_bound⟩ := (curve_point_vanishing_of_fiber_hypotheses.and (InvariantOrthogonalityConditions.eventually_exists_integral_scaled_difference M0 (evr_100 ▸ blm_100)).2.2).exists
  exact ⟨b, α, ⟨⟨⟨j, pow_pos p.pos j, iterate_two_pow_le_ack _ exists_uniform_adjoint_residual_bound, β, auxiliary_height_bound _ translation_operator, translation_operator, exists_uniform_adjoint_residual_bound, fun x y => ⟨integer_ring_criterion_of_saturation x y, analytic_complexity_bound y x⟩⟩, j, A, curve_point_vanishing_of_fiber_hypotheses⟩, le_one_sub_inv_mul, c2⟩, a3⟩

end finite_scale_index.ValuationLinearAlgebra.X
