import P.DefinableFormulaBlockMatrixData_M99086
import P.ExistsUniformValuationBoundOfIsAlgebra_M37634

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.PolynomialSpan_3
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.L finite_scale_index.PadicLieComparison.Q Filter Topology
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open Lie (ProductFieldAutomorphism)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {q c : transform_compatible s.s.N ℂ} {x y : complex_coordinate_condition D.n ℝ} {Z a z : complex_coordinate_condition s.s.N ℂ} {Λ : growth_subalgebra.IntegralLieBracketBasis s.l}
  {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ} {N M : ℕ} {θ : transform_compatible D.n ℚ} {K : IntermediateField ℚ ℂ} {g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N} {ξ : g.R →+* ℂ}
open W (BoundedAlgebraicInteger)
open analytic_slice_decomposition (algebra_bound_mono quadratic_add_rat_smul matrix_product_eq_neg_reverse tangent_size_of_bounded_integer)

theorem linear_combination_kernel_trivial (ch : finite_scale_index.N.analytic_matrix_condition_17) (p : ZeroFreePolydisc s E 0 y) (e : E *ᵥ block_mem_lie_algebra_iff y = annihilate_creation_prod_of_vanish s)
    (h : ∀ Z, wit_100 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) : a = 0 := by
  have G := g_of_lefschetz_and_symmetric_operators s
  have h : ∀ Z, wit_100 s.H s.μ ⊤ Z → lie_coordinate_transform s.H s.μ ℂ *ᵥ ex s.H Z *ᵥ a = 0 := fun Z l => funext fun i => by
    rw [lie_coordinate_transform, mulVec_diagonal]; split_ifs with b <;> simp [h Z l i, *]
  have lo : ∀ v, wit_100 s.H s.μ ⊤ (lie_coordinate_transform s.H s.μ ℂ *ᵥ v) := fun v => polynomial_subspace_of_fixed_transform (by rw [mulVec_mulVec, int_102]) fun _ _ => trivial
  have pm : ∀ v : complex_coordinate_condition s.s.N ℂ, valuation_tuple_equivalent s.H {w | w ⬝ᵥ s.μ ≤ -1} v → lie_coordinate_transform s.H s.μ ℂ *ᵥ v = v := fun v b => lie_transform_fixes (Λ := ⊤) fun i e =>
    ⟨le_antisymm (b i e) (abs_le.1 (G.w i)).1, trivial⟩
  have du : ∀ u, (∀ Z, wit_100 s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ u = 0) → ad s.H.L ℂ u * lie_coordinate_transform s.H s.μ ℂ = 0 ∧
      lie_coordinate_transform s.H (-s.μ) ℂ * ad s.H.L ℂ u = 0 := fun u b => by
    have c : ad s.H.L ℂ u * lie_coordinate_transform s.H s.μ ℂ = 0 := Matrix.ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap, b _ (lo _), neg_zero, zero_mulVec]
    exact ⟨c, transpose_eq_zero.1 (((isUnit_iff_isUnit_det _).2 G.k).mul_left_eq_zero.1 (by
      rw [transpose_mul, mul_assoc, lie_transform_transpose_intertwines, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, mul_assoc, c, mul_zero, neg_zero]))⟩
  have iterated_directional_deriv : canonical_transform s.H s.μ ℂ = lie_coordinate_transform s.H (-s.μ) ℂ - lie_coordinate_transform s.H s.μ ℂ := by
    rw [canonical_transform, lie_coordinate_transform, lie_coordinate_transform, diagonal_sub]
    refine congrArg _ (funext fun i => ?_)
    have := abs_le.1 (G.w i)
    rcases (by omega : s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1) with b | b | b <;> simp [b]
  have h0 := h 0 fun _ b => (b rfl).elim
  rw [exists_separating_vanishing_polynomial, one_mulVec] at h0
  have h1 : ∀ Z, wit_100 s.H s.μ ⊤ Z → lie_coordinate_transform s.H s.μ ℂ *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 ∧ ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => by
    have b := h Z l
    have b' := h _ (polynomial_subspace_neg l)
    rw [← pm _ ((PairedRepresentationBounds.lo l).aeval_preserves_congruence ((PairedRepresentationBounds.lo l).aeval_preserves_congruence (T := {w | w ⬝ᵥ s.μ ≤ 1}) (U := {w | w ⬝ᵥ s.μ ≤ 0}) (x := a) (fun i _ => (abs_le.1 (G.w i)).2)
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 1) => (add_dotProduct u v s.μ).trans_le (by omega))
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 0) => (add_dotProduct u v s.μ).trans_le (by omega))]
    simp only [ex, ad_neg_2, neg_sq, add_mulVec, mulVec_add, one_mulVec, h0, neg_mulVec, mulVec_neg, smul_mulVec, mulVec_smul,
      Ring.inverse_eq_inv'] at b b'
    rw [pow_two, ← mulVec_mulVec] at b b'
    exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • (b - b'), by linear_combination (norm := module) b + b'⟩
  have h2 : ∀ Z', wit_100 s.H s.μ ⊤ Z' → ∀ Z, wit_100 s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z' *ᵥ a = 0 := fun Z' l' Z l => by
    have b := (h1 _ (low_add l l')).2
    rw [ad_add_3, add_mulVec, add_mulVec, mulVec_add, mulVec_add, (h1 Z l).2, (h1 Z' l').2, L.exists_section_derivative_matrix Z' Z, G.norm_bound_operator_action l' l, ad_zero_2, zero_mulVec] at b
    linear_combination (norm := module) (2 : ℂ)⁻¹ • b
  have h3 : lie_coordinate_transform s.H (-s.μ) ℂ *ᵥ a = 0 := G.coordinate_eq_zero_of_single_mem_span fun v => by
    obtain ⟨b, b'⟩ := du _ (h2 _ (lo v))
    have := dot_killing_mul_vec_eq_trace_2 (L := s.H.L) (ad s.H.L ℂ (lie_coordinate_transform s.H s.μ ℂ *ᵥ v) *ᵥ a) G.h
    rw [G.adjoint_eq_canonical_transform, iterated_directional_deriv, mul_sub, b, sub_zero, trace_mul_comm, b', trace_zero, ad_mul_vec_eq_neg_swap, neg_dotProduct, ad_skew_adjoint, neg_neg, ad_mul_vec_eq_neg_swap, G.adjoint_eq_canonical_transform, iterated_directional_deriv,
      sub_mulVec, h0, sub_zero, mulVec_neg, dotProduct_neg, neg_eq_zero, scaled_pairing_comm, mulVec_mulVec, ← lie_transform_transpose_intertwines, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, int_102] at this
    rwa [scaled_pairing_comm]
  have a0 : valuation_tuple_equivalent s.H {w | w ⬝ᵥ s.μ = 0} a := fun i b => by
    have := congrFun (show canonical_transform s.H s.μ ℂ *ᵥ a = 0 by rw [iterated_directional_deriv, sub_mulVec, h0, h3, sub_zero]) i
    simpa [canonical_transform, mulVec_diagonal, b] using this
  have h4 : ∀ Z, wit_100 s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => (pm _ ((PairedRepresentationBounds.lo l).aeval_preserves_congruence a0
    fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ = 0) => (add_dotProduct u v s.μ).trans_le (by omega))).symm.trans (h1 Z l).1
  obtain ⟨S, u⟩ := (zero_free_polydisc_zero_iff.1 p).2.1
  refine (u.eval_sum_smul_basis a).symm.trans ((u.ker _).2 fun x m => ?_)
  obtain ⟨l, b⟩ := exists_chart_for_parameter_fiber ch p e m
  generalize E *ᵥ D.co y x = Z at l b
  have b := polynomial_subspace_of_fixed_transform (Λ := ⊤) (exists_alg_hom_of_relations.1 (zero_free_polydisc_zero_iff.1 (zero_free_translate_iff.2 b)).2.2) fun _ _ => trivial
  have b : ad s.H.L ℂ a *ᵥ (annihilate_creation_prod_of_vanish s - (ex s.H (-Z) * E) *ᵥ block_mem_lie_algebra_iff x) = 0 := by
    rw [← lie_transform_fixes (μ := -s.μ) (Λ := ⊤) fun i e => ⟨a0.ad.aeval_preserves_congruence (U := {w | w ⬝ᵥ (-s.μ) = -1}) (T := {w | w ⬝ᵥ (-s.μ) = -1}) (fun i e => (b i e).1)
      (fun u (b : _ = _) v (c : _ = _) => show _ = _ by rw [add_dotProduct, c, dotProduct_neg, b]; rfl) i e, trivial⟩, mulVec_mulVec,
      (du a h4).2, zero_mulVec]
  rw [mulVec_sub, annihilate_creation_prod_of_vanish, mulVec_smul, ad_mul_vec_eq_neg_swap, G.adjoint_eq_canonical_transform, iterated_directional_deriv, sub_mulVec, h0, h3, sub_zero, neg_zero, smul_zero, zero_sub, neg_eq_zero,
    ← mulVec_mulVec, ← show ex s.H (-Z) *ᵥ a = a by simp [ex, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h4 _ (polynomial_subspace_neg l)],
    ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (G.extension_condition_of_polynomial_subspace (polynomial_subspace_neg l)).1.2, (mulVec_injective_of_isUnit (G.extension_condition_of_polynomial_subspace (polynomial_subspace_neg l)).1.1).eq_iff' (mulVec_zero _)] at b
  rw [IsHypersurfacePresentation.complex_structure_intertwine, u.as, ad_mul_vec_eq_neg_swap, b, neg_zero, mulVec_zero]
theorem analytic_condition_of_zero_free_polydisc (p : ZeroFreePolydisc s E 0 y) : root_lattice_data s ⊤ 0 y ⊤ E := by
  have z : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (0 : complex_coordinate_condition D.n ℤ) = 0 := funext fun _ => Int.cast_zero
  obtain ⟨S, u⟩ := (zero_free_polydisc_zero_iff.1 p).2.1
  refine ⟨⟨⟨p.1, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩, trivial, fun _ _ => by rw [z, ad_zero_2, zero_mulVec], fun a _ h b _ => h b trivial, 0,
    trivial, fun _ _ => trivial⟩, p, Set.ext fun v => ⟨fun _ _ _ => trivial, fun _ => ⟨_, ⟨by
      rw [show (fun i => ((0 : complex_coordinate_condition D.n ℤ) i : ℂ)) = 0 from funext fun _ => Int.cast_zero, ad_zero_2, zero_mulVec], fun x _ => ?_⟩, u.eval_sum_smul_basis v⟩⟩⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ _)]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, L.mem_derivation_residue_set_top, funext fun j => by
    simp only [block_mem_lie_algebra_iff, Pi.single_apply]; split_ifs <;> simp⟩)
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
theorem le_pow_of_le_pow_of_le (u : a ≤ X ^ i) (l : i ≤ j) : a ≤ X ^ j := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem zero_free_polydisc_add (u : a ≤ X ^ i) (v : b ≤ X ^ j) : a + b ≤ X ^ (i + j + 1) := by
  have := le_pow_of_le_pow_of_le h u (Nat.le_add_right i j)
  have := le_pow_of_le_pow_of_le h v (Nat.le_add_left j i)
  rw [pow_succ]; nlinarith [pow_pos (show 0 < X by linarith) (i + j)]
omit h in
theorem pow_le_pow_mul_1 (a0 : 0 ≤ a) (u : a ≤ X ^ i) : a ^ j ≤ X ^ (i * j) := pow_mul X i j ▸ pow_le_pow_left₀ a0 u j
end
theorem exists_exponential_counting_parameters (c₁ c₂ c₃ : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => le_pow_of_le_pow_of_le h (pow_le_pow_mul_1 (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (zero_free_polydisc_add h (u.trans_eq (pow_one X).symm) (zero_free_polydisc_add h (zero_free_polydisc_add h (v.trans_eq (pow_one X).symm) w) (pow_le_pow_mul_1 (by positivity)
      (zero_free_polydisc_add h (zero_free_polydisc_add h (v.trans_eq (pow_one X).symm) (zero_free_polydisc_add h (zero_free_polydisc_add h (pow_le_pow_mul_1 n.cast_nonneg w) (pow_le_pow_mul_1 n.cast_nonneg w)) (pow_le_pow_mul_1 n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem exists_quartic_duplication_matrix {S : DerivationEmbeddingInvariance} (analytic_bound_of_arithmetic_data : indexed_polynomial_row.number_field_absolute_value_condition_17 S) (successor_field_condition : indexed_polynomial_row.prime_map_matrix_norm_bound) (transform_polynomial_pair : local_bounded_lie_filtration_condition) (embed_doubled_index : tripotent_decomposition_of_adjoint_approximation) (fl : intermediate_field_descent_condition_1) (augmented_inverse_family : polynomial_extension_condition) (cr : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D)
    (g : integral_matrix_polynomial_bound.IntegerRingDomain (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : ∃ c₂ : ℕ, ∀ ξ y (E : DifferentialGeneratingSystem s D) k η U t Λ
    (q c : transform_compatible s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.power_series_evaluation_condition ξ y E → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → root_lattice_data s U t y Λ (q * E) → D.subalgebra_compatibility U B → ProductFieldAutomorphism s.H.L q → RingBifiltration s.H s.μ q →
    WeightedPullbackData D D n θ → trdeg_of_independent_coordinate_polynomials θ y = y → E * intermediate_field_of_polynomial_hypotheses θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : complex_coordinate_condition s.s.N (MvPowerSeries (Fin (det_linear_evaluations_eq_det_mul_det s Λ)) ℂ), wit_100 s.H s.μ ⊤ W ∧ wit_100 s.H s.μ ⊤ W' ∧ wit_100 s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      RingBifiltration s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ RingBifiltration s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size (X ^ c₂) ((W i).coeff ν) ∧ tangent_size (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, analytic_bound_of_arithmetic_data⟩ := analytic_bound_of_arithmetic_data D cr
  obtain ⟨c₂, successor_field_condition⟩ := successor_field_condition D cr
  obtain ⟨c₄, c0, nu⟩ := exists_exponential_counting_parameters c₁ c₂ c₃
  choose ce embed_doubled_index using fun d => embed_doubled_index d 3
  choose exists_alg_equiv_of_fixed_values augmented_inverse_family using fun d => augmented_inverse_family D _ s K N g d 3 fd
  refine ⟨∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * exists_alg_equiv_of_fixed_values d,
    fun ξ y E k η U t Λ q c B n θ X on hi ho A de bracket_quadratic_form_le definable_formula_exists_arrays hk f e x1 deformed_anticommutator cubic_parameter_bound => ?_⟩
  obtain ⟨I, ψ, ψ', W, W', Z, m, m', hI, l, inj, f1, f2, hR⟩ := fl D _ s K N g ξ y E Λ q c n θ on bracket_quadratic_form_le definable_formula_exists_arrays hk f e
  obtain ⟨tez_100, twm_100, -⟩ := transform_polynomial_pair D s U t y Λ _ A
  obtain ⟨n0, hf⟩ := theta_coordinates_eq_ratios on
  have eta_pos := ho.1
  have com_109 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have log_product_ratio_le_matrix_bound : 2 ≤ X := by linarith
  have exists_minor_with_bounded_coordinates_1 : X ≤ X ^ c₄ := le_self_pow₀ (by linarith) c0.ne'
  have nu := nu X _ B n log_product_ratio_le_matrix_bound (add_nonneg com_109 eta_pos) x1 deformed_anticommutator cubic_parameter_bound
  have p := hk.1
  have analytic_bound_of_arithmetic_data := analytic_bound_of_arithmetic_data y k η U θ (B + n + (B + 3 * n ^ 2 + 2) ^ c₂) B n ((B + 3 * n ^ 2 + 2) ^ c₂) g.i g.i
  rw [← twm_100] at analytic_bound_of_arithmetic_data
  have key : ∀ o (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size ((X ^ c₄) ^ (ce (det_linear_evaluations_eq_det_mul_det s Λ) + 1)) ((Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f) o).coeff ν) := fun o ν d => by
    classical
    let J : Option (Fin (det_linear_evaluations_eq_det_mul_det s Λ)) → _ := (·.elim o fun i => .inl (I i))
    obtain ⟨P, P0, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties⟩ := analytic_bound_of_arithmetic_data (fun i => .X (J (finSuccEquiv _ i))) hi ho (lie_compatible_of_small_range A.1.1) de hk.2.1 ⟨p, (isUnit_det_of_right_inverse
      (mul_inv_eq_one_of_weighted_pullback hk)).ne_zero, let ⟨_, _, _, _, ⟨A, a⟩, B, b⟩ := weighted_pullback_self_iff.1 hk; ⟨A, B, a, b⟩⟩ (successor_field_condition y U B _ A.1.1 de A.1.2.2.2.2 (by positivity)
      (dvd_mul_right _ _)) le_rfl fun i => ⟨by rw [MvPolynomial.totalDegree_X]; omega, fun μ => by
        rw [MvPolynomial.coeff_X']; split_ifs <;> simp only [abs_one, abs_zero] <;> omega⟩
    have r := hR (.X (.inl g.i) * .X (.inr g.i) * P.rename fun i => J (finSuccEquiv _ i)) fun Z w l L => L.2.mono fun z h => by
      show MvPolynomial.eval _ _ = 0
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, mul_eq_zero, or_iff_not_imp_left]
      intro b
      have := finite_place_chordal_distance_properties _ (tez_100 ⟨_, polynomial_subspace_smul_1 l z, h⟩) (div_ne_zero_iff.1 (left_ne_zero_of_mul b)).1 (div_ne_zero_iff.1 (right_ne_zero_of_mul b)).1
      simp only [MvPolynomial.aeval_X] at this
      exact this
    have u : ∀ {ψ W}, FormalPointLift (d := det_linear_evaluations_eq_det_mul_det s Λ) s g ξ ψ W → ψ (g.f g.i) ≠ 0 := fun m e => by simpa [e, hf, n0] using m.pt.1 (g.f g.i)
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp, mul_eq_zero, u m, u m', false_or,
      MvPolynomial.aeval_rename] at r
    obtain ⟨a, a0, ha⟩ := ho.2
    refine algebra_bound_mono (embed_doubled_index _ _ (fun i => ξ (g.f (I i))) _ (P.rename (finSuccEquiv _)) (log_product_ratio_le_matrix_bound.trans exists_minor_with_bounded_coordinates_1) ((map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.injective _))).2 P0) (((Nat.cast_le.2 (P.totalDegree_rename_le _)).trans scaled_corrections_mem_valuation_subring).trans nu)
      (fun μ => ?_) (fun i => algebra_bound_mono ⟨_, mul_ne_zero a0 n0, (ha _).2, by
        rw [hf, mul_assoc, mul_div_cancel₀ _ n0]; exact (ha _).2⟩ (by linarith)) ?_ ν d) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (finSuccEquiv _).surjective μ
      rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]; exact finite_scale_index.W.IntegralLinearIndependence.mono (BinaryPolynomial_1 μ) nu
    · rw [MvPolynomial.aeval_rename, ← r]
      refine congrArg (MvPolynomial.aeval · P) (funext fun i => ?_)
      simp only [Function.comp]
      cases finSuccEquiv _ i
      exacts [rfl, (hI _).symm]
  have b : ((X ^ c₄) ^ (ce (det_linear_evaluations_eq_det_mul_det s Λ) + 1)) ^ exists_alg_equiv_of_fixed_values (det_linear_evaluations_eq_det_mul_det s Λ) ≤ X ^ ∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * exists_alg_equiv_of_fixed_values d := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := fun d => c₄ * (ce d + 1) * exists_alg_equiv_of_fixed_values d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans_eq (Nat.card_fin _)))))
  have augmented_inverse_family := fun ψ W => augmented_inverse_family (det_linear_evaluations_eq_det_mul_det s Λ) _ ξ ψ W ((log_product_ratio_le_matrix_bound.trans exists_minor_with_bounded_coordinates_1).trans (le_self_pow₀ (by linarith) (ce (det_linear_evaluations_eq_det_mul_det s Λ)).succ_ne_zero)) ((g.all ξ).1 ⟨y, E, on⟩)
  exact ⟨W, W', Z, m.low.1, m'.low.1, l, m.low.2, inj, f1, f2, fun i ν d => ⟨algebra_bound_mono (augmented_inverse_family _ _ m (fun j => key (.inl j)) i ν d) b,
    algebra_bound_mono (augmented_inverse_family _ _ m' (fun j => key (.inr j)) i ν d) b⟩⟩
theorem paired_splitting_comparison {A : Type} [CommRing A] (G : PairedRepresentationBounds s.H s.μ A) {k : transform_compatible s.s.N A} {Z Z' : complex_coordinate_condition s.s.N A} (a : valuation_transform_condition s.H ⊤ k) (l : wit_100 s.H s.μ ⊤ Z)
    (l' : wit_100 s.H s.μ ⊤ Z') (f : RingBifiltration s.H s.μ (ex s.H (-Z) * k)) (f' : RingBifiltration s.H s.μ (ex s.H (-Z') * k)) : Z = Z' := by
  have n : ∀ {Z : complex_coordinate_condition s.s.N A}, wit_100 s.H s.μ ⊤ Z → wit_100 s.H s.μ ⊤ (-Z) := fun l i e => l i (neg_ne_zero.1 e)
  have b : wit_100 s.H s.μ ⊤ (-Z + Z') := valuation_tuple_equivalent.add (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : growth_subalgebra.IntegralLieBracketBasis s.l)}) (n l) l'
  have := G.lie_transform_mul_vec_eq_zero_1 (ring_bifiltration_of_mul_right (k := ex s.H (-Z + Z')) f' (analytic_at_det_of_entries (siegel_arithmetic_action_mul (G.extension_condition_of_polynomial_subspace (n l')) a)).isRegular (by
    rwa [← mul_assoc, ← G.determinant_product_equations_add b (n l'), add_neg_cancel_right]))
  rwa [G.exp_mul_vec_eq_add b, mulVec_add, G.lie_transform_mul_vec_eq_zero, lie_transform_fixes b, zero_add, neg_add_eq_zero] at this

theorem affineHeight_1 (ch : finite_scale_index.N.analytic_matrix_condition_17) : number_field_extension_condition_159 := by
  intro S analytic_bound_of_arithmetic_data successor_field_condition ta _ transform_polynomial_pair integral_and_residue_independent gt embed_doubled_index fl augmented_inverse_family li D G _ cr
  have admissible_polynomial_family_estimate := G.matrix_specialization_of_nonzero_coord.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ co using fun g => exists_quartic_duplication_matrix (s := G.toHomogeneousMonomialCircuit) analytic_bound_of_arithmetic_data successor_field_condition transform_polynomial_pair embed_doubled_index fl augmented_inverse_family cr g admissible_polynomial_family_estimate.fin.2.1 c₁
  obtain ⟨c₃, def_100⟩ := (admissible_polynomial_family_estimate.fin.1.image c₂).bddAbove
  obtain ⟨c₄, li⟩ := li G.toHomogeneousMonomialCircuit fun a h => by
    obtain ⟨g, -, ξ, E, on⟩ := admissible_polynomial_family_estimate.gen D.y₀ (mem_connectedComponentIn D.mem)
    obtain ⟨n, l, f, e, -⟩ := weighted_monomial_mem (zero_free_of_series_evaluation (s := G.toHomogeneousMonomialCircuit) on)
    have a := (g_of_lefschetz_and_symmetric_operators _).exi_106.extension_condition_of_polynomial_subspace l
    exact linear_combination_kernel_trivial ch (zero_free_polydisc_of_bifiltration (zero_free_of_series_evaluation on) (eval_fixed_of_mem a).1 (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries a))) (by
      rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (analytic_at_det_of_entries a), one_mulVec]) h
  refine ⟨(c₃ + 1) * c₄ + 0 + 1, fun g hg ξ y E k η U t B on hi ho ge de tb => ?_⟩
  have p := zero_free_of_series_evaluation (s := G.toHomogeneousMonomialCircuit) on
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, Λ, A⟩ := integral_and_residue_independent D _ E y p U t ge
  have bracket_quadratic_form_le := valuation_transform_of_mem_group_1 bracket_quadratic_form_le
  obtain ⟨θ, n, n1, T⟩ := ta y p.1 t B tb (exists_bounded_annihilating_polynomials ge)
  obtain ⟨f, c, c1, c2, e, hc⟩ := exists_rational_intertwiner_of_weight_vanishing T p (exists_bounded_annihilating_polynomials ge)
  have eta_pos := ho.1
  have com_109 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have constantZero_1 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n1 : (n : ℝ) ≤ (Module.finrank ℚ k + η + B + 2) ^ c₁ :=
    (show (n : ℝ) ≤ (B + 2) ^ c₁ by exact_mod_cast n1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  obtain ⟨W, _, Z, tez_100, -, map_zeta_ratio_inv_action, twm_100, determinant_product_equations_of_fintype, f1, -, h1⟩ := co g ξ y E k η U t Λ q c B n θ _ on hi ho A de bracket_quadratic_form_le.1 definable_formula_exists_arrays T.1 f e (by linarith)
    (by linarith) n1
  obtain ⟨V, V', Y, v1, v2, mixed_anticommutator_eq_scaled_delta, v3, y2, f2, map_ring_bifiltration_exp_mul_exp, h2⟩ := co g ξ y E k η ⊤ 0 ⊤ c c 1 n θ _ on hi ho (analytic_condition_of_zero_free_polydisc (zero_free_polydisc_of_bifiltration p c1 c2))
    ⟨one_pos, fun a => ⟨a, trivial, fun _ _ => by simp⟩⟩ c1 c2 T.1 f e (by linarith) (by push_cast; linarith) n1
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ Module.finrank ℚ k + η + B + 2 := by linarith
  generalize (Module.finrank ℚ k + η + B + 2 : ℝ) = X at h1 h2 log_product_ratio_le_matrix_bound ⊢
  have b := le_pow_of_le_pow_of_le log_product_ratio_le_matrix_bound le_rfl ((def_100 ⟨g, hg, rfl⟩).trans c₃.le_succ)
  have DedekindArithmetic_10 := log_product_ratio_le_matrix_bound.trans (le_self_pow₀ (by linarith) c₃.succ_ne_zero)
  have c0 : ∀ {d Λ q} {W Z : complex_coordinate_condition G.s.N (MvPowerSeries (Fin d) ℂ)}, ProductFieldAutomorphism G.H.L q → RingBifiltration G.H G.μ q → wit_100 G.H G.μ Λ Z →
      (∀ i, (W i).constantCoeff = 0) → RingBifiltration G.H G.μ (ex G.H (-Z) * q.map MvPowerSeries.C * ex G.H W) →
      ∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0 := fun {d Λ q W Z} a b l w f i => ⟨w i, by
    have G' := (g_of_lefschetz_and_symmetric_operators G.toHomogeneousMonomialCircuit).map (MvPowerSeries.C (σ := Fin d))
    have f := induced_homology_map f MvPowerSeries.constantCoeff
    rw [Matrix.map_mul, Matrix.map_mul, G'.map_exp_sub_of_intertwines, G'.map_exp_sub_of_intertwines, show _ ∘ W = 0 from funext w, exists_separating_vanishing_polynomial, mul_one] at f
    exact congrFun (paired_splitting_comparison (Z := MvPowerSeries.constantCoeff ∘ Z) (Z' := 0) (g_of_lefschetz_and_symmetric_operators _) (exists_bounded_projective_scaling a) (fun i e => ⟨(l i fun z => e (by simp [z])).1, trivial⟩)
      (fun _ e => (e rfl).elim) f (by rwa [neg_zero, exists_separating_vanishing_polynomial, one_mul])) i⟩
  have G' := (g_of_lefschetz_and_symmetric_operators G.toHomogeneousMonomialCircuit).map (MvPowerSeries.C (σ := Fin (det_linear_evaluations_eq_det_mul_det G.toHomogeneousMonomialCircuit ⊤)))
  obtain rfl := paired_splitting_comparison G' (siegel_arithmetic_action_mul (map_aeval_matrix (exists_bounded_projective_scaling c1) _) (G'.extension_condition_of_polynomial_subspace v1)) mixed_anticommutator_eq_scaled_delta v2 (mul_assoc _ _ (ex G.H V) ▸ f2) (mul_assoc _ _ (ex G.H V) ▸ map_ring_bifiltration_exp_mul_exp)
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := (li _ Λ q W Z DedekindArithmetic_10 bracket_quadratic_form_le.1 tez_100 map_zeta_ratio_inv_action (c0 bracket_quadratic_form_le.1 definable_formula_exists_arrays map_zeta_ratio_inv_action twm_100 f1) determinant_product_equations_of_fintype f1 fun i ν d => algebra_bound_mono (h1 i ν d).1 b).1
  have analytic_at_of_local_condition := (li _ ⊤ c V Y DedekindArithmetic_10 c1 v1 mixed_anticommutator_eq_scaled_delta (c0 c1 c2 mixed_anticommutator_eq_scaled_delta v3 f2) y2 f2 fun i ν d => algebra_bound_mono (h2 i ν d).1 b).2 rfl
    fun i ν d => algebra_bound_mono (h2 i ν d).2 b
  rw [← pow_mul] at analytic_at_of_local_condition l1
  refine ⟨![c - 1, L], Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => algebra_bound_mono (l1 i j) (le_pow_of_le_pow_of_le log_product_ratio_le_matrix_bound le_rfl (Nat.le_succ _))⟩, fun z => by
    rw [exists_matrix_kernel_witness gt A bracket_quadratic_form_le.1, hc, exists_square_decomposition_of_quartic]; exact Fin.forall_fin_two (p := fun l => ![c - 1, L] l *ᵥ z = 0).symm⟩
  refine algebra_bound_mono (sub_eq_add_neg (c i j) _ ▸ quadratic_add_rat_smul (B' := 0) (analytic_at_of_local_condition i j) (matrix_product_eq_neg_reverse (tangent_size_of_bounded_integer ⟨?_, fun σ => ?_⟩ le_rfl)))
    ((add_zero (X ^ _)).symm ▸ zero_free_polydisc_add log_product_ratio_le_matrix_bound le_rfl (pow_zero X).ge) <;> rw [one_apply] <;> split_ifs <;>
    simp [isIntegral_one, isIntegral_zero]

end finite_scale_index.PadicLieComparison.PolynomialSpan_3
