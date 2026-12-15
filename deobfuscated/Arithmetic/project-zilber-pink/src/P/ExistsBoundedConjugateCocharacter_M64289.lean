import P.TendstoOfFlatValuationTransfer_M57779

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : IteratedIdealBounds r ℚ} {f : WittCoordinateLift (g + r) → ℂ} {Q : Set (IteratedIdealBounds r ℚ)} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

def exists_bounded_conjugate_cocharacter (o : analytic_index_space r) : IteratedIdealBounds r ℚ := Matrix.of fun i j => exi_110 o i * exi_110 o j / 2
theorem theta_term_eq_quadratic_exponential (o : analytic_index_space r) (S : WittCoordinateLift r) :
    exists_galois_equivariant_injection (exists_bounded_conjugate_cocharacter o) S = ex ((fun j => (exi_110 o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (exi_110 o j : ℂ)) / 2) := by
  change ex _ = _
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div,
    exists_bounded_conjugate_cocharacter, Matrix.map_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
def AlgebraicCoordinateData (μ : IteratedIdealBounds r ℚ) : Prop := μ.IsSymm ∧ ∀ Y : IteratedIdealBounds r ℝ, Y.PosDef → 0 ≤ (exists_positive_trace_ratio μ * Y).trace
theorem algebraic_coordinates_square_smul (t : ℚ) (o : analytic_index_space r) : AlgebraicCoordinateData ((t * t) • exists_bounded_conjugate_cocharacter o) := by
  refine ⟨Matrix.IsSymm.ext fun i j => by simp [exists_bounded_conjugate_cocharacter, mul_comm], fun Y h => ?_⟩
  have := h.posSemidef.dotProduct_mulVec_nonneg fun j => (t : ℝ) * exi_110 o j
  refine (half_pos one_pos).le |> fun p => (mul_nonneg p this).trans_eq ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, exists_bounded_conjugate_cocharacter, exists_positive_trace_ratio,
    Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
theorem constant_monodromy_subspace_conditions : MonodromySubspaceConditions fun _ => {μ : IteratedIdealBounds r ℚ | AlgebraicCoordinateData μ} :=
  ⟨⟨isSymm_zero, fun Y _ => by simp [exists_positive_trace_ratio]⟩, fun _ _ a h b h' => ⟨h.1.add h'.1, fun Y p => by
    rw [exists_positive_trace_ratio, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact add_nonneg (h.2 Y p) (h'.2 Y p)⟩⟩
theorem monodromy_univ : MonodromySubspaceConditions fun _ => (Set.univ : Set (IteratedIdealBounds r ℚ)) := ⟨trivial, fun _ _ _ _ _ _ => trivial⟩

theorem coefficient_eq_mul_exp (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) (x : is_admissible_complex_matrix g r M) :
    co M T x = exi_113 M (local_component_lifting T) (elliptic_quotient_parameter T *ᵥ fun j => exi_110 x.1 j) x.2 * exists_galois_equivariant_injection (exists_bounded_conjugate_cocharacter x.1) (is_semisimple_ad_of_commuting T) := by
  rw [theta_term_eq_quadratic_exponential]; exact (((evr_100 g r).1 T h).2.2.2 M x).1
theorem coeff_none_eq_eval (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) (x : FiniteRelationWitnesses g M) : co M T (none, x) = number_field_evaluation_estimate M (local_component_lifting T) x :=
  (((evr_100 g r).1 T h).2.2.2 M (none, x)).2
theorem WeightedAutomorphyFactor.elliptic_parameter_add_period (H : WeightedAutomorphyFactor) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm) :
    elliptic_quotient_parameter (T + idempotent_glue_mul g S) = elliptic_quotient_parameter T := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.add_block_eq_reconstruct hτ v hs, H.quotient_parameter_reconstruction hτ v hs, H.quotient_parameter_reconstruction hτ v (hs.add hS)]
theorem exists_uniform_period_lower_bound (G : Num_100 g M c 𝒯) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ : WittCoordinateLift g, Med_100 c τ → δ ≤ ‖number_field_evaluation_estimate M τ‖ :=
  let ⟨_, δ, p, h⟩ := G.base.decay
  ⟨δ, p, fun τ a => let ⟨i, b⟩ := (h τ a).1; b.trans (norm_le_pi_norm _ i)⟩

theorem imaginary_period_quadratic_identity (H : WeightedAutomorphyFactor) (G : Num_100 g M c 𝒯) {C : ℝ} (p : 0 ≤ C) (h : ∀ γ, laurent_series_compatible γ → ∀ T, period_matrix_bound_3 c T →
    ‖f (arithmeticAction_1 γ.1 T)‖ ^ 2 ≤ ‖(den γ.1 T).det‖ ^ k * (C * ‖exists_galois_equivariant_injection μ (is_semisimple_ad_of_commuting T)‖) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ‖f T‖ ≤ C * ‖number_field_evaluation_estimate M (local_component_lifting T)‖ ^ k * ‖exists_galois_equivariant_injection μ (is_semisimple_ad_of_commuting T)‖ := by
  obtain ⟨δ, d0, hd⟩ := exists_uniform_period_lower_bound G
  refine ⟨C / δ ^ k, by positivity, fun T t => ?_⟩
  obtain ⟨γ, a, b⟩ := (H.ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c G.red.2 T t
  have e := H.siegel_arithmetic_action_mul a (laurent_series_compatible.exi_104 a) t
  rw [inv_mul_cancel, scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic] at e
  have h1 := h _ (laurent_series_compatible.exi_104 a) _ b
  have h2 := H.finite_evaluation_moment_bound G.field_tower_polynomial_criterion (laurent_series_compatible.exi_104 a) b.1 k
  rw [← e] at h1 h2
  rw [norm_fourier_term, H.im_diagonal_quadratic_form a t, ← norm_fourier_term] at h1
  have h3 : δ ^ (2 * k) ≤ ‖number_field_evaluation_estimate M (local_component_lifting (arithmeticAction_1 γ.1 T))‖ ^ (2 * k) := pow_le_pow_left₀ d0.le (hd _ b.2.1) _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans ?_)
  rw [mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k, h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (C ^ 2), mul_assoc]
  gcongr

theorem fourier_jacobi_of_coordinates (H : WeightedAutomorphyFactor) (evr_100 : vector_submodule_of_matrix) (G : Num_100 g M c 𝒯) (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) (x : is_admissible_complex_matrix g r M) :
    FourierJacobiConditions M 1 (exists_bounded_conjugate_cocharacter x.1) fun T => co M T x := by
  refine ⟨fun T t => (((evr_100 g r).1 _ t).2.2.1 _).differentiableAt.differentiableWithinAt, fun T t S s => ?_, ?_⟩
  · obtain ⟨a, b, d, -⟩ := H.homogeneous_triple_comparison t s
    rw [coefficient_eq_mul_exp evr_100 a, coefficient_eq_mul_exp evr_100 t, b, d, H.elliptic_parameter_add_period t s, lift_character_mul]; ring
  · obtain ⟨C, c0, hC⟩ := G.low
    obtain ⟨e, e0, local_congruence_of_intertwining⟩ := combine_algebra_blocks.mono
    refine imaginary_period_quadratic_identity H G c0.le fun γ a T t => ?_
    obtain ⟨π, ζ, z, -, h⟩ := local_congruence_of_intertwining γ a
    obtain ⟨s, s1, s2⟩ := h T t.1
    have := s2 (x.1, (π x.1).symm x.2)
    simp only [Equiv.apply_symm_apply, Prod.mk.eta] at this
    have n1 : ‖ζ (x.1, (π x.1).symm x.2)‖ = 1 := norm_eq_one_of_pow_eq_one (z _) e0.ne'
    have power_growth_estimate_of_le_pow : ‖s‖ ^ 2 = ‖(den γ.1 T).det‖ := (pow_left_inj₀ (by positivity) (norm_nonneg _) e0.ne').1 (by
      rw [← pow_mul, ← norm_pow, s1, norm_pow])
    rw [this, norm_mul, norm_mul, n1, mul_one, mul_pow, power_growth_estimate_of_le_pow, pow_one, coefficient_eq_mul_exp evr_100 t.1, norm_mul]
    gcongr
    exact (norm_le_pi_norm _ _).trans (hC _ t.2.1 _).2

theorem FourierJacobiConditions.gram_form_eq_quadratic_of_sum (H : WeightedAutomorphyFactor) (exists_rational_intertwiner_of_weight_vanishing : extension_polynomial_relation_hypothesis) (l : Sig_100 g M 𝒯) {Γ : Subgroup (GermExpressionBound (g + r))} (h : FourierJacobiConditions M (2 * k) μ f) (p : AlgebraicCoordinateData μ)
    (i : PositiveTraceInvolution Γ k f) : HolomorphicJacobiConditions Γ k μ f := by
  refine ⟨h.integral_of_derivation_valuation_bounds, i, h.idx, fun γ a c c0 => ?_⟩
  obtain ⟨C, C0, b⟩ := h.norm_sq_mul_pow_le_sum_of_squares
  choose D hD using fun x : FiniteRelationWitnesses g M => exists_rational_intertwiner_of_weight_vanishing g (fun i => ((x i : ℕ) : ℚ) / M) c c0
  refine ⟨C * ‖D‖ ^ (2 * k), fun T t zero_free_polydisc_iff_ring_bifiltration => (b _ (H.aeval_mem_valuation_subring_2 a t)).trans ?_⟩
  have n1 : ‖number_field_evaluation_estimate M (local_component_lifting T)‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
    (hD x _ t.2 (by
      convert zero_free_polydisc_iff_ring_bifiltration.submatrix (Fin.castAdd r) using 1
      ext i j; simp [Matrix.one_apply])).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
  have sg : T ∈ exi_130 (g + r) := ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef zero_free_polydisc_iff_ring_bifiltration⟩
  have power_growth_estimate_of_le_pow : ‖exists_galois_equivariant_injection μ (is_semisimple_ad_of_commuting (arithmeticAction_1 γ.1 T))‖ ≤ 1 := by
    rw [norm_fourier_term, H.im_diagonal_quadratic_form a t, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (p.2 _ (((H.ad_cube_apply_eq_ad_apply g r).1 T t).2.2.1.1 sg))
  rw [H.finite_evaluation_moment_bound l a t, mul_comm (‖_‖ ^ k), ← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) power_growth_estimate_of_le_pow).trans (by gcongr)

theorem im_real_matrix_mul {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℂ) : (exists_nonzero_twisted_power_sum A * B).map im = A * B.map im := by
  ext i j; simp [exists_nonzero_twisted_power_sum, Matrix.mul_apply, im_sum]
theorem pos_semidef_block_shear {P : Matrix (Fin g) (Fin g) ℝ} (h : P.PosSemidef) (a : Matrix (Fin g) (Fin r) ℝ) :
    (fromBlocks P (-(P * a)) (-(aᵀ * P)) (aᵀ * (P * a))).PosSemidef := by
  have := h.conjTranspose_mul_mul_same (fromCols (1 : Matrix (Fin g) (Fin g) ℝ) (-a))
  rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols] at this
  simpa [Matrix.mul_assoc] using this
theorem extended_imaginary_part_bound {τ : WittCoordinateLift g} (c0 : 0 < c) (h : Med_100 c τ) (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r)
    (hs : s.map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂)) :
    ((field_range_le_of_ratios_generate τ v s).map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef := by
  have distinguished_filtration : (τ.map im)ᵀ = τ.map im := h.1.1.map _
  have p1 : (τ.map im - c ^ 2 • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h.1.2.1.sub (by simp [Matrix.IsHermitian])) fun x => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sq, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) (h.2.2.2.1 x)
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [← sq]; exact mul_le_mul_of_nonneg_right (h.2.1 i) (sq_nonneg _)
  have z : (derivation_to_triples τ * exists_nonzero_twisted_power_sum v).map im = -(τ.map im * v.toRows₂) := by
    ext i j
    simp [derivation_to_triples, exists_nonzero_twisted_power_sum, Matrix.mul_apply, im_sum, Fintype.sum_sum_type, Matrix.one_apply, apply_ite im, toRows₂]
  rw [field_range_le_of_ratios_generate]
  generalize derivation_to_triples τ * exists_nonzero_twisted_power_sum v = Z at z ⊢
  generalize v.toRows₂ = a at z hs ⊢
  have w : (s - (2 : ℂ)⁻¹ • ((exists_nonzero_twisted_power_sum a)ᵀ * Z + Zᵀ * exists_nonzero_twisted_power_sum a)).map im = s.map im + aᵀ * (τ.map im * a) := by
    have x : ((exists_nonzero_twisted_power_sum a)ᵀ * Z).map im = -(aᵀ * (τ.map im * a)) := by
      rw [← Matrix.mul_neg, ← z]; exact im_real_matrix_mul aᵀ _
    have b := congrArg transpose x
    rw [← transpose_map, transpose_mul, transpose_transpose, transpose_neg, transpose_mul, transpose_mul, distinguished_filtration,
      transpose_transpose, Matrix.mul_assoc] at b
    ext i j
    have a' := congrFun (congrFun x i) j
    have b' := congrFun (congrFun b i) j
    simp only [Matrix.map_apply, Matrix.neg_apply] at a' b'
    simp [a', b']; ring
  have p2 := (pos_semidef_block_shear p1 a).add ((pos_semidef_block_shear PosSemidef.one ((2 : ℝ) • a)).smul (show (0 : ℝ) ≤ c ^ 2 / 2 by positivity))
  convert p2.submatrix finSumFinEquiv.symm using 1
  rw [reindex_apply, ← submatrix_map, fromBlocks_map, transpose_map, z, w, hs,
    ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
  refine congrArg (fun A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) ℝ => A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    (a₁ := fromBlocks _ _ _ _ - (c ^ 2 / 2) • fromBlocks 1 0 0 1) ?_
  simp only [fromBlocks_smul, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_inj, transpose_neg,
    transpose_smul, transpose_mul, distinguished_filtration, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

def analytic_jet_coordinates (c : ℝ) (v : is_projective_tensor_power g r ℝ) : WittCoordinateLift r := I • exists_nonzero_twisted_power_sum ((c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂))
theorem analytic_jet_symmetric (c : ℝ) (v : is_projective_tensor_power g r ℝ) : (analytic_jet_coordinates c v).IsSymm :=
  have : (v.toRows₂ᵀ * v.toRows₂).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  (symmetric_transform ((isSymm_one.smul (c ^ 2 / 2)).add (this.smul (c ^ 2)))).smul I
theorem imaginary_coordinates_eq_scaled_gram_add (c : ℝ) (v : is_projective_tensor_power g r ℝ) : (analytic_jet_coordinates c v).map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) := by
  unfold analytic_jet_coordinates
  generalize (c ^ 2 / 2) • (1 : IteratedIdealBounds r ℝ) + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) = Y
  ext i j; simp [exists_nonzero_twisted_power_sum]
theorem differential_action_degree_bound (c : ℝ) {v : is_projective_tensor_power g r ℝ} (h : ∀ i j, |v i j| ≤ 1) (i j) : |((-analytic_jet_coordinates c v) i j).im| ≤ c ^ 2 / 2 + c ^ 2 * g := by
  have u : |(v.toRows₂ᵀ * v.toRows₂) i j| ≤ g := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun l _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_one₀ (h _ _) (abs_nonneg _) (h _ _)
  have w : |(1 : IteratedIdealBounds r ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  have e : (analytic_jet_coordinates c v i j).im = _ := congrFun (congrFun (imaginary_coordinates_eq_scaled_gram_add c v) i) j
  rw [Matrix.neg_apply, neg_im, abs_neg, e, Matrix.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  exacts [mul_le_of_le_one_right (by positivity) w, mul_le_mul_of_nonneg_left u (by positivity)]

theorem fourier_jacobi_of_holomorphic (H : WeightedAutomorphyFactor) (G : Num_100 g M c 𝒯) {Γ : Subgroup (GermExpressionBound (g + r))} (hΓ : germ_subgroup_condition Γ)
    (h : HolomorphicJacobiConditions Γ k μ f) : FourierJacobiConditions M (2 * k) μ f := by
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := hΓ.2
  obtain ⟨G₀, evaluate_relation_family, exists_finite_level_representatives⟩ := exists_theta_addition_numerator (g := g) (r := r) N is_compatible_lie_extension laurent_series_compatible
  have c0 := G.red.1
  have : ∀ γ : GermExpressionBound (g + r), ∃ C : ℝ, laurent_series_compatible γ → ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
      (T.map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
        ‖f (arithmeticAction_1 γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k := fun γ => by
    by_cases a : laurent_series_compatible γ
    · exact (h.bdd γ a _ (by positivity)).imp fun _ b _ => b
    · exact ⟨0, fun b => absurd b a⟩
  choose C hC using this
  obtain ⟨B, hB⟩ := (evaluate_relation_family.image C).bddAbove
  obtain ⟨E, inverse_matrix_relations, hE⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ v : is_projective_tensor_power g r ℝ, (∀ i j, |v i j| ≤ 1) → ‖exists_galois_equivariant_injection μ (-analytic_jet_coordinates c v)‖ ≤ E :=
    ⟨_, (Real.exp_pos _).le, fun v a => norm_equivariant_injection_le μ _ (differential_action_degree_bound c a)⟩
  refine ⟨h.holo, h.index, imaginary_period_quadratic_identity H G (mul_nonneg (abs_nonneg B) inverse_matrix_relations) fun γ a T t => ?_⟩
  obtain ⟨γ', x, y, -, z⟩ := exists_finite_level_representatives γ a
  have ε := laurent_series_compatible.mul a (laurent_series_compatible.exi_104 y)
  obtain ⟨η, rfl⟩ : ∃ η, γ = η * γ' := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  rw [mul_inv_cancel_right] at z ε
  obtain ⟨t, pow_100, bv, -⟩ := t
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  rw [H.local_component_lifting_recover hτ v hs] at pow_100
  rw [H.quotient_parameter_reconstruction hτ v hs] at bv
  have complex_transform := hs.add (analytic_jet_symmetric c v).neg
  have m := H.pow_mul_mem_of_span_mul_le hτ v (analytic_jet_symmetric c v)
  have b := (hC γ' y _ m (extended_imaginary_part_bound c0 pow_100 _ _ (imaginary_coordinates_eq_scaled_gram_add c v))).trans (mul_le_mul_of_nonneg_right
    ((hB ⟨γ', x, rfl⟩).trans (le_abs_self B)) (pow_nonneg (norm_nonneg _) k))
  have shifted_commutator_sandwich_eq_zero := (H.homogeneous_triple_comparison m complex_transform).2.2.2 γ' y
  rw [← H.add_block_eq_reconstruct hτ v (analytic_jet_symmetric c v), show analytic_jet_coordinates c v + (s + -analytic_jet_coordinates c v) = s by abel] at shifted_commutator_sandwich_eq_zero
  have mul_106 : f _ = exists_galois_equivariant_injection μ _ * _ := h.index _ (H.aeval_mem_valuation_subring_2 y m) _ complex_transform
  rw [← shifted_commutator_sandwich_eq_zero.1, lift_character_mul] at mul_106
  rw [← shifted_commutator_sandwich_eq_zero.2] at b
  rw [mul_comm 2 k, pow_mul, ← mul_pow, H.recover_semisimple_parameter hτ v hs]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [H.siegel_arithmetic_action_mul y ε t, H.det_den_mul y ε t, h.inv _ (hN _ ε z) _ (H.aeval_mem_valuation_subring_2 y t), mul_106]
  simp only [norm_mul, norm_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hE v bv) (norm_nonneg _)) b (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) inverse_matrix_relations)) (pow_nonneg (norm_nonneg _) k)).trans_eq (by ring)

theorem automorphy_of_proportional_coordinates (evr_100 : vector_submodule_of_matrix) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) (G : Num_100 g M c 𝒯) (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) (h : f ∈ period_function_space_2 g M k Q)
    (hom : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ k * f T) :
    F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) {T ∈ theta_coordinate_value_pow_four_transform g r | f T = 0} := by
  obtain ⟨D, transfer_invariant_valuation_predicate⟩ := combine_algebra_blocks.scaled_span_pow_mul_mem
  obtain ⟨u, w, -, rfl⟩ := exists_fourier_jacobi_decomposition h
  choose C C0 hC using fun μ => (w μ).norm_sq_mul_pow_le_sum_of_squares
  choose N hN using fun μ : IteratedIdealBounds r ℚ => exists_nat_ge (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * D)
  refine symplectic_comparison_of_auxiliary_bounds g r M c 𝒯 G _ k (∑ μ ∈ u.support, N μ) (∑ μ ∈ u.support, C μ) ?_ hom fun T t U hU X x a b => ?_
  · simp only [Finset.sum_apply]
    exact DifferentiableOn.fun_sum fun μ _ => (w μ).integral_of_derivation_valuation_bounds
  · rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ hμ => (hC μ T t).trans ?_
    have n1 : ‖number_field_evaluation_estimate M (local_component_lifting T)‖ ≤ ‖co M T‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      coeff_none_eq_eval evr_100 t i ▸ norm_le_pi_norm (co M T) _
    have x1 : 1 ≤ X := one_le_two.trans x
    have power_growth_estimate_of_le_pow : ‖exists_galois_equivariant_injection μ (is_semisimple_ad_of_commuting T)‖ ≤ X ^ ∑ μ ∈ u.support, N μ := by
      refine (norm_equivariant_injection_le μ _ (transfer_invariant_valuation_predicate T t U hU X x a b)).trans (le_trans ?_
        (pow_le_pow_right₀ x1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hμ)))
      rw [← Real.exp_log (pow_pos (one_pos.trans_le x1) _), Real.log_pow, ← mul_assoc]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hN μ) (Real.log_nonneg x1))
    have := C0 μ
    rw [mul_right_comm]
    gcongr

theorem wt (H : WeightedAutomorphyFactor) (st : polynomial_degree_condition_73) (l : Sig_100 g M 𝒯) {θ : WittCoordinateLift (g + r) → is_admissible_complex_matrix g r M → ℂ}
    (h0 : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ x, θ T (none, x) = number_field_evaluation_estimate M (local_component_lifting T) x) : ∃ e, 0 < e ∧ ∀ γ, laurent_series_compatible γ →
      (∀ T ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (θ T) (θ (arithmeticAction_1 γ.1 T))) → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ s, θ (arithmeticAction_1 γ.1 T) = s • θ T →
        s ^ (2 * e) = (den γ.1 T).det ^ e := by
  obtain ⟨e, e0, -, h⟩ := st g M 𝒯 l
  refine ⟨e, e0, fun γ a p T t s hs => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant a
  have k : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : ℂ, θ (arithmeticAction_1 γ.1 T) = s • θ T → number_field_evaluation_estimate M (arithmeticAction_1 γ₀.1 (local_component_lifting T)) = s • number_field_evaluation_estimate M (local_component_lifting T) :=
    fun T t s hs => funext fun x => by rw [← H.local_lift_equivariant d t, ← h0 _ (H.aeval_mem_valuation_subring_2 a t), hs, Pi.smul_apply, h0 T t]; rfl
  have m : γ₀ ∈ trace_span_of_paired_scalars g M := ((H.a2 g M 𝒯 l).1 γ₀).2 fun τ hτ => by
    obtain ⟨s, x, y⟩ := p _ (H.pow_mul_mem_of_span_mul_le hτ 0 isSymm_zero)
    have := k _ (H.pow_mul_mem_of_span_mul_le hτ 0 isSymm_zero) s y
    rw [H.local_component_lifting_recover hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 (local_component_lifting T) t.2)
  have := (h 1 (X x) (isHomogeneous_X _ _)).inv γ₀ m (local_component_lifting T) t.2
  simp only [eval_X, k T t s hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at this
  rw [H.derivation_cross_mul_of_cyclic d]
  exact mul_right_cancel₀ (pow_ne_zero _ hx) this

end is_admissible_matrix.subfield_descent
