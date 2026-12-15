import P.PolynomialExpressionBoundMapOfMonomial_M12834
import P.SingletonHeightPrimeSetCondition_M13236
import P.CubicSplittingBound_M23170

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix IsHypersurfacePresentation K
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses GermExpressionBound admissible_real_coordinates AnalyticLocalSection)
section
variable {n l m : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
theorem map_mem_growth_subalgebra {Λ : growth_subalgebra.IntegralLieBracketBasis l} (h2 : IsUnit (2 : A)) (φ : A →+* B) {g : transform_compatible n A} (h : g ∈ growth_subalgebra.G H Λ ⊤) : g.map φ ∈ growth_subalgebra.G H Λ ⊤ :=
  (sup_le (growth_subalgebra.cubic_splitting_bound fun ν u _ _ => Submonoid.mem_comap.2 ((growth_subalgebra.map_end_pow_apply φ ν u).symm ▸ growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem ν trivial trivial)))
    (growth_subalgebra.root_submonoid_le fun i a b x _ => Submonoid.mem_comap.2 ((growth_subalgebra.map_matrix_generator φ h2 i x).symm ▸ growth_subalgebra.root_element_mem_1 a b trivial)) :
      growth_subalgebra.G H Λ ⊤ ≤ (growth_subalgebra.G H Λ ⊤).comap φ.mapMatrix) h
theorem self_adjoint_lie_projection_map {a : ScaledLaurentMonomialData n m R} (f : A →+* B) {π : A} {x x' : R →+* A} {Y} (h : SelfAdjointLieProjection H a (Ideal.span {π}) x x' Y) :
    SelfAdjointLieProjection H a (Ideal.span {f π}) (f.comp x) (f.comp x') (Y.map f) := by
  obtain ⟨u, q, v, w⟩ := h
  have l : Ideal.span {π} ≤ (Ideal.span {f π}).comap f := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _)
  refine ⟨fun g => by simpa only [Ideal.mem_comap, map_sub, RingHom.comp_apply] using l (u g), f ∘ q, fun J => by
    simpa only [map_nsmul, map_prod, map_pow, map_sub, RingHom.comp_apply, Function.comp_apply] using congrArg f (v J), fun k => (w k).mono fun N t i j => ?_⟩
  simpa only [Ideal.mem_comap, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    map_apply, RingHom.comp_apply, Function.comp_apply] using
    ((Ideal.pow_right_mono l k).trans (Ideal.le_comap_pow f k)) (t i j)
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q P' Q' : WittCoordinateLift e} {y y' : complex_coordinate_condition D.n ℝ}
  {a u η : transform_compatible D.n (EventuallyRingHom p)} {c : AnalyticLocalSection e.w C e.s 3} {h : transform_compatible e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (P P' τ τ') in
def FiniteReductionBounds : Prop := ∃ c ∈ e.𝒜 3, ∃ x y a E y' u E', ∃ h : transform_compatible e.s.N ℂ, Eq P ⟨y, a, h * E⟩ ∧ a ∈ fib_100 D p ∧ c.power_series_evaluation_condition x y E ∧ fraction_generator_prime_residue_condition C y y' u τ ∧
  c.power_series_evaluation_condition (τ'.comp x) y' E' ∧ Eq ⟨y', u * a, h.map τ * E'⟩ P'
theorem lie_target_unique (s : RationalAndLocalMatrixData τ P P') (t : Eq P' Q') : RationalAndLocalMatrixData τ P Q' :=
  let ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s; ⟨c, x, x', h, u, etale_solution_reindex_iff v t, w, y', k, k', E, m, l, eq_trans_1 r t⟩
theorem etale_solution_mul {x} (u : EtaleSolution P c x h) (g) : EtaleSolution (P.exists_fraction_of_adjoin_eq g) c x (g.map e.K.subtype * h) :=
  let ⟨_, _, _, w, k, o⟩ := exists_data_of_etale_solution u; etale_solution_of_power_series u.1 (by rw [Matrix.mul_assoc]; exact monic_plane_model_of_generators w g) k o
theorem local_data_adjoin_fraction (s : RationalAndLocalMatrixData τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (g) : RationalAndLocalMatrixData τ (P.exists_fraction_of_adjoin_eq g) (P'.exists_fraction_of_adjoin_eq (g.map ψ)) := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  refine ⟨c, x, x', _, etale_solution_mul u g, ?_, w, y', k, k', _, m, l, monic_plane_model_of_generators r _⟩
  rw [Matrix.map_mul, show (g.map e.K.subtype).map τ = (g.map ψ).map e.K.subtype from Matrix.ext fun i j => (co _).symm]
  exact etale_solution_mul v _
variable (h3 : 3 < p) (fn : galois_level_hom_compatibility) (G : PairedRepresentationBounds e τ τ')
include h3 fn G
theorem bounded_theta_hom_transport (s : RationalAndLocalMatrixData τ P P') (t : BoundedThetaHom P.y P.a y a) (m : fraction_generator_prime_residue_condition C y y' u τ) : BoundedThetaHom P'.y P'.a y' (u * a) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, k, l, r⟩ := s; (matrix_relation_of_eq r).symm.trans (bounded_theta_hom_mul h3 fn t (G.map_tensor_action_1 h3 k l) m)
theorem finite_reduction_preserves_equivalence (s : FiniteReductionBounds P P' τ τ') (s' : FiniteReductionBounds Q Q' τ τ') (t : Eq P Q) : Eq P' Q' := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, -, o, r, o', v⟩ := s
  obtain ⟨c₁, m₁, x₁, y₁, a₁, E₁, h_loc_5272, u₁, E₁', h₁, w₁, -, o₁, r₁, h_arg_6607, v₁⟩ := s'
  obtain ⟨d, cd, α, hk, (rfl : y₁ = trdeg_of_independent_coordinate_polynomials α y), (rfl : a₁ = skew_adjoint_of_hermitian_contraction p α * a), f⟩ := eq_trans_1 (equivalence_symm w) (eq_trans_1 t w₁)
  obtain ⟨k, -, -, j⟩ := bounded_correspondence_mul h3 m m₁ cd hk o o₁
  obtain rfl : h = h₁ * k.map e.w.V.subtype :=
    mul_right_cancel_of_evaluation o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [j, Matrix.mul_assoc])))
  obtain ⟨β, hk', rfl, q⟩ := residue_intertwining_of_congruence h3 fn hk r r₁
  refine eq_trans_1 (equivalence_symm v) (eq_trans_1 ⟨d, cd, β, hk', rfl, ?_, ?_⟩ v₁)
  · change u₁ * _ = _ * (u * a)
    rw [← mul_assoc, ← q, mul_assoc]
  · change _ * E₁' * _ = _ * E'
    rw [Matrix.mul_assoc, G.sg c m c₁ m₁ d α β x x₁ y y' u u₁ E E₁ E' E₁' _ hk o o₁ r r₁ q o' h_arg_6607 j, Matrix.map_mul, Matrix.mul_assoc]
theorem finite_reduction_of_local_data (s : RationalAndLocalMatrixData τ P P') : FiniteReductionBounds P P' τ τ' := by
  obtain ⟨c, x, x', h, u, v, w, -⟩ := id s
  obtain rfl : x' = τ'.comp x := RingHom.ext fun f => Subtype.ext ((w f).trans (G.co _).symm)
  obtain ⟨y, a, E, t, k, o⟩ := exists_data_of_etale_solution u
  obtain ⟨z, b, F, t', k', o'⟩ := exists_data_of_etale_solution v
  obtain ⟨y', j, r⟩ := G.ex (mem_domain_of_admissible (integral_condition_of_series_eval o))
  obtain ⟨γ, g, (rfl : z = _), (rfl : b = _)⟩ := ((bounded_theta_hom_transport h3 fn G s (matrix_relation_of_eq t) r).symm.trans (matrix_relation_of_eq t')).norm_kronecker_eq_mul h3 (mul_mem_matrix_set r.1 k) k'
  exact ⟨c, u.1, x, y, a, E, y', j, _, h, t, k.1, o, r, evaluation_condition_mul_transform g o', eq_trans_1 (intermediate_field_of_inverse_eq_base g rfl rfl (Matrix.mul_assoc _ _ _)) (equivalence_symm t')⟩
theorem exists_rational_local_matrix_data {x} (u : EtaleSolution P c x h) : ∃ P', RationalAndLocalMatrixData τ P P' ∧ EtaleSolution P' c (τ'.comp x) (h.map τ) := by
  obtain ⟨y, a, E, t, k, o⟩ := exists_data_of_etale_solution u
  obtain ⟨y', j, r⟩ := G.ex (mem_domain_of_admissible (integral_condition_of_series_eval o))
  obtain ⟨E', o'⟩ := G.on u.1 o r
  obtain ⟨z, i, r'⟩ := G.ex (mem_domain_of_admissible u.2.1.1)
  obtain ⟨F, s⟩ := exists_equal_theta_data (P := ⟨y', j * a, h.map τ * E'⟩) (bounded_theta_hom_mul h3 fn (matrix_relation_of_eq t) r' r)
  obtain ⟨-, w, m, l⟩ := r'
  have v := etale_solution_of_power_series (h := h.map τ) u.1 polynomial_eq_self (mul_mem_matrix_set r.1 k) o'
  exact ⟨_, ⟨c, x, _, h, u, v, fun f => G.co _, z, w, i, F, m, l, s⟩, v⟩
theorem local_matrix_data_unique (s : RationalAndLocalMatrixData τ P P') (s' : RationalAndLocalMatrixData τ Q Q') (t : Eq P Q) : Eq P' Q' := finite_reduction_preserves_equivalence h3 fn G (finite_reduction_of_local_data h3 fn G s) (finite_reduction_of_local_data h3 fn G s') t
theorem etale_solution_map_1 {x} (s : RationalAndLocalMatrixData τ P P') (u : EtaleSolution P c x h) : EtaleSolution P' c (τ'.comp x) (h.map τ) :=
  let ⟨_, r, v⟩ := exists_rational_local_matrix_data h3 fn G u; etale_solution_reindex_iff v (local_matrix_data_unique h3 fn G r s polynomial_eq_self)
theorem local_data_congruent_factor (n : translated_modular_norm D p) (s : RationalAndLocalMatrixData τ P P') (g : η ∈ fib_100 D p) : RationalAndLocalMatrixData τ (P.exists_congruent_factor η) (P'.exists_congruent_factor η) := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, k, o, r, o', v⟩ := finite_reduction_of_local_data h3 fn G s
  obtain ⟨_, _, _, t⟩ := exists_etale_solution_of_det_transform h3 n m (congruent_factor_compatibility w η) (mul_mem_fiber_index k g) o
  obtain ⟨_, s', -⟩ := exists_rational_local_matrix_data h3 fn G t
  exact lie_target_unique s' (finite_reduction_preserves_equivalence h3 fn G (finite_reduction_of_local_data h3 fn G s') ⟨c, m, x, y, a * η, E, y', u, E', h, congruent_factor_compatibility w η, mul_mem_fiber_index k g, o, r, o',
    by rw [← mul_assoc]; exact congruent_factor_compatibility v η⟩ polynomial_eq_self)
theorem compatible_valuations_transport (s : RationalAndLocalMatrixData τ P P') (s' : RationalAndLocalMatrixData τ Q Q') (t : CompatibleValuationFamily P Q) : CompatibleValuationFamily P' Q' := by
  obtain ⟨P₁, Q₁, w, w', k, t⟩ := t
  obtain ⟨_, _, _, _, u, -⟩ := id s
  obtain ⟨_, _, _, _, u', -⟩ := id s'
  obtain ⟨y', i, r⟩ := G.ex (mem_domain_of_admissible (affine_relations_transfer w u.2.1).1)
  obtain ⟨z', j, r'⟩ := G.ex (mem_domain_of_admissible (affine_relations_transfer w' u'.2.1).1)
  refine matrix_reduction_of_height_bounds (bounded_theta_hom_transport h3 fn G s (matrix_relation_of_eq w) r) (bounded_theta_hom_transport h3 fn G s' (matrix_relation_of_eq w') r') (mul_mem_matrix_set r.1 k) fun M m c => ?_
  obtain ⟨γ, g, sp, cg⟩ := t M m c
  obtain ⟨z, v, r₁, q⟩ := G.polynomial_expression_bound_map_of_monomials h3 m c r' (mem_domain_of_admissible (admissible_of_germ_bound_zero sp))
  have h_loc_20169 := mul_mem_matrix_set (mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g)) k
  obtain ⟨γ', g', rfl, f⟩ := (bounded_theta_hom_mul h3 fn ⟨1, _, Nat.coprime_one_left p, exists_intertwining_congruence_element g, (matrix_action_eq_arithmetic_action _ _).symm, rfl⟩ r r₁).norm_kronecker_eq_mul h3 (mul_mem_matrix_set r.1 k)
    (mul_mem_matrix_set r₁.1 h_loc_20169)
  exact ⟨γ', g', G.sp M m c _ _ _ _ v j r₁ r' q sp, f ▸ conjugate_period_lattice_trans (conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv h_loc_20169) q) (valuation_relation_mul_left (fun _ => cartier_operator_and_inv r'.1) cg)⟩
theorem rational_matrix_point_transport (s : RationalAndLocalMatrixData τ P P') (s' : RationalAndLocalMatrixData τ Q Q') (t : rational_matrix_point_condition P Q) : rational_matrix_point_condition P' Q' := by
  obtain ⟨r, c, x, x', h, φ, π, Y, u, v, w, t⟩ := t
  refine ⟨compatible_valuations_transport h3 fn G s s' r, c, _, _, _, φ, τ' π, Y.map τ', ?_, etale_solution_map_1 h3 fn G s' v, by rwa [G.co, G.nu], self_adjoint_lie_projection_map τ' t⟩
  rw [show (Y.map τ').map e.w.V.subtype = (Y.map e.w.V.subtype).map τ from Matrix.ext fun i j => G.co _, ← Matrix.map_mul]
  exact etale_solution_map_1 h3 fn G s u
theorem rational_local_data_trans (G' : PairedRepresentationBounds e τ₂ τ₂') (s : RationalAndLocalMatrixData τ P P') (s' : RationalAndLocalMatrixData τ₂ P' Q') : RationalAndLocalMatrixData (τ.trans τ₂) P Q' := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  have t := G.map_tensor_action_1 h3 m l
  obtain ⟨z, j, t'⟩ := G'.ex t.X.2
  obtain ⟨F, f⟩ := exists_equal_theta_data (bounded_theta_hom_transport h3 fn G' s' (matrix_relation_of_eq r).symm t').symm
  obtain ⟨-, k₂, m₂, l₂⟩ := t.mul t'
  exact ⟨c, x, _, h, u, etale_solution_map_1 h3 fn G' s' v, fun f => (G'.co _).trans (congrArg τ₂ (w f)), z, k₂, _, F, m₂, l₂, by
    rw [mul_assoc]; exact f⟩
theorem compatible_level_correspondences_map (s : RationalAndLocalMatrixData τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (cm : ∀ a, ψ (e.σ a) = e.σ (ψ a)) {h b} (t : CompatibleLevelCorrespondences P h b) :
    CompatibleLevelCorrespondences P' (h.map ψ) (b.map ψ) := by
  obtain ⟨g, c, x, u, φ, _, l, ⟨Y, t, rfl⟩, f⟩ := t
  let χ : e.W →+* e.W := (ψ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
    (e.valuation_le_pow_of_mem_pow _).2 (((congrArg e.v.ν (co a)).trans (G.nu _)).trans_le ((e.valuation_le_pow_of_mem_pow _).1 a.2))
  have t' := self_adjoint_lie_projection_map χ t
  rw [map_natCast, show χ.comp (e.valuation_ring_endomorphism.comp x) = e.valuation_ring_endomorphism.comp (χ.comp x) from RingHom.ext fun r => Subtype.ext (cm _)] at t'
  refine ⟨map_mem_growth_subalgebra two_ne_zero.isUnit ψ.toRingHom g, c, χ.comp x, ?_, φ, _, l, ⟨_, t', Matrix.map_mul (f := χ)⟩, ?_⟩
  · rw [show e.ι.comp (χ.comp x) = τ'.comp (e.ι.comp x) from RingHom.ext fun r => Subtype.ext ((co _).trans (G.co (e.ι (x r))).symm),
      show (h.map ψ).map e.K.subtype = (h.map e.K.subtype).map τ from Matrix.ext fun i j => co _]
    exact etale_solution_map_1 h3 fn G s u
  have := congrArg (Matrix.map · ψ) f
  simp only [Matrix.map_mul (f := ψ)] at this
  rw [show (h.map ψ).map e.σ = (h.map e.σ).map ψ from Matrix.ext fun i j => (cm _).symm]
  exact this.trans (Matrix.ext fun i j => (map_mul ψ _ _).trans (congrArg (· * _) (map_natCast ψ p)))
omit h3 fn G
theorem integral_prime_of_group_and_rationality (grp : even_theta_relations_condition_5) (fn : galois_level_hom_compatibility) : rational_box_prime_integrality := fun D C g complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, assemble_complex_blocks, level_subgroup, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := local_pair_derivative_formula h3 fn level_subgroup
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (exists_rational_local_matrix_data h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨local_matrix_data_unique h3 fn G s s', compatible_valuations_transport h3 fn G s s', rational_matrix_point_transport h3 fn G s s'⟩, fun η g => local_data_congruent_factor h3 fn G (translated_norm_of_decomposition assemble_complex_blocks) s (G2 g),
    local_data_adjoin_fraction s _ (co f), fun P'' s' => by rw [pow_succ']; exact rational_local_data_trans h3 fn G G' s s', fun h b => compatible_level_correspondences_map h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
theorem exists_homogeneous_monomial_sum (grp : even_theta_relations_condition_5) (fn : galois_level_hom_compatibility) : singleton_height_prime_set_condition := fun D C g complexity_select_option =>
  let ⟨c, _, grp⟩ := grp D C g complexity_select_option
  ⟨c + 3, by omega, fun p _ e he hc f => let ⟨_, G⟩ := (local_pair_derivative_formula (by omega) fn (grp p e he (by omega)).2.2.2.1).2 f; G.mem_level_three_of_related⟩

end finite_scale_index.RankedValueSpace.A
