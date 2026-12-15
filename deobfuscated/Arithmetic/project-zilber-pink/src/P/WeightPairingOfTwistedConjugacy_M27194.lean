import P.ExistsResidueSpecialization_M45429
import P.IntegerCoordinateCondition_M44484
import P.ExistsBoundedConjugateFields_M80999
import P.ExistsIntegralAdjointSeparator_M92333

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.joint_observable_filtration
open Matrix NumberField finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis finite_scale_index.is_adjoint_weight_basis.Int_101 finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData Submodule
open analytic_matrix_data.MatrixNorms (base_point_mem_1)
open E.ArithmeticCoordinates_2 (ad_rat_cast chain_matrix_conditions_iff_descends)
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations BoundedCentralizerWitness)
open NormedSpace (exp)
open scoped N.monodromy_comparison_condition

variable {D' D E : IsHypersurfacePresentation} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* transform_compatible D'.n ℚ} {ρ : K →+* transform_compatible D.n ℚ}
  {ω : K →+* transform_compatible E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : transform_compatible D'.n ℚ} {g : transform_compatible E.n ℚ}
theorem bounded_embedding_mul (b : bounded_presentation_embedding D' E ι N X) (i : D'.OrderedFamilyIso D' β) (d : rational_matrix_bound_2 N' β) : bounded_presentation_embedding D' E (ι * β) (N * N') X :=
  ⟨det_den_mul_1 b.1 d, (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (exists_adjoin_coeffs_of_valuation_cover.1 i.1))).trans b.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y m => by
    change exists_positive_trace_ratio (ι * β) *ᵥ y ∈ _
    rw [matrix_transform_mul_1, ← mulVec_mulVec]; exact b.2.2.2.1 _ (i.2.2.2 y m), b.2.2.2.2.1, b.2.2.2.2.2.trans (span_mono fun _ ⟨w, x, c, e⟩ =>
      ⟨w, β⁻¹ *ᵥ x, c, by rw [mulVec_mulVec _ (ι * β), Matrix.mul_assoc, ordered_iso_mul_inv i, Matrix.mul_one, e]⟩)⟩
theorem structure_map_mem_centralizer (b : bounded_presentation_embedding D' E ι N X) (x : IntegralMatrixLift ι g β) (m : bifiltration_and_deriv_compatibility_of_over β ∈ BoundedCentralizerWitness D') : bifiltration_and_deriv_compatibility_of_over g ∈ BoundedCentralizerWitness E := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := constant_of_local_ad_invariance (P := fun h => ∃ k ∈ BoundedCentralizerWitness E, ∀ v, k *ᵥ exists_positive_trace_ratio ι *ᵥ v = exists_positive_trace_ratio ι *ᵥ h *ᵥ v) ⟨1, one_mem_bounded_centralizer, by simp⟩
    (fun h u ⟨k, p, q⟩ => ⟨_, bounded_centralizer_mul_mem p (exp_ad_mem_centralizer (exists_positive_trace_ratio ι *ᵥ u)), fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← exp_mul_vec_intertwine (trace_ratio_intertwines_ad b.2.2.1 u), q]⟩) _ m
  refine (congrArg (· ∈ BoundedCentralizerWitness E) (show k = exists_positive_trace_ratio g from minpoly_eq_of_monic_irreducible fun v => (mul_vec_mem_of_generators (U := ⊤) (W := LinearMap.eqLocus k.mulVecLin (exists_positive_trace_ratio g).mulVecLin)).2 (fun v _ =>
    gen b (P := ((LinearMap.eqLocus k.mulVecLin (exists_positive_trace_ratio g).mulVecLin).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _))
      (fun w c u => ?_) v) mem_derivation_residue_set_top)).mp shifted_commutator_sandwich_eq_zero
  change k *ᵥ cartier_operator_of_perfect_field _ = exists_positive_trace_ratio g *ᵥ cartier_operator_of_perfect_field _
  rw [lifted_matrix_mul_vec, x.aeval_preserves_congruence c, ← lifted_matrix_mul_vec w, ← lifted_matrix_mul_vec w, mulVec_mulVec, ← centralizer_commutes_with_polynomial shifted_commutator_sandwich_eq_zero (polynomial_condition_of_trace c), ← mulVec_mulVec, ← lifted_matrix_mul_vec ι, mul_106, ← lifted_matrix_mul_vec ι, ← lifted_matrix_mul_vec β]
  rfl
theorem exists_germ_power_bound (w : adjoint_differential_measure_condition) (z : power_series_evaluation_valuation_condition) (n : ℕ) : ∃ c, ∀ (D' E : IsHypersurfacePresentation) ι X W y, AffineRelationSystem n W D' → AffineRelationSystem n W E → bounded_presentation_embedding D' E ι 1 X → finite_scale_index.W.GermExpressionBound D' W y →
    finite_scale_index.W.GermExpressionBound E (W ^ c) (aeval_eq_zero_iff_of_prime_relation ι y) := by
  obtain ⟨c, p⟩ := exists_commuting_fixed_spanning_set w z n
  obtain ⟨d, q⟩ := germ_expression_bound_of_commuting_span w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := p D' W y (pairing_condition_of_abs_det_le 1) o' s (congruence_subgroup_decomposition (M := 3) (one_mem _)).1 (matrix_condition_mono (aeval_mul_pow_mem_int_range _) (one_le_two.trans o.2.2.2))
    (by simp [aeval_eq_zero_iff_of_prime_relation, pairing_condition_of_abs_det_le])
  obtain ⟨A, rfl⟩ := denominator_eq_one_of_valuation b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((exists_positive_trace_ratio (finite_type_countable_fibre_relations A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (exists_positive_trace_ratio (finite_type_countable_fibre_relations A)).mulVecLin).ge (mem_map_of_mem mul_vec_eq_zero_of_det_ne_zero))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (cast_mul_vec A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← quadratic_form_eq_neg_dot_product] at t ⊢
    refine (le_mul_of_one_le_left (quadratic_form_nonneg_of_mem m _) (Nat.one_le_cast.2 (valuation_eq_uniformizer_pow_2 o'.2.1))).trans ((pullback_quadratic_form_eq_dim_mul o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (zero_free_polydisc_mul o.exists_rescaled_parameter_bounds (nat_cast_le_pow_of_le o.1 o.exists_rescaled_parameter_bounds) t (quadratic_form_nonneg_of_mem s.1.1 _)).trans (pow_le_restrict_scalars o.exists_rescaled_parameter_bounds (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (trace_ratio_intertwines_ad b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (ω ι) in
def NondegenerateAdjointRepresentation : Prop := Set.range prime_dvd_of_deriv_eq_zero_of_residue_eq_zero = (span ℤ {v | ∃ (b : 𝓞 K) (x : complex_coordinate_condition D'.n ℤ), v = ω b *ᵥ ι *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x} : Set (complex_coordinate_condition E.n ℚ))
theorem denominator_dvd_of_integral_lift (r : Set.range ω = matrix_sequence_congruence E) (l : NondegenerateAdjointRepresentation ω ι) (x : IntegralMatrixLift ι g β) {q : ℕ} (d : ∀ i k, (β i k).den ∣ q) : ∀ i k, (g i k).den ∣ q :=
  exists_kernel_vector_or_bounded_multiplier (fun x => l.le ⟨x, rfl⟩) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨y, e⟩ := exists_monic_division_degree_bound d u
    rw [x.aeval_preserves_congruence (r.le ⟨_, rfl⟩), ← mulVec_smul, ← mulVec_smul]
    exact l.ge (subset_span ⟨b, y, congrArg (_ *ᵥ ι *ᵥ ·) e.symm⟩))
theorem rational_bound_of_comparison (r : Set.range ω = matrix_sequence_congruence E) (l : NondegenerateAdjointRepresentation ω ι) (x : IntegralMatrixLift ι g β) (d : rational_matrix_bound_2 N β) : rational_matrix_bound_2 N g :=
  d.imp fun _ k => ⟨k.1, k.2.1, denominator_dvd_of_integral_lift r l x k.2.2⟩
variable (s : valuative_differential_condition D') (r' : Set.range ρ' = matrix_sequence_congruence D')
include s r'
theorem exists_common_pullback_ring (r : Set.range ρ = matrix_sequence_congruence D) (b : bounded_presentation_embedding D' D α N X) (h : ∀ x, α * ρ' x = ρ (j x) * α) : SeparatingRingProjections ρ' ρ j α :=
  ⟨exi_111.1 b.2.1, h, fun _ p => gen b fun w c x => by obtain ⟨f, rfl⟩ := r.ge c; exact p f x, fun t p =>
    let ⟨_, k⟩ := Int_101.ext s (s := t) fun w c => by obtain ⟨f, rfl⟩ := r'.ge c; exact p f
    (k D α N X b).imp fun _ q => ⟨q.1, fun f => q.2.1 _ (r.le ⟨f, rfl⟩)⟩⟩
theorem exists_index_of_adjoin_eq_top (r : Set.range ρ = matrix_sequence_congruence D) (b : bounded_presentation_embedding D' D α N X) : ∃ j : K' →+* K, ∀ x, α * ρ' x = ρ (j x) * α :=
  have : Nonempty (Fin D'.n) := ⟨⟨0, valuation_eq_uniformizer_pow_2 s⟩⟩
  exists_map_of_aeval_eq_zero_iff (v := 1) (fun z => one_ne_zero (exi_111.1 b.2.1 (z.trans (mulVec_zero α).symm))) fun x => by
    obtain ⟨w, c, e⟩ := commute_of_centralizer s b (r'.le ⟨x, rfl⟩)
    obtain ⟨f, rfl⟩ := r.ge c
    exact ⟨f, e⟩
variable (q : Set.range ω = matrix_sequence_congruence E) (b : bounded_presentation_embedding D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
theorem weight_pairing_of_twisted_conjugacy (r : Set.range ρ = matrix_sequence_congruence D) (a : bounded_presentation_embedding D' D α N' X') (k : ∀ x, α * ρ' x = ρ (j x) * α) :
    ∃ η, E.OrderedFamilyIso D η ∧ η * ι = α ∧ ∀ f, η * ω f = ρ f * η := by
  have B := exists_common_pullback_ring s r' q b h
  obtain ⟨η, e1, e2, rfl, finite_prime_condition_of_max_valuation_diff⟩ := exists_intertwining_equiv B (exists_common_pullback_ring s r' r a k)
  have c : ∀ f, ω f ∈ matrix_sequence_congruence E := fun f => q.le ⟨f, rfl⟩
  have c' : ∀ f, ρ f ∈ matrix_sequence_congruence D := fun f => r.le ⟨f, rfl⟩
  have m : ∀ x, η * ad E.L ℚ x = ad D.L ℚ (η *ᵥ x) * η := B.gen (LinearMap.eqLocus (mulLinearMap ℚ η ∘ₗ matrix_to_derivation_polynomial E.L ℚ)
    ((mulLinearMap ℚ).flip η ∘ₗ matrix_to_derivation_polynomial D.L ℚ ∘ₗ η.mulVecLin)) fun f u => show η * ad E.L ℚ _ = ad D.L ℚ (η *ᵥ _) * η by
      rw [ad_rat_cast (chain_matrix_conditions_iff_descends.2 (c f)), mulVec_mulVec _ η, finite_prime_condition_of_max_valuation_diff, ← mulVec_mulVec, ad_rat_cast (chain_matrix_conditions_iff_descends.2 (c' f)), ← Matrix.mul_assoc, finite_prime_condition_of_max_valuation_diff,
        Matrix.mul_assoc, Matrix.mul_assoc, mulVec_mulVec]
      refine congrArg _ (B.ext fun g => ?_)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (ω g), ← c g, Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc η, finite_prime_condition_of_max_valuation_diff, Matrix.mul_assoc,
        ← Matrix.mul_assoc η, a.2.2.1, ← Matrix.mul_assoc, c' g, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc η, finite_prime_condition_of_max_valuation_diff,
        Matrix.mul_assoc]
  refine ⟨η, ⟨exi_111.2 e1, by simpa using e2, m, fun x p => ?_⟩, rfl, finite_prime_condition_of_max_valuation_diff⟩
  obtain ⟨v, -, rfl, -⟩ := exists_polynomial_inverse_family (b.2.2.2.1 _ base_point_mem_1) p
  refine (congrArg (· ∈ D.X) (exp_mul_vec_intertwine (trace_ratio_intertwines_ad m v) _)).mpr (exp_ad_mem _ ?_)
  exact (congrArg (· ∈ D.X) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) (matrix_transform_mul_1 η ι).symm))).mpr (a.2.2.2.1 _ base_point_mem_1)
theorem uniform_points_of_dehomogenization_2 (i : D'.OrderedFamilyIso D' β) (d : rational_matrix_bound_2 N' β) (c : ∀ w ∈ matrix_sequence_congruence D', w * β = β * w) : ∃ g, E.OrderedFamilyIso E g ∧ IntegralMatrixLift ι g β :=
  (weight_pairing_of_twisted_conjugacy s r' q b h q (bounded_embedding_mul b i d) fun x => by rw [Matrix.mul_assoc, ← c _ (r'.le ⟨x, rfl⟩), ← Matrix.mul_assoc, h, Matrix.mul_assoc]).imp
    fun g p => ⟨p.1, p.2.1, fun w m => by obtain ⟨f, rfl⟩ := q.ge m; exact (p.2.2 f).symm⟩
theorem field_tower_polynomial_criterion (l : NondegenerateAdjointRepresentation ω ι) {M : ℕ} (m0 : 0 < M) (d : 3 ∣ M) : ∀ γ' ∈ D'.norm_kronecker_eq_mul M, ∃ γ ∈ E.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ * ι = ι * pairing_condition_of_abs_det_le γ' := fun γ m => by
  obtain ⟨i, B, e⟩ := congruence_subgroup_decomposition m
  obtain ⟨g, g1, g2⟩ := uniform_points_of_dehomogenization_2 s r' q b h i (aeval_mul_pow_mem_int_range _) (commute_of_commute_ad d m)
  obtain ⟨g', -, lift_compatibility_of_intertwining⟩ := uniform_points_of_dehomogenization_2 s r' q b h (congruence_subgroup_decomposition (inv_mem m)).1 (aeval_mul_pow_mem_int_range _) (commute_of_commute_ad d (inv_mem m))
  have z : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨γ₁, p, rfl⟩ := exists_congruence_group_lift (M := M) g1.2.2 (IntegralMatrixLift.eq b (g2.mul lift_compatibility_of_intertwining) .tendsto_of_flat_valuation_transfer (inverse_factor_mul_eq_one γ).1) (rational_bound_of_comparison q l lift_compatibility_of_intertwining (aeval_mul_pow_mem_int_range _))
    (rational_bound_of_comparison q l ((g2.fg_adjoin_and_is_transcendence_basis .tendsto_of_flat_valuation_transfer).smul (M : ℚ)⁻¹) (by rw [e, add_sub_cancel_left, inv_smul_smul₀ z]; exact aeval_mul_pow_mem_int_range B))
    (by rw [smul_inv_smul₀ z, add_sub_cancel])
  exact ⟨γ₁, p, g2.1⟩
theorem conjugate_projector_intertwining (l : NondegenerateAdjointRepresentation ω ι) {t' l' t} {B : ℕ} (e : t * ι = ι * t') (f : AffineLieMorphism D' B t' l') : ∃ l, AffineLieMorphism E B t l ∧ l * ι = ι * l' := by
  obtain ⟨β, ⟨i, m, d⟩, f⟩ := f
  obtain ⟨g, g1, g2⟩ := uniform_points_of_dehomogenization_2 s r' q b h i d (fixes_vectors_of_stabilizer m)
  have u : g * t * g⁻¹ * g = g * t := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (ordered_iso_mul_inv g1), Matrix.mul_one]
  refine ⟨_, ⟨g, ⟨g1, structure_map_mem_centralizer b g2 m, rational_bound_of_comparison q l g2 d⟩, u⟩, ?_⟩
  rw [← Matrix.mul_one l', ← ordered_iso_mul_inv i, ← Matrix.mul_assoc l', f, ← Matrix.mul_assoc ι, ← Matrix.mul_assoc ι, ← g2.1, Matrix.mul_assoc g ι,
    ← e, ← Matrix.mul_assoc g t]
  conv_rhs => rw [← u, Matrix.mul_assoc _ g, g2.1, Matrix.mul_assoc, Matrix.mul_assoc ι, ordered_iso_mul_inv i, Matrix.mul_one]
omit s r' q b h
theorem factorial_mem_prime_of_log_norm_bound (w : adjoint_differential_measure_condition) (z : power_series_evaluation_valuation_condition) (iterated_directional_deriv : integer_coordinate_condition_1) : polynomial_differentiation_condition_1.valuation_frame_condition_3 := fun n => by
  classical
  obtain ⟨c, sp⟩ := exists_germ_power_bound w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, bounded_presentation_embedding D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (valuation_eq_uniformizer_pow_2 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := exists_bounded_conjugate_fields s
  obtain ⟨K', _, _, -, ρ', r', connected_invariant_open_comparison, -⟩ := exists_bounded_conjugate_fields s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, valuation_eq_uniformizer_pow_2 s'⟩⟩
  have exists_uniform_adjoint_residual_bound := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq using fun j : K' →+* K => E.ArithmeticCoordinates_2.prime_specialization_of_uniformizer s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, exists_uniform_adjoint_residual_bound, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, exists_uniform_adjoint_residual_bound _, and_self]
  replace integral_polynomial_hypothesis_of_aux_conditions : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, exists_uniform_adjoint_residual_bound _] using integral_polynomial_hypothesis_of_aux_conditions j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := polynomial_specialization_compatibility_1 K' K
  have mem_succ_of_bounded_iteration : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have mem_subfield_of_algebraic_sequence : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (scaled_mul_mem_filtration D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (connected_invariant_open_comparison.trans (l'.trans l)))), Int.natAbs_pos.2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection,
    (mem_succ_of_bounded_iteration b₀.2.2.2.2.1).trans ((u1 _ _).trans (mem_subfield_of_algebraic_sequence X)), Nat.div_pos l' (valuation_eq_uniformizer_pow_2 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := exists_index_of_adjoin_eq_top s' r' r b
    obtain ⟨η, i, rfl, t⟩ := weight_pairing_of_twisted_conjugacy s' r' (finite_prime_condition_of_max_valuation_diff j) (e2 j) (integral_polynomial_hypothesis_of_aux_conditions j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, exists_kernel_vector_or_bounded_multiplier (fun x => (eval_zero_combination_eq_sq j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := exists_monic_division_degree_bound d x
    obtain ⟨A, f⟩ := scaled_product_le_scaled_sq _ ((scaled_mul_mem_filtration D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (map_mul_vec (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have mixed_anticommutator_eq_scaled_delta : ∀ B, |(scaled_mul_mem_filtration (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((spe_100 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (mul_106.trans ((Nat.pow_le_pow_left (mem_succ_of_bounded_iteration b₀.2.2.2.2.1) _).trans (up (shifted_commutator_sandwich_eq_zero.trans l)))) (mem_succ_of_bounded_iteration k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (mixed_anticommutator_eq_scaled_delta 0).trans (Nat.cast_le.2 (mem_subfield_of_algebraic_sequence X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (iterated_directional_deriv _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (field_tower_polynomial_criterion s' r' (finite_prime_condition_of_max_valuation_diff j) (e2 j) (integral_polynomial_hypothesis_of_aux_conditions j) (eval_zero_combination_eq_sq j) a.pos.2.1 a.pos.2.2.1) (a.exists_valuation_comparison_family i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, lift_compatibility_of_intertwining⟩, level_subgroup_of_matrix_and_polynomial⟩, polynomial_bound_of_joint_filtration⟩ := conjugate_projector_intertwining s' r' (finite_prime_condition_of_max_valuation_diff j) (e2 j) (integral_polynomial_hypothesis_of_aux_conditions j) (eval_zero_combination_eq_sq j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, matrix_condition_mono lift_compatibility_of_intertwining (le_trans (by omega) (mem_subfield_of_algebraic_sequence _))⟩, level_subgroup_of_matrix_and_polynomial⟩, ?_, germ_bound_of_dvd (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, mixed_anticommutator_eq_scaled_delta B, by omega⟩ (e2 j) (germ_bound_of_dvd p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change exists_positive_trace_ratio l₁ *ᵥ exists_positive_trace_ratio (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← matrix_transform_mul_1, polynomial_bound_of_joint_filtration, matrix_transform_mul_1, ← mulVec_mulVec]
  exact congrArg _ e

end finite_scale_index.joint_observable_filtration
