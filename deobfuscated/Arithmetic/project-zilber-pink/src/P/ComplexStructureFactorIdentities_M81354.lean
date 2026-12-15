import P.SmallRangeMeasureTransfer_M08171
import P.ExistsAlgClosedValuationExtension_M22063
import P.TraceSpanOfPairedScalars_M62493
import P.ThetaCompatibilityOfEvenLevel_M63157
import P.CoordinateEqZeroOfSingleMemSpan_M10160

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
variable {n l p : ℕ} [Fact l.Prime] {L : IntegralLieBracket n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : transform_compatible n ℂ} {g g' W : transform_compatible n ℚ_[l]} {U : RootCorootAxioms n}
  {a b : complex_coordinate_condition n ℚ_[l]} {𝔰 h_arg_5356 h_arg_9319 : polynomial_base n ℂ}

theorem triple_iterate_le_of_ack_bound (x : complex_coordinate_condition n ℚ) : κ ∘ coordinate_lift_mul_vec x = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) := funext fun i => (map_ratCast κ _).trans (Complex.ofReal_ratCast _).symm
theorem map_padic_mul_vec (A : transform_compatible n ℚ_[l]) (x : complex_coordinate_condition n ℚ_[l]) : κ ∘ (A *ᵥ x) = A.map κ *ᵥ (κ ∘ x) := (map_matrix_mul_vec_1 κ A x).symm
theorem embedding_comp_smul (c : ℚ_[l]) (x : complex_coordinate_condition n ℚ_[l]) : κ ∘ (c • x) = κ c • κ ∘ x := funext fun i => map_mul κ _ _
theorem comp_add_vector (x y : complex_coordinate_condition n ℚ_[l]) : κ ∘ (x + y) = κ ∘ x + κ ∘ y := funext fun i => map_add κ _ _
theorem map_ad_mul_vec_2 (x y : complex_coordinate_condition n ℚ_[l]) : κ ∘ (ad L ℚ_[l] x *ᵥ y) = ad L ℂ (κ ∘ x) *ᵥ (κ ∘ y) := (map_padic_mul_vec _ _).trans (congrArg (· *ᵥ _) (map_matrix_ad κ x))
theorem com_109 : κ ∘ a = 0 ↔ a = 0 := funext_iff.trans ((forall_congr' fun _ => map_eq_zero κ).trans funext_iff.symm)
theorem coordinate_lift_mul_vec_comm (A : transform_compatible n ℚ) (x : complex_coordinate_condition n ℚ) : (complex_linear_map_of_rational A : transform_compatible n ℚ_[l]) *ᵥ coordinate_lift_mul_vec x = coordinate_lift_mul_vec (A *ᵥ x) := map_matrix_mul_vec_1 (Rat.castHom ℚ_[l]) A x
theorem canonical_height_comparison (x : complex_coordinate_condition n ℚ) : ad L ℚ_[l] (coordinate_lift_mul_vec x) = complex_linear_map_of_rational (ad L ℚ x) := (map_matrix_ad (Rat.castHom ℚ_[l]) x).symm
theorem comp_mem_of_mem_span {T : Set (complex_coordinate_condition n ℚ_[l])} (S : polynomial_base n ℂ) (h : ∀ x ∈ T, κ ∘ x ∈ S) (m : a ∈ Submodule.span ℚ_[l] T) : κ ∘ a ∈ S :=
  Submodule.span_induction h ((com_109 (κ := κ)).2 rfl ▸ zero_mem S) (fun x y _ _ u v => comp_add_vector (κ := κ) x y ▸ add_mem u v)
    (fun c x _ u => embedding_comp_smul (κ := κ) c x ▸ S.smul_mem _ u) m
theorem comp_mem_extended_subspace (m : a ∈ translated_coordinate_estimate l U) : κ ∘ a ∈ exists_uniform_bound_of_small_sq_integral U := comp_mem_of_mem_span _ (by rintro _ ⟨x, u, rfl⟩; exact Submodule.subset_span ⟨x, u, (triple_iterate_le_of_ack_bound x).symm⟩) m
theorem mem_padic_extension_iff_linear_tests : a ∈ translated_coordinate_estimate l U ↔ ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ a ∈ U := E7.span_iff_linear_projections_mem
theorem coordinate_lift_mem_extension {x : complex_coordinate_condition n ℚ} (m : x ∈ U) : coordinate_lift_mul_vec x ∈ translated_coordinate_estimate l U := Submodule.subset_span ⟨x, m, rfl⟩
theorem standard_parameter_product_le {S : polynomial_base n ℚ_[l]} (h : ∀ x ∈ U, coordinate_lift_mul_vec x ∈ S) : translated_coordinate_estimate l U ≤ S := Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem rational_map_mem_trace_span {A : transform_compatible n ℚ} (h : ∀ x ∈ U, A *ᵥ x ∈ U) : complex_linear_map_of_rational A ∈ trace_span_of_paired_scalars (translated_coordinate_estimate l U) :=
  standard_parameter_product_le (S := (translated_coordinate_estimate l U).comap (complex_linear_map_of_rational A).mulVecLin) fun x m => by rw [Submodule.mem_comap, mulVecLin_apply, coordinate_lift_mul_vec_comm]; exact coordinate_lift_mem_extension (h x m)
theorem finrank_padic_extension : finrank ℚ_[l] (translated_coordinate_estimate l U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have i : LinearIndependent ℚ_[l] fun j => algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j := linearIndependent_algebraMap_comp_iff.2
    (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [← Fintype.card_fin (finrank ℚ U), ← finrank_span_eq_card i, le_antisymm (standard_parameter_product_le fun x m => ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => show algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j ∈ translated_coordinate_estimate l U from coordinate_lift_mem_extension (b j).2))]
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => b.repr ⟨x, m⟩ j, funext fun i => ?_⟩
  have := congrArg (fun y : U => ((y.1 i : ℚ) : ℚ_[l])) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem matrix_transform_complexity (A : transform_compatible n ℤ) : ‖(complex_linear_map_of_rational (pairing_condition_of_abs_det_le A) : transform_compatible n ℚ_[l])‖ ≤ 1 := (padic_inv_norm_le_of_dvd zero_le_one).2 fun i j => by
  simpa [complex_linear_map_of_rational, pairing_condition_of_abs_det_le] using Padic.norm_int_le_one (A i j)
theorem padic_norm_le_of_dvd_3 {N M : ℕ} (h : N ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)
theorem padic_norm_le_of_pow_dvd {j M : ℕ} (h : l ^ j ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by simpa using padic_norm_le_of_dvd_3 (l := l) h
theorem norm_and_inv_norm_le_one (h : local_bracket_compatibility L g) : ‖g‖ ≤ 1 ∧ ‖g⁻¹‖ ≤ 1 := ⟨(recursive_bound_iff_norm_le zero_le_one).1 h.2.1, (recursive_bound_iff_norm_le zero_le_one).1 h.2.2⟩
theorem inv_mem_matrix_set (h : local_bracket_compatibility L g) : local_bracket_compatibility L g⁻¹ := integral_automorphism_iff.2 ⟨SurjectiveParabolicLieEndomorphism.exi_104 h.1.2 (small_range_measure_transfer h.1.1).1, (norm_and_inv_norm_le_one h).2, g, (small_range_measure_transfer h.1.1).2, (norm_and_inv_norm_le_one h).1⟩
theorem mul_mem_matrix_set (h : local_bracket_compatibility L g) (h' : local_bracket_compatibility L g') : local_bracket_compatibility L (g * g') := integral_automorphism_iff.2 ⟨SurjectiveParabolicLieEndomorphism.mul h.1.2 h'.1.2, (padic_value_prime_zpow (norm_and_inv_norm_le_one h).1 _).trans (norm_and_inv_norm_le_one h').1,
  g'⁻¹ * g⁻¹, by rw [mul_assoc, ← mul_assoc g', (small_range_measure_transfer h'.1.1).1, one_mul, (small_range_measure_transfer h.1.1).1], (padic_value_prime_zpow (norm_and_inv_norm_le_one h').2 _).trans (norm_and_inv_norm_le_one h).2⟩
variable (κ e) in
def exists_field_of_contains_special_linear : Subalgebra ℚ_[l] (transform_compatible n ℚ_[l]) where
  carrier := {A | Commute (κ.mapMatrix A) e}
  mul_mem' u v := by show Commute _ e; rw [map_mul]; exact Commute.mul_left u v
  add_mem' u v := by show Commute _ e; rw [map_add]; exact Commute.add_left u v
  algebraMap_mem' c := by
    show Commute _ e
    rw [show κ.mapMatrix (algebraMap _ (transform_compatible n ℚ_[l]) c) = algebraMap _ _ (κ c) from diagonal_map (map_zero κ)]
    exact Algebra.commutes _ _
variable (L κ e) in
def PairedRepresentationBounds (g : transform_compatible n ℚ_[l]) : Prop := local_bracket_compatibility L g ∧ g ∈ exists_field_of_contains_special_linear κ e
theorem PairedRepresentationBounds.padic_series_coeff (h : PairedRepresentationBounds L κ e g) : complex_transform_condition L e (g.map κ) := complex_transform_of_parabolic (h.1.1.1.map κ.mapMatrix) h.2 (parabolic_automorphism_map κ h.1.1.2)
theorem PairedRepresentationBounds.mul (h : PairedRepresentationBounds L κ e g) (h' : PairedRepresentationBounds L κ e g') : PairedRepresentationBounds L κ e (g * g') := ⟨mul_mem_matrix_set h.1 h'.1, mul_mem h.2 h'.2⟩
theorem map_weighted_eval_sum_iff (h : IsUnit g) : g⁻¹.map κ = (g.map κ)⁻¹ :=
  (inv_eq_right_inv ((map_mul κ.mapMatrix _ _).symm.trans ((congrArg _ (small_range_measure_transfer h).1).trans (map_one _)))).symm
theorem PairedRepresentationBounds.exi_104 (h : PairedRepresentationBounds L κ e g) : PairedRepresentationBounds L κ e g⁻¹ := ⟨inv_mem_matrix_set h.1, show Commute (g⁻¹.map κ) e from map_weighted_eval_sum_iff (κ := κ) h.1.1.1 ▸ (complex_transform_inv h.padic_series_coeff).2.1⟩
theorem PairedRepresentationBounds.split_frame_polynomial_bound (mul_le_small_rpow : number_field_prime_condition) (h : PairedRepresentationBounds L κ e g) (h' : PairedRepresentationBounds L κ e g') (d : ‖g - g'‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : (g * g'⁻¹).map κ ∈ LieEndomorphismCompatibility L e :=
  Submonoid.subset_closure ⟨(h.mul h'.exi_104).padic_series_coeff, (mul_le_small_rpow n).1 l κ _ ((recursive_bound_iff_norm_le (by positivity)).2 (by
    rw [← (small_range_measure_transfer h'.1.1.1).1, ← sub_mul]; exact (galois_valuation_estimate (norm_and_inv_norm_le_one h'.1).2 _).trans d))⟩
theorem paired_bounds_of_ad_mem {V : polynomial_base n ℚ_[l]} (h : padic_matrix_condition L V g) (c : ∀ b ∈ V, ad L ℚ_[l] b ∈ exists_field_of_contains_special_linear κ e) : PairedRepresentationBounds L κ e g :=
  let ⟨v, p, q, r⟩ := A.exists_bounded_inverse h
  ⟨integral_automorphism_iff.2 ⟨h.1, q, v, p, r⟩, by simpa using add_mem (show _ ∈ exists_field_of_contains_special_linear κ e from NonUnitalAlgebra.adjoin_le
    (S := (exists_field_of_contains_special_linear κ e).toNonUnitalSubalgebra) (Set.image_subset_iff.2 c) h.2.2) (one_mem _)⟩
theorem arithmetic_family_of_base (pp : p.Prime) (projection_eq_of_bracket_eq_zero : 3 < p) {N : ℕ} (h : ¬ p ∣ N) : Ari_100 p (3 * N) :=
  ⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero p)), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three pp).2 projection_eq_of_bracket_eq_zero.ne) (pp.coprime_iff_not_dvd.2 h).symm⟩
theorem mem_of_rational_bound {w : ℕ → matrix_transformation_group n} (h : EventuallyRingHom p w W) (pp : p.Prime) (projection_eq_of_bracket_eq_zero : 3 < p) (ne : l ≠ p) (S : Subalgebra ℚ_[l] (transform_compatible n ℚ_[l]))
    (k : ∀ M, Ari_100 p M → complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w M).1) ∈ S) : W ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨j, hj⟩ := (aeval_map_subring (l := l) 1 e).exists
    have lv := arithmetic_family_of_base pp projection_eq_of_bracket_eq_zero fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    exact ⟨_, k _ lv, (dist_eq_norm _ _).trans_lt ((((recursive_bound_iff_norm_le (norm_nonneg _)).1 (h _ lv)).trans (padic_norm_le_of_pow_dvd (dvd_mul_left _ _))).trans_lt
      (by rwa [mul_one] at hj))⟩)
theorem paired_bounds_of_padic_decomposition {v : PadicComplexValuation l} {τ : InvariantTensorStabilizer} (d : v.DirectSumDecomposition τ) (c : PairedAnticommutationRelations L e 𝔰) (c₂ : PairedAnticommutationRelations L e h_arg_9319) (k : complex_transform_condition L e g₀) (m : tensor_stabilizer_condition_1 L e 𝔰 h_arg_5356 τ ω g₀)
    (h : PairedRepresentationBounds L v.κ e g) (le : h_arg_9319 ≤ h_arg_5356.map (g.map v.κ).mulVecLin) : tensor_stabilizer_condition_1 L e 𝔰 h_arg_9319 τ ω (g.map v.κ * g₀) :=
  ⟨map_subspace_eq_of_le c c₂ (complex_transform_mul h.padic_series_coeff k) (by rwa [map_mul', m.1]), fun ν u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← m.2 ν u]
    exact funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_sum, map_mul, map_apply, show ∀ a, τ (v.κ a) = v.κ a from d]⟩
theorem adic_lift_le_of_generators {S : polynomial_base n ℂ} (h : ∀ x ∈ U, e *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ S) : exists_unique_adic_variable_lift e U ≤ S :=
  Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image_subset_iff.2 h))
theorem ad_eq_zero_of_fixed (h : RationalMatrixFamilyBounds L g a) (f : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := by
  obtain ⟨m, -, t⟩ := h
  have k : ∀ j : ℕ, g ^ j *ᵥ b = b := fun j => j.rec (by simp) fun j i => by rw [pow_succ, ← mulVec_mulVec, f, i]
  exact tendsto_nhds_unique (((A.subset_polynomial_exp_ad b).tendsto _).comp t) (tendsto_const_nhds.congr fun j => by
    simp only [Function.comp, smul_mulVec, sub_mulVec, k, one_mulVec, sub_self, smul_zero])
variable {D : IsHypersurfacePresentation} {𝔱 V : RootCorootAxioms D.n} {N d E : ℕ} {z t : complex_coordinate_condition D.n ℤ} {f : Polynomial ℤ} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y x : complex_coordinate_condition D.n ℝ}
theorem kernel_generators_eq (h : Adj_100 D 𝔱 N z f d) : exists_bounded_integer_kernel_generators D.L (coordinate_lift_mul_vec (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)) = translated_coordinate_estimate l 𝔱 := le_antisymm (fun b m => mem_padic_extension_iff_linear_tests.2 fun φ => (h.ker _).1.2
  ((E7.map_sum_mul_of_mem_subfield φ _ b).symm.trans ((congrArg (φ ∘ ·) ((congrArg (· *ᵥ b) (canonical_height_comparison _)).symm.trans m)).trans (funext fun _ => map_zero φ))))
  (standard_parameter_product_le fun x m => A.mem_fixed_kernel_iff.2 (by rw [canonical_height_comparison, coordinate_lift_mul_vec_comm, (h.ker x).1.1 m]; exact funext fun _ => Rat.cast_zero))
variable {v : Pad_200 p} {w : ℕ → matrix_transformation_group D.n} {δ₀ : transform_compatible D.n ℚ} {e : transform_compatible D.n ℂ}
theorem tor (ta : root_coroot_compatibility_3) (D : IsHypersurfacePresentation) : ∃ c, ∀ {C : D.LevelIndexedCoordinateFamily} {y V t p} {v : Pad_200 p} {E x w 𝔱 δ₀}, frobenius_family_compatibility C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ map_aeval_eq_zero_of_ker_le D V ⊔ D.exists_common_valuation_denominator V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ Adj_100 D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => mem_matrix_centralizer_iff.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem exists_column_choice_for_det_product (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (st : algebraic_ratio_approximation) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (R : PrimeAnalyticFamily C k y) {σ : BoundedAnalyticChart k} (G : BoundedCentralizerWitness D y V t N) (bifiltration_and_deriv_compatibility_of_over : conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D V)) (F : padic_presentation_condition D V e)
    (s : v.σ = σ) (h : frobenius_family_compatibility C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, EventuallyRingHom p w W ∧ PairedRepresentationBounds D.L κ e W ∧
      W ∈ trace_span_of_paired_scalars (translated_coordinate_estimate l (map_aeval_eq_zero_of_ker_le D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ coordinate_lift_mul_vec a = W *ᵥ coordinate_lift_mul_vec a) ∧ ∀ M, Ari_100 p M → PairedRepresentationBounds D.L κ e (complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨projection_eq_of_bracket_eq_zero, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, tez_100, twm_100, -, -, analytic_tensor_entry⟩ := transcendence_basis_specialization_step D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ projection_eq_of_bracket_eq_zero (s ▸ m) k l ne
  have hm := fun M q => ((canonical_heights D 3).2 _ (((canonical_heights D 3).1 _).1 (k.cyclotomic_exponents_compatible M q).1).1).2.2.1
  have h1 : ∀ M, Ari_100 p M → ∀ a ∈ map_aeval_eq_zero_of_ker_le D V, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ map_aeval_eq_zero_of_ker_le D V := fun M q => by
    rw [← ((adjoin_image_eq_top_of_base_change D).choose_spec y V t N G bifiltration_and_deriv_compatibility_of_over).2.2.1]
    refine (Submodule.span_le (p := (D.aev_100 _).comap (pairing_condition_of_abs_det_le (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (hm M q) a b⟩
  have h2 : ∀ M, Ari_100 p M → PairedRepresentationBounds D.L κ e (complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w M).1)) := fun M q => ⟨integral_automorphism_iff.2 ⟨parabolic_automorphism_map (Rat.castHom ℚ_[l]) (hm M q), matrix_transform_complexity _, _,
    (map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) _ _).symm.trans ((congrArg _ (lift_mul_inv_and_inv_mul (w M)).1).trans (map_one _)), matrix_transform_complexity _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.complex_linear_map_eq_complexification]; exact ((st D V y G.eventually_common_zero_condition.1.1).2.2 e F).2.2.2.2.2 _ (k.cyclotomic_exponents_compatible M q).1 (h1 M q)⟩
  exact ⟨W, tez_100, ⟨twm_100, mem_of_rational_bound tez_100 v.hp.1 projection_eq_of_bracket_eq_zero ne _ fun M q => (h2 M q).2⟩, mem_of_rational_bound tez_100 v.hp.1 projection_eq_of_bracket_eq_zero ne _ fun M q => rational_map_mem_trace_span (h1 M q), analytic_tensor_entry,
    fun M q => ⟨h2 M q, fun d => ((recursive_bound_iff_norm_le (norm_nonneg _)).1 (tez_100 M q)).trans (padic_norm_le_of_pow_dvd d)⟩⟩
theorem fin (differentiable_at_jacobian_det : theta_uniformization_of_tensor_stabilizers) {𝔰 h_arg_3416 : polynomial_base D.n ℂ} {K : Equ_100} {a a' : transform_compatible D.n ℂ} {s : Finset (transform_compatible D.n ℂ)} (cont_diff_at_smul_fderiv_apply : WeightedIrreducibilityBounds D.L e) (c : PairedAnticommutationRelations D.L e 𝔰)
    (local_orbit_comparison : ∀ ω ∈ iterated_twisted_derivation D.L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) (h : ∀ ω ∈ s, complex_transform_condition D.L e a ∧ complex_transform_condition D.L e a' ∧ ∃ τ ∈ BoundedAnalyticChart K, ∃ g ∈ LieEndomorphismCompatibility D.L e,
      tensor_stabilizer_condition_1 D.L e 𝔰 h_arg_3416 τ ω (a' * g * a)) : ProjectiveThetaUniformization D.L e h_arg_3416 K :=
  let ⟨_, m, _⟩ := local_orbit_comparison 1 (one_mem (transform_unit_subgroup D.L e 𝔰))
  (differentiable_at_jacobian_det _).elim fun _ j => j _ e 𝔰 (killing_det_ne_zero D.mem) cont_diff_at_smul_fderiv_apply c h_arg_3416 K a a' (h _ m).1 (h _ m).2.1 fun ω u =>
    let ⟨ω', p, q⟩ := local_orbit_comparison ω u; let ⟨τ, r, g, t, u⟩ := (h ω' p).2.2
    ⟨τ, r, g, t, u.1, fun ν i => (u.2 ν i).trans (by rw [q ν i.1])⟩
end finite_scale_index.integral_polynomial_hypothesis.level_subgroup
