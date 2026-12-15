import P.ExistsExponentialCountingParameters_M28074
import P.TendstoOfFlatValuationTransfer_M88342

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.B
open Matrix NumberField Module L finitary_prime_condition.MatrixAction
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open polynomial_differentiation_condition_1 (com_124)
open Filter Topology
section
variable {n : ℕ} {L : IntegralLieBracket n} {F : Type} [Field F]
theorem semiconj_lift_adjoin {W : transform_compatible n F} {S : Set (transform_compatible n F)} {𝒜 : Subalgebra F (transform_compatible n F)} (h : ∀ b ∈ S, ∃ a ∈ 𝒜, SemiconjBy W a b) :
    ∀ x ∈ Algebra.adjoin F S, ∃ a ∈ 𝒜, SemiconjBy W a x := fun x m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨_, 𝒜.algebraMap_mem r, (Algebra.commutes r W).symm⟩
  | add _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, add_mem p.1 q.1, p.2.add_right q.2⟩
  | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, mul_mem p.1 q.1, p.2.mul_right q.2⟩
theorem semiconj_by_aeval {W A B : transform_compatible n F} (h : SemiconjBy W A B) (P : Polynomial F) : SemiconjBy W (Polynomial.aeval A P) (Polynomial.aeval B P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => rw [map_add, map_add]; exact p.add_right q
  | monomial k r => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
                    exact SemiconjBy.mul_right (Algebra.commutes r W).symm (h.pow_right k)
theorem mul_vec_mem_of_mem_adjoin_1 {g x : transform_compatible n F} {V : polynomial_base n F} (h : ∀ a ∈ V, g *ᵥ a ∈ V) (m : x ∈ Algebra.adjoin F {g}) : ∀ a ∈ V, x *ᵥ a ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ h
  | algebraMap r => exact fun a p => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r p
  | add _ _ _ _ p q => exact fun a u => by rw [add_mulVec]; exact add_mem (p a u) (q a u)
  | mul _ _ _ _ p q => exact fun a u => by rw [← mulVec_mulVec]; exact p _ (q a u)
theorem mem_normalizer_iff_1 {V : polynomial_base n F} {a : complex_coordinate_condition n F} : a ∈ exists_spanning_field_generators L V ↔ ∀ b ∈ V, ad L F a *ᵥ b ∈ V := by
  simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_eq_neg_swap a, neg_mem_iff]
theorem separable_minpoly_of_unit_semiconj {W A x x' : transform_compatible n ℂ} {P : Polynomial ℂ} (s : P.Separable) (e : Polynomial.aeval A P = 0) (m : x' ∈ Algebra.adjoin ℂ {A})
    (u : IsUnit W) (h : SemiconjBy W x' x) : (minpoly ℂ x).Separable := by
  have := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' A) s.squarefree (by
    rw [Polynomial.aeval_algHom_apply, e, map_zero])).of_mem_adjoin_singleton
      ((AlgHom.map_adjoin_singleton toLinAlgEquiv'.toAlgHom A).le ⟨x', m, rfl⟩)
  refine (PerfectField.separable_iff_squarefree.2 (minpoly.algEquiv_eq toLinAlgEquiv' x' ▸ this.minpoly_squarefree)).of_dvd
    (minpoly.dvd _ _ (u.mul_left_eq_zero.1 ?_))
  rw [← (semiconj_by_aeval h _).eq, minpoly.aeval, mul_zero]
theorem projected_matrix_complexity_le {J} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {g ε : transform_compatible n ℂ} {a : complex_coordinate_condition n ℂ} (m : g ∈ Algebra.adjoin ℂ {ad L ℂ a}) (h : SurjectiveParabolicLieEndomorphism L g) (u : IsUnit g)
    (e : ε * ε = ε) (c : Commute ε (ad L ℂ a)) : matrix_complexity (ε * g + (1 - ε)) ≤ matrix_complexity (ε * ad L ℂ a) := by
  obtain _ | n := n
  · exact (matrix_complexity_le_dimension _).trans (Nat.zero_le _)
  obtain ⟨x, x0, hx⟩ : ∃ x, x ≠ 0 ∧ ad L ℂ a *ᵥ x = 0 :=
    (eq_or_ne a 0).elim (fun o => ⟨1, one_ne_zero, by rw [o, ad_zero_2, zero_mulVec]⟩) fun o => ⟨a, o, ad_mul_vec_self_1 a⟩
  have f : g *ᵥ x = x := ad_injective_1 blo_104 (u.mul_right_cancel ((h x).symm.trans (Algebra.commute_of_mem_adjoin_singleton_of_commute m
    (sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, hx, ad_zero_2]) : _ * _ = _).symm).eq.symm))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl : Polynomial.aeval _ P = g⟩ := m
  have t : ∀ A : transform_compatible (n + 1) ℂ, Polynomial.aeval A P = Polynomial.aeval A P.divX * A + P.coeff 0 • 1 := fun A => by
    conv_lhs => rw [← P.divX_mul_X_add]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [t, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, smul_mulVec, one_mulVec] at f
  rw [smul_left_injective ℂ x0 (f.trans (one_smul _ x).symm), one_smul] at t
  have s : SemiconjBy ε (ad L ℂ a) (ε * ad L ℂ a) := by rw [SemiconjBy, mul_assoc, ← c.eq, ← mul_assoc, e]
  rw [show ε * _ + (1 - ε) = Polynomial.aeval (ε * ad L ℂ a) P by
      rw [t, t (ε * _), ← mul_assoc, ← (semiconj_by_aeval s _).eq, mul_add, mul_assoc, mul_one]; abel,
    matrix_complexity, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  exact Set.ncard_image_le (finite_spectrum _)
theorem mem_extended_span_iff {V : RootCorootAxioms n} {a : complex_coordinate_condition n ℂ} : a ∈ exists_spanning_field_generators L (exists_uniform_bound_of_small_sq_integral V) ↔ a ∈ exists_uniform_bound_of_small_sq_integral (exists_spanning_field_generators L V) := by
  refine ⟨fun h => mem_cell_iff_scaled_bounds.2 fun φ => Submodule.mem_iInf _ |>.2 fun x => Submodule.mem_iInf _ |>.2 fun m => ?_, fun h =>
    Submodule.span_le.2 ?_ h⟩
  · have := mem_cell_iff_scaled_bounds.1 (neg_mem (mem_normalizer_iff_1.1 h (Rat.castHom ℂ ∘ x) (Submodule.subset_span ⟨x, m, rfl⟩))) φ
    rw [← ad_mul_vec_eq_neg_swap, ← map_matrix_ad] at this
    exact (congrArg (· ∈ V) (funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def])).mp this
  · rintro _ ⟨a, p, rfl⟩
    refine mem_normalizer_iff_1.2 (Submodule.span_le (p := (exists_uniform_bound_of_small_sq_integral V).comap (mulVecLin _)).2 ?_)
    rintro _ ⟨b, q, rfl⟩
    exact Submodule.subset_span ⟨_, mem_normalizer_iff_1.1 p b q, (map_matrix_mul_vec (Rat.castHom ℂ) _ b).trans (by rw [map_matrix_ad]; rfl)⟩
theorem matrix_bounds_of_pow {l m : ℕ} [Fact l.Prime] {g : transform_compatible n ℚ_[l]} {a} (h : RationalMatrixFamilyBounds L (g ^ m) a) (o : 0 < m) : RationalMatrixFamilyBounds L g a :=
  h.elim fun j h => ⟨m * j, mul_pos o h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
end
theorem idempotent_bound_of_isometry (homogeneous_relation_matrix : intermediate_field_condition_10) {n l : ℕ} [Fact l.Prime] (L : IntegralLieBracket n) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (κ : ℚ_[l] →+* F)
    {ν : AbsoluteValue F ℝ} (c : ∀ x, ν (κ x) = ‖x‖) {ε : transform_compatible n F} (e : ε * ε = ε) (𝒯 : Submonoid (transform_compatible n ℚ_[l])) {m}
    (h : ∀ g ∈ 𝒯, Commute ε (g.map κ) ∧ (spectrum F (ε * g.map κ + (1 - ε))).ncard ≤ m) :
    ∀ A ∈ Submodule.span F {A | ∃ g ∈ 𝒯, ∃ a, RationalMatrixFamilyBounds L g a ∧ A = ε * ad L F (κ ∘ a)}, (spectrum F A).ncard ≤ m := fun A p => by
  let := ν.toNormedField
  replace c := (AddMonoidHomClass.isometry_of_norm κ c).continuous
  refine homogeneous_relation_matrix F n m ⟨⟨(fun g : transform_compatible n ℚ_[l] => ε * g.map κ + (1 - ε)) '' 𝒯, ?_⟩, 1, one_mem 𝒯, by simp⟩ (fun j => κ (l ^ j))
    (fun j => (map_ne_zero κ).2 (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)))
    (map_zero κ ▸ (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one))
    (by rintro _ ⟨g, a, rfl⟩; exact (h g a).2) A (Submodule.span_mono ?_ p)
  · rintro _ _ ⟨g, a, rfl⟩ ⟨g', b, rfl⟩
    exact ⟨g * g', mul_mem a b, by simp only [idempotent_extension_mul e (h g a).1, Matrix.map_mul]⟩
  rintro _ ⟨g, b, a, ⟨j, -, t⟩, rfl⟩
  rw [← map_matrix_ad]
  refine ⟨_, fun i => ⟨g ^ (j * l ^ i), pow_mem b _, rfl⟩, ((((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map c)).tendsto _).comp t).congr
    fun i => ?_⟩
  have : ∀ (s : ℚ_[l]) (X : transform_compatible n ℚ_[l]), (s⁻¹ • (X - 1)).map κ = (κ s)⁻¹ • (X.map κ - 1) := fun s X =>
    Matrix.ext fun a b => by simp [one_apply, apply_ite κ]
  simp only [Function.comp, id, this, mul_smul_comm, mul_sub, mul_one]
  congr 1; abel
theorem commutator_stable_iff_exists_lie_element (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) {D : IsHypersurfacePresentation} {U y} (t : D.ultrafilter_bounded U y) (u : U ≤ D.subobject_of_weighted_submodule y) : exists_spanning_field_generators D.L (D.subobject_of_weighted_submodule y) ≤ exists_spanning_field_generators D.L (map_aeval_eq_zero_of_ker_le D U) := fun a p => by
  have b : D.subobject_of_weighted_submodule y ≤ exists_spanning_field_generators D.L U := sInf_le ⟨fun x p x' q => mem_normalizer_iff_1.2 fun b r => by
    rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (mem_normalizer_iff_1.1 p _ (mem_normalizer_iff_1.1 q b r)) (mem_normalizer_iff_1.1 q _ (mem_normalizer_iff_1.1 p b r)), mem_real_span_of_rational_duals.2 fun φ => mem_normalizer_iff_1.2 fun b r =>
      linear_map_ad_mul_vec φ y b ▸ mem_real_span_of_rational_duals.1 (t.1.2.2 b r) φ⟩
  have c : U ≤ U.comap (ad D.L ℚ a).mulVecLin := ((lie_normalizer_reduction_1 D U y).2 t).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, q, x', r, rfl⟩
    have := add_mem (mem_normalizer_iff_1.1 (b (mem_normalizer_iff_1.1 p x (u q))) x' r) (neg_mem (mem_normalizer_iff_1.1 (b (mem_normalizer_iff_1.1 p x' (u r))) x q))
    rwa [← ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel] at this))
  refine mem_normalizer_iff_1.2 (Submodule.span_le (p := (map_aeval_eq_zero_of_ker_le D U).comap (mulVecLin _)).2 ?_)
  rintro _ ⟨ω, q, x, r, rfl⟩
  exact Submodule.subset_span ⟨ω, q, _, c r, by simp only [mulVecLin_apply, mulVec_mulVec, q a]⟩
section
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} (R : PrimeAnalyticFamily C k y) {σ : BoundedAnalyticChart k} {l : ℕ} [Fact l.Prime] {ε : transform_compatible D.n ℂ} {u}
theorem valuation_matrix_aeval (h : C.GaloisLevelCompatibility σ.1 y y u) : finitary_prime_condition.TwoPointTestFunction.fin_100 (R.ϱ l σ) u := fun i j N o => by simpa [complex_linear_map_of_rational, pairing_condition_of_abs_det_le] using (R.lim σ u h l).2 N o i j
theorem uniform_bound_of_projective_generators (h : C.GaloisLevelCompatibility σ.1 y y u) : TwoPointTestFunction u (R.ϱ l σ) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    simpa [norm_sub_rev] using valuation_matrix_aeval R (l := l) h i j _ (pow_pos (Fact.out : l.Prime).pos m))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))
open finitary_prime_condition.TwoPointTestFunction in
theorem completion_limit_of_lie_relations {n : ℕ} {U : RootCorootAxioms n} {g : transform_compatible n ℚ_[l]} {u} (h : fin_100 g u) (f : FinitePrefixPermutation u U U) (i : ℚ_[l] →+* ℂ) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, g.map i *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral U :=
  span_rat_image_le (K := ℂ) (P := (exists_uniform_bound_of_small_sq_integral U).comap (g.map i).mulVecLin) fun a m => by
    have k : g *ᵥ mixed_monomial_coordinate _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (complex_coordinate_condition n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := analytic_bound_of_arithmetic_data (l := l) e
      obtain ⟨b, evr_100, blm_100⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b, evr_100, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact norm_add_le_of_ultrametric (h.exi_110 a i N p) (faithful_killing_representation (blm_100 i)) (by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])
    show g.map i *ᵥ mixed_monomial_coordinate ℂ a ∈ exists_uniform_bound_of_small_sq_integral U
    rw [map_mul_vec_mixed_coordinates]
    exact mem_cell_iff_scaled_bounds.2 fun φ => mem_rat_span_iff_forall_linear.1 k (φ.comp i.toRatAlgHom.toLinearMap)
variable {R}
theorem exists_scaled_power_log (log : polynomial_relation_condition_18) {a} (h : RationalMatrixFamilyBounds D.L (R.ϱ l σ) a) {m : ℕ} (o : 0 < m) :
    ∃ (a' : _) (q : ℚ_[l]), q ≠ 0 ∧ RationalMatrixFamilyBounds D.L (R.ϱ l (σ ^ m)) a' ∧ a = q • a' := by
  obtain ⟨a', p⟩ := (log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l (σ ^ m))).1
  obtain ⟨q, q0, e⟩ := ((log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)).2 a' (matrix_bounds_of_pow (map_pow (R.ϱ l) σ m ▸ p) o)).2.1 a h
  exact ⟨a', q, Rat.cast_ne_zero.2 q0.ne', p, e⟩
theorem scalar_of_preserves_annihilator (h_loc_23459 : valuation_condition_over_number_fields_1) (e : satisfies_hypersurface_equations D ε) {ω} (h : ω ∈ finite_scale_index.W.matrix_sequence_congruence D) : ∃ z : ℂ, z • ε = ε * com_124 ω := by
  obtain ⟨s, a, -, b, c⟩ := (h_loc_23459 D).2
  refine Submodule.mem_span_singleton.1 (Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε)).2
    (fun ε' m => Submodule.mem_span_singleton.2 ?_) (b.ge (Submodule.subset_span ⟨ω, h, rfl⟩)))
  obtain rfl | d := eq_or_ne ε ε'
  exacts [⟨1, (one_smul _ _).trans e.1.symm⟩, ⟨0, (zero_smul _ _).trans ((c ε ((a ε).2 e)).2 ε' m d).symm⟩]
theorem padic_retract_of_log_bound (homogeneous_relation_matrix : intermediate_field_condition_10) (log : polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (v : PadicComplexValuation l) (e : satisfies_hypersurface_equations D ε) {m} (h : ∀ τ ∈ K R (l ^ 2), integral_field_realization_norm_of_coords v.κ ε (R.ϱ l τ) ≤ m)
    {U} (r : ∀ x ∈ U, (fun i => (x i : ℚ_[l])) ∈ exists_simple_lie_retract l C k y) {a} (p : RationalMatrixFamilyBounds D.L (R.ϱ l σ) a) :
    ∀ b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), matrix_complexity (ε * ad D.L ℂ (v.κ ∘ a + b)) ≤ m := fun b q => by
  obtain ⟨T, hT⟩ : ∃ T : polynomial_base D.n ℂ, ∀ b, b ∈ T ↔ ε * ad D.L ℂ b ∈ Submodule.span ℂ {A | ∃ g ∈ (K R (l ^ 2)).toSubmonoid.map (R.ϱ l),
      ∃ a, RationalMatrixFamilyBounds D.L g a ∧ A = ε * ad D.L ℂ (v.κ ∘ a)} :=
    ⟨Submodule.comap (LinearMap.mulLeft ℂ ε ∘ₗ matrix_to_derivation_polynomial D.L ℂ) _, fun _ => Submodule.mem_comap⟩
  have cont_diff_at_smul_fderiv_apply : ∀ (c : ℚ_[l]) (x : complex_coordinate_condition D.n ℚ_[l]), v.κ ∘ (c • x) = v.κ c • v.κ ∘ x := fun c x => funext fun _ => map_mul _ _ _
  have t1 : ∀ σ a, RationalMatrixFamilyBounds D.L (R.ϱ l σ) a → v.κ ∘ a ∈ T := fun σ a p => by
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (congruence_index_ne_zero_and_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 σ
    obtain ⟨a', q, -, p', e'⟩ := exists_scaled_power_log log p o
    rw [e', cont_diff_at_smul_fderiv_apply]
    exact T.smul_mem _ ((hT _).2 (Submodule.subset_span ⟨_, ⟨_, w, rfl⟩, a', p', rfl⟩))
  have t2 : ∀ ω ∈ finite_scale_index.W.matrix_sequence_congruence D, ∀ b ∈ T, com_124 ω *ᵥ b ∈ T := fun ω c b m => by
    obtain ⟨z, f⟩ := scalar_of_preserves_annihilator h_loc_23459 e c
    rw [hT, ad_mul_vec_of_commute (z := com_124 ω) (period_growth_of_dual_coordinates (Rat.castHom ℂ) c), ← mul_assoc, ← f, smul_mul_assoc]
    exact Submodule.smul_mem _ z ((hT b).1 m)
  have matrix_submodule_bound_combined : ∀ x ∈ exists_simple_lie_retract l C k y, v.κ ∘ x ∈ T := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨ω, c, u, g, a, ⟨τ, f, w⟩, s, p, rfl⟩ := m
      rw [finitary_prime_condition.MatrixAction.map_matrix_mul_vec, complex_linear_map_eq_complexification]
      exact t2 ω c _ (t1 ⟨τ, mem_stabilizer_iff_1.2 f⟩ a (by rwa [← tendsto_nhds_unique s (uniform_bound_of_projective_generators R (σ := ⟨τ, mem_stabilizer_iff_1.2 f⟩) w)]))
    | zero => rw [show v.κ ∘ (0 : complex_coordinate_condition D.n _) = 0 from funext fun _ => map_zero v.κ]; exact T.zero_mem
    | add x z _ _ p q => rw [show v.κ ∘ (x + z) = v.κ ∘ x + v.κ ∘ z from funext fun _ => map_add v.κ _ _]; exact T.add_mem p q
    | smul c x _ p => rw [cont_diff_at_smul_fderiv_apply]; exact T.smul_mem _ p
  have integral_base_of_positive_level : map_aeval_eq_zero_of_ker_le D U ≤ (T.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) := Submodule.span_le.2 (by
    rintro _ ⟨ω, c, x, m, rfl⟩
    change Rat.castHom ℂ ∘ _ ∈ T
    rw [finitary_prime_condition.MatrixAction.map_matrix_mul_vec, show Rat.castHom ℂ ∘ x = v.κ ∘ (fun i => (x i : ℚ_[l])) from funext fun _ => (map_ratCast v.κ _).symm]
    exact t2 ω c _ (matrix_submodule_bound_combined _ (r x m)))
  exact idempotent_bound_of_isometry homogeneous_relation_matrix D.L v.κ v.nm e.1 _ (by rintro _ ⟨g, w, rfl⟩; exact ⟨commute_of_congruence_kernel v.κ log w e, h g w⟩) _
    ((hT _).1 (T.add_mem (t1 σ a p) (Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact integral_base_of_positive_level m) q)))
end
variable {S : DerivationEmbeddingInvariance}
theorem valuation_condition_of_local_tests (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (homogeneous_relation_matrix : intermediate_field_condition_10) (mul_le_small_rpow : number_field_prime_condition) (log : polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion) (clear_denominators_of_polynomial_relation : integer_kernel_valuation_condition) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (prime_ideal_matrix_lift : bounded_product_of_adjoint_comparison)
    (h_loc_12126 : Ext S → number_field_valuation_bound_9 S) : place_condition_of_ext_and_valuation S := fun x rk D U₀ s => by
  obtain ⟨r₀, _, r2, exi_138⟩ := x.transcendence_basis_specialization_step.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, transcendence_basis_specialization_step⟩ := x.transcendence_basis_specialization_step.2.1 D (admissible_of_hypersurface_root s) r₀ r2
  obtain ⟨c₁, g_of_lefschetz_and_symmetric_operators⟩ := x.ar.2.2.2.1 D
  obtain ⟨c₂, id⟩ := clear_denominators_of_polynomial_relation D
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, r₀, ζ, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators y k η hi hh
  have deformed_anticommutator : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i blm_100 par_102 def_100 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (abs_add_abs_le_pow_succ deformed_anticommutator r1 ((Real.log_le_self (by positivity)).trans (nat_cast_le_self_indexed_pow deformed_anticommutator _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have projection_eq_of_bracket_eq_zero := lt_prime_of_factorial_dvd w def_100 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, transcendence_basis_specialization_step, -, ce, -⟩ := transcendence_basis_specialization_step p w y γ blm_100 (exi_138 y hi.1 hy) ((mem_level_iff_period_congruence (R := R) (by omega) mk).1 m) (by omega)
    (par_102 ▸ mem_stabilizer_iff_1.1 σ.2 _ hz) (g_of_lefschetz_and_symmetric_operators p w (mt (·.mul_right _) def_100) (par_102 ▸ mem_stabilizer_iff_1.1 σ.2)) (par_102 ▸ mk)
  obtain ⟨θ, e1, e2, spe_100, ⟨N, n1, j, power_growth_estimate_of_le_pow⟩, N', polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := ce x.ar.1
  obtain ⟨pair_eq_code_of_equality, -, d1, d2, ⟨_, -, d3⟩, -⟩ := transcendence_basis_specialization_step.frob
  have finite_of_separating_valuations : exists_positive_trace_ratio δ *ᵥ z = z := mul_vec_mem_of_generators (W := (exists_positive_trace_ratio δ).mulVecLin.eqLocus .id).2 (fun a h => (lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (d2 a h))) transcendence_basis_specialization_step.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z transcendence_basis_specialization_step.tor.1.1 θ N N' (p ^ j) spe_100.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (mul_vec_mem_of_mem_adjoin (Rat.castHom ℝ) e1) ((map_ad_intertwining (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) finite_of_separating_valuations)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_loc_23459 D).1 𝔱 δ (Submodule.ext fun b =>
      mem_matrix_centralizer_iff.trans (transcendence_basis_specialization_step.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube mixed_sum_le_cube
  have t := adjoint_transform_sub_valuation_le D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk transcendence_basis_specialization_step
  obtain ⟨W', -, invariant_period_coefficient, h_le_6298, exponent_table, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o eta_100 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast pow_bound_of_le (abs_add_abs_le_pow_succ p2 (abs_add_abs_le_pow_succ p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast polynomial_bound_by_sixth_power))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, tez_100, twm_100, analytic_tensor_entry, -⟩ := t l o
  have u := tez_100.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {com_124 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, h_loc_2805, rfl⟩ := exists_scaled_power_log log eta_100 (mul_pos c0 pair_eq_code_of_equality)
    rw [← map_matrix_ad, ad_smul_of_comm_ring]
    refine semiconj_lift_adjoin ?_ _ (mul_vec_mem_of_mem_adjoin v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l _)).2 a h_loc_2805).1 q))
    rintro _ rfl
    refine ⟨com_124 δ ^ f, pow_mem (mul_vec_mem_of_mem_adjoin (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← complex_linear_map_eq_complexification v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map analytic_tensor_entry v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => prime_ideal_matrix_lift D U y _ (uniform_bounds_of_certificates D U y ex.1).1 (mem_extended_span_iff.2 (Submodule.span_mono (Set.image_mono (commutator_stable_iff_exists_lie_element lie_normalizer_reduction_1 ex.1 ex.2.1))
    (mem_extended_span_iff.1 (mem_normalizer_iff_1.2 (mul_vec_mem_of_mem_adjoin_1 (completion_limit_of_lie_relations (valuation_matrix_aeval R mk) (x.transcendence_basis_specialization_step.2.2.2.2.1 D σ y γ _ mk (small_range_sequence_of_det hi.1)) v.κ) (map_matrix_ad v.κ a ▸ mul_vec_mem_of_mem_adjoin v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)).2 a eta_100).1)))))) (separable_minpoly_of_unit_semiconj (sep.map (f := Rat.castHom ℂ)) ((aeval_matrix_map (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (padic_retract_of_log_bound homogeneous_relation_matrix log h_loc_23459 v e (fun τ => h_loc_12126 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) eta_100 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconj_lift_adjoin (W := W.map v.κ) (𝒜 := hypersurface_bound_of_jacobian D (com_124 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (complexification_commutes_with_image v.κ twm_100 ω h).symm⟩]) π m
    have := (SeparatingLevelCoordinates.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (tez_100.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (tez_100.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 tez_100.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (congruence_index_ne_zero_and_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 pair_eq_code_of_equality) o
  rw [← pow_mul] at h
  rw [← coordinate_bound_pow_invariant i mul_le_small_rpow log (show σ ∈ K R (3 ^ 2) from top.1) e o', coordinate_bound_of_automorphism_pow i h_loc_23459 invariant_period_coefficient h_le_6298 exponent_table e, ← coordinate_bound_of_automorphism_pow v.κ h_loc_23459 tez_100 twm_100 analytic_tensor_entry e]
  obtain ⟨a', q, q0, h_loc_2805, e'⟩ := exists_scaled_power_log log eta_100 o'
  refine projected_matrix_complexity_le D.mem (map_matrix_ad v.κ a ▸ mul_vec_mem_of_mem_adjoin v.κ (Algebra.adjoin_le ?_ (representation_mem_adjoin_ad log h h_loc_2805))) (map_ad_intertwining _ (mem_level_three_of_related R l _).1.2)
    ((mem_level_three_of_related R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', ad_smul_of_comm_ring]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end finite_scale_index.integral_polynomial_hypothesis.B
