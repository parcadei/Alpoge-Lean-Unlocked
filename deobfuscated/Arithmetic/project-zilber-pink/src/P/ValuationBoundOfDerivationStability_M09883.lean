import P.FieldRangeLeOfRatiosGenerate_M73265
import P.ExistsNsmulMemLatticeSpan_M11612
import P.ExistsMonicDivisionDegreeBound_M76765

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.N
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L : ℕ} {a : OrthogonalParitySystem e L} {A : Type} [CommRing A] {U : weighted_degree e}

def parity_subring (a : OrthogonalParitySystem e L) : Subring a.R where
  carrier := {c | ∀ i, a.d i c = 0}
  mul_mem' h k i := by simp [h i, k i]
  one_mem' i := by simp
  add_mem' h k i := by simp [h i, k i]
  zero_mem' i := map_zero _
  neg_mem' h i := by simp [h i]
theorem valuation_bound_of_derivation_stability {z} (h : z ∈ U.FilteredRationalSection) : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp h
theorem exists_adic_lifting_threshold (w : automorphic_norm_condition_1) : X.IntegralMatrixHypotheses X.PrimeAdicLiftingHypotheses := X.exists_adic_lifting_threshold finite_scale_index.SelfAdjointLieProjection.lie_projection_bound_mono finite_scale_index.SelfAdjointLieProjection.linear_differential_operator_identity finite_scale_index.SelfAdjointLieProjection.exists_congruent_lift_of_small_coordinates finite_scale_index.SelfAdjointLieProjection.projection_inverse_identities w
variable (ha : a ∈ e.𝒜 L)
include ha
theorem differential_span_of_derivation_stability (h : IsHausdorff (differential_lie_comparison_reindex p A) A) (x : a.R →+* A) (δ : DualDerivationBasis A) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  let ⟨_, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha; (finite_scale_index.SelfAdjointLieProjection.local_condition_of_mem_1 (MonotoneOrbitBounds.affine_relations_of_lift e ha l)).value_direct_sum_ge_log_card pm δ f
theorem annihilate_creation_prod_of_vanish (x : a.R →+* U.S) {c} (h : ∀ i, a.d i c = 0) (δ : DualDerivationBasis U.S) : δ (x c) = 0 :=
  (differential_span_of_derivation_stability ha U.pad.2.toIsHausdorff x δ c).trans (by simp [h])
theorem galois_power_series_condition {n ε z} (h : val_166 U (n := n) ε z) (x : a.R →+* U.S) {i} {y y' : U.S →+* e.w.V} (u : y (ε i) = 1) (u' : y' (ε i) = 1)
    (j : y'.comp U.j = y.comp U.j) {s E} (o : a.power_series_evaluation_condition (y.comp x) s E) : ∃ s E, a.power_series_evaluation_condition (y'.comp x) s E :=
  a.ex _ _ s E o fun _ k => (h.at u' (annihilate_creation_prod_of_vanish ha x k)).trans (j ▸ (h.at u (annihilate_creation_prod_of_vanish ha x k)).symm)
theorem split_frame_polynomial_bound (κ : X.PrimeAdicLiftingHypotheses e) (e1 : analytic_polynomial_family_condition_2) (inc : ∀ (A : Type) [CommRing A] [IsDomain A] (g : transform_compatible _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
    Lie.ProductFieldAutomorphism e.H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring F) → integral_transform_condition e.H g) {φ k} (l : integral_matrix_polynomial_bound.Lift a φ)
    (I : complex_power_series_subring a U φ k) (u) (map_partial_sum : I.c.G = bounded_bilinear_relation_complexity p e.H e.μ U.S * u) : integral_transform_condition e.H u := by
  obtain ⟨u', a', -, e'⟩ := I.ok.2.2
  obtain rfl := bilinear_left_cancel U.pad.1 (map_partial_sum.symm.trans e')
  obtain ⟨ist_101, -, -, _, ⟨Y, t, rfl⟩, cm⟩ := I.fr
  obtain ⟨distinguished_group_element, mixed_anticommutator_eq_scaled_delta⟩ := κ.projection_congruent_one ha (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv U.pad) t.1 (X.matrix_lift_of_local_data t)
  refine ⟨a'.1, fun F _ f => ?_⟩
  obtain ⟨𝔪, m1, dot_product_singleton_words⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨z, s, rfl⟩ := (e1 p _ _ U (exists_nonarchimedean_approximation κ.exists_bounded_degree_coefficients _)).2.2.1 𝔪 m1
  have eval_complexity_bound : ∀ {A : Type} [CommRing A], comm_ring_condition p A → (p : A) ∈ (⊥ : Ideal A).jacobson := fun h => (h.2.le_jacobson_bot _) pm
  have iY := inc _ _ (eval_complexity_bound κ.ad_mul_vec_decomposition) (map_aeval_matrix distinguished_group_element z).1 _ (residue _) (by
    rw [show (Y.map z).map (residue _) = (1 : transform_compatible _ _).map ((residue _).comp z) from Matrix.ext fun i j =>
      Ideal.Quotient.eq.2 (map_sub z _ _ ▸ κ.maximal_ideal_eq_span_prime.ge (pow_le_restrict_scalars z pm (mixed_anticommutator_eq_scaled_delta i j))), Matrix.map_one _ (map_zero _) (map_one _)]
    exact one_mem _)
  let τ := e.w.V.subtype.comp e.ι
  have valuation_int_eq_one_of_not_dvd_1 := inc _ _ (eval_complexity_bound κ.ad_mul_vec_decomposition) (map_aeval_matrix a' z).1 ℂ τ (by
    obtain ⟨g, hg, eg⟩ := e.integral_matrix_bound_data.inr L a ha φ ((e.ι.comp z).comp I.x) l
    obtain ⟨-, -, g', hg', h_loc_561⟩ := κ.rel ℂ ⊤ τ (fun _ => trivial) _ (ist_101.2 ℂ (τ.comp z))
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.prod_vars_is_homogeneous.ne_zero
    have v := congrArg (·.map (τ.comp z)) cm
    simp only [map_partial_sum, Matrix.map_mul, map_canonical_polynomial] at v
    have t : e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ (Units.mk0 _ p0) * bounded_bilinear_relation_complexity p e.H e.μ ℂ = (p : ℂ) • 1 := by
      rw [multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, bounded_bilinear_relation_complexity, diagonal_mul_diagonal, smul_one_eq_diagonal]
      refine congrArg _ (funext fun i => ?_)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit i)).2),
        ← zpow_add₀ p0, add_sub_cancel, zpow_one]
    have hT : e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ (Units.mk0 _ p0) ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ) :=
      Submonoid.mem_sup_left (S := growth_subalgebra.T e.H ⊤) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)
    convert mul_mem hT
      (mul_mem (mul_mem (ist_101.2 ℂ ((τ.comp z).comp I.c.φ)) (mul_mem (iY.2 ℂ τ) hg)) hg') using 1
    refine smul_right_injective _ p0 ?_
    simp only []
    rw [← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← eg]
    refine Eq.trans ?_ (congrArg (fun s => _ * (s * g')) v)
    rw [mul_assoc, h_loc_561, mul_one, ← mul_assoc, t, smul_one_mul]
    rfl)
  have := RingHom.ker_isPrime f
  exact (inc (U.S ⧸ RingHom.ker f) _ (Ideal.mem_jacobson_bot.2 fun r => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simpa using (Ideal.mem_jacobson_bot.1 (eval_complexity_bound U.pad) r).map (mk (RingHom.ker f))) (map_aeval_matrix a' (mk (RingHom.ker f))).1 _
    (Ideal.Quotient.lift _ ((residue _).comp z) fun _ v => (residue_eq_zero_iff _).2 (κ.maximal_ideal_eq_span_prime.ge (dot_product_singleton_words v))) (valuation_int_eq_one_of_not_dvd_1.2 _ (residue _))).2 F f.kerLift
omit ha

theorem o097893 (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (el : polynomial_integrality_principle) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (eps : mv_polynomial_integrality_condition_1) (e1 : analytic_polynomial_family_condition_2) (e2 : ratio_multiplier_analytic_polynomial_condition) (spe_100 : mv_polynomial_integrality) (inc : growth_group_specialization_invariance) (exists_filtered_evaluation : integral_polynomial_condition_7) (integrality_of_matrix : integral_polynomial_condition_36) : mul_pair_matrix_eq_mul_single :=
  ((exists_adic_lifting_threshold exists_bounded_degree_coefficients).eve_100 ((X.integral_matrix_of_top_bound inc).eve_100 ((X.integral_matrix_of_top_bound exists_filtered_evaluation).eve_100 (X.integral_matrix_of_top_bound integrality_of_matrix)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, exists_filtered_evaluation⟩, _, integrality_of_matrix⟩ M scaled_observable_family a ha => by
  classical
  have w := exists_nonarchimedean_approximation exists_bounded_degree_coefficients e.toLoc
  obtain ⟨-, -, coordinate_condition_comp, -, exists_uniform_bound_of_bounded_displacement, -, exists_injective_matrix_extension, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
  obtain ⟨B, y, matrix_condition_of_principal_part, b⟩ := polynomial_sum_range_bound (W := e.W) eval_eq_zero_of_aeval_eq_zero_of_indep w.1 ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ a.exists_unique_adic_variable_lift
  obtain ⟨n, ε, z, h⟩ := algebraic_relation_of_cofinite_specializations w e1 e2 spe_100 B
  have shifted_commutator_sandwich_eq_zero : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (differential_lie_comparison_reindex p A) A → PeriodGrowthBounds A → ∀ c ∈ parity_subring a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (exists_independent_subfamily_span_eq h.1 q v).elim fun i t => ⟨_, (h.at t (annihilate_creation_prod_of_vanish ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => shifted_commutator_sandwich_eq_zero _ _ x coordinate_condition_comp.2 period_growth_of_domain_1 c k, fun A _ j x P q => shifted_commutator_sandwich_eq_zero A j x P.2 (period_growth_of_prime P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.power_series_evaluation_condition ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (matrix_condition_of_principal_part i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨h_loc_13854, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact galois_power_series_condition ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((period_growth_of_domain_1.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.sec_103 v).trans j).trans (valuation_bound_of_derivation_stability (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, unflatten_column⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι h_loc_13854 coordinate_condition_comp.2
      obtain ⟨i₀, t⟩ := exists_independent_subfamily_span_eq h.1 period_growth_of_domain_1 v₀
      have t : ∀ c ∈ parity_subring a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (annihilate_creation_prod_of_vanish ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ parity_subring a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.germ_rigidity_of_local_constancy w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.integral_matrix_bound_data.phi _ a ha).1) κ.has_lift exists_uniform_bound_of_bounded_displacement.1 h (parity_subring a) (fun _ => annihilate_creation_prod_of_vanish ha y)
            (fun c k i => a.aeval_mem_span_of_quotient_span.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := loc_embedding_injective _ (q.trans (t c m))
        refine ((is_unit_of_not_dvd w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (annihilate_creation_prod_of_vanish ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.sec_103 r).symm⟩, fun r' ⟨q, q'⟩ => u _ (unflatten_column _ ⟨q, (h1.sec_103 _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := algebraic_relation_of_cofinite_specializations w e1 e2 spe_100 U
    obtain ⟨i, t⟩ := exists_independent_subfamily_span_eq h.1 (period_growth_of_prime c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (valuation_bound_of_derivation_stability (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (annihilate_creation_prod_of_vanish ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : SurjectiveParabolicLieEndomorphism B U π := ⟨j, fun i => (congrArg π (matrix_condition_of_principal_part i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) coordinate_condition_comp.2 (u.map e.ι)
    obtain ⟨r, prime_condition_of_exponent_one, k⟩ := up coordinate_condition_comp.2 el eps w e1 spe_100 (fun c m => (X.exists_span_pow_le_span _ coordinate_condition_comp.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (exists_injective_matrix_extension c).imp fun _ => (X.homogeneous_relation_matrix _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using prime_dvd_map ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, finset_condition_4, u'⟩ := e.integral_matrix_bound_data.specialization_norm_condition M scaled_observable_family a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (is_unit_of_congruent coordinate_condition_comp.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp prime_condition_of_exponent_one) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.sec_103 _).trans (valuation_bound_of_derivation_stability s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ coordinate_condition_comp.2
    obtain ⟨z', rfl⟩ := k ζ j' (is_unit_of_congruent coordinate_condition_comp.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.sec_103 _).symm.trans j', finset_condition_4, h2.map z'⟩
  · have ok := MonotoneOrbitBounds.affine_relations_of_lift e ha l
    obtain ⟨I, rfl⟩ := (exists_filtered_evaluation _ _ _ ok _ rfl _ U w κ.has_lift).1 x nb.1 hu
    exact integrality_of_matrix _ _ _ ok _ rfl _ U w κ.has_lift I k (split_frame_polynomial_bound ha κ e1 inc l I)

end finite_scale_index.period_coordinate_list.N
