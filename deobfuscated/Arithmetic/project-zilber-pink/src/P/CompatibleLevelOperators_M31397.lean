import P.BlockMemLieAlgebraIff_M26327
import P.ValuationBoundOfCanonicalData_M31161

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.Y
open Matrix K A MvPowerSeries
open BoundedLieFiltration (map_aeval_matrix eval_fixed_of_mem analytic_at_det_of_entries siegel_arithmetic_action_mul one_action_witt_lift induced_homology_map map_weighted_eval_sum_iff map_canonical_polynomial)
open MonotoneOrbitBounds (PrimeAdicLiftingHypotheses self_adjoint_lie_projection_map self_adjoint_projection_replace map_span_nat_cast_le exists_adic_divided_powers affine_relations_of_lift exists_lift_of_mem)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p M N L L' : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {y y' z z' : complex_coordinate_condition D.n ℝ} {α β : transform_compatible D.n ℚ}
  {u u' v v' κ : transform_compatible D.n (EventuallyRingHom p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : AnalyticLocalSection e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
theorem power_series_evaluation_comp (h3 : 3 < p) (l : 3 ∣ L) {c : AnalyticLocalSection e.w 𝒞 e.s L'} {η g x E} (o : integral_matrix_polynomial_bound.Over a c η g 1) (h : a.power_series_evaluation_condition x y E) :
    c.power_series_evaluation_condition (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E₁, E', h1, h2, q⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, transform_single_one, Matrix.mul_one, ← power_series_evaluation_unique h3 l h h1] at q
  rwa [trace_one_ne_zero_of_finite_extension, q] at h2
theorem ranked_height_criterion : e.w.theta_ratio_frobenius_congruence e.v.σ := fun x m => e.toLoc.weight_lt_of_boundary_bound.2 ((e.v.fr x).2 ((e.valuation_le_pow_of_mem_pow x).1 m))
variable (τ' ι u) in
structure CompatibleLevelOperators : Prop where
  m : a ∈ e.𝒜 L ∧ b ∈ e.𝒜 L
  u0 : ∃ y y', fraction_generator_prime_residue_condition 𝒞 y y' u e.v.σ
  t : ∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c
  Φ : ∀ φ φ', integral_matrix_polynomial_bound.Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (e.Φ b φ').map ι = e.Φ a φ
  on : ∀ x y E y' v, a.power_series_evaluation_condition x y E → fraction_generator_prime_residue_condition 𝒞 y y' v e.v.σ → matrix_congruent_at_level L v u → ∃ E', b.power_series_evaluation_condition ((τ'.comp x).comp ι.toRingHom) y' E' ∧
    ∃ c ∈ e.𝒜 3, ∃ z, c.power_series_evaluation_condition z y E ∧ c.power_series_evaluation_condition (τ'.comp z) y' E'
theorem map_coefficient_eq (g : transform_compatible e.s.N e.K) : (e.C g).map e.v.σ = e.C (g.map e.σ) := Matrix.ext fun _ _ => (e.hK.1 _).symm
theorem map_twisted_mul_iterate (b h : transform_compatible e.s.N e.K) : (e.twisted_mul_iterate b N h).map e.σ = e.twisted_mul_iterate (b.map e.σ) N (h.map e.σ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.twisted_mul_iterate, Loc.twisted_mul_iterate, Matrix.map_mul, ih]
theorem map_mem_growth_subalgebra_1 {Λ S} (s : S = ⊤ ∨ S = e.W.toSubring) {g : transform_compatible e.s.N e.K} (h : g ∈ growth_subalgebra.G e.H Λ S) : g.map e.σ ∈ growth_subalgebra.G e.H Λ S :=
  kernel_quotient_map two_ne_zero.isUnit e.σ.toRingHom (by
    rcases s with rfl | rfl
    exacts [fun _ _ => trivial, fun a h => (e.valuation_ring_endomorphism ⟨a, h⟩).2]) le_rfl h
theorem map_congruences {Λ b h G} (w : e.CompatibleLieCongruences Λ b h G) : e.CompatibleLieCongruences Λ (b.map e.σ) (h.map e.σ) (G.map e.valuation_ring_endomorphism) := ⟨map_mem_growth_subalgebra_1 (.inl rfl) w.1, eventually_comap_eq w.2.1 _, by
  have := congrArg (·.map e.σ.toRingHom) w.2.2
  simp only [Matrix.map_mul, matrix_map_smul, map_natCast] at this
  exact this⟩
theorem eval_rename_map_eq {j : e.W →+* A} {s : A →+* A} {σ : e.W →+* e.W} (c : (s.comp j).comp σ = j) (x x' Γ) (f : RankedValueSpace.Bou_100 e b b') :
    s (val e a a' j x x' Γ (MvPolynomial.rename (Sum.map ι (Sum.map ι' id)) (MvPolynomial.map σ f))) =
      val e b b' j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) f := by
  rw [val, val, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, c]
  exact congrArg (MvPolynomial.eval₂ j · f) (funext (by rintro (_ | _ | _) <;> rfl))
theorem prime_condition_map_embedding (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (bij : Function.Bijective e.valuation_ring_endomorphism) {r : BoundedProductRing e.toLoc} {Λ b h h' G G' Γ} (o : lifted_matrix_congruence e.toLoc r Λ N b h h' G G' Γ) :
    lifted_matrix_congruence e.toLoc r Λ N (b.map e.σ) (h.map e.σ) (h'.map e.σ) (G.map (MvPowerSeries.map e.valuation_ring_endomorphism)) (G'.map (MvPowerSeries.map e.valuation_ring_endomorphism))
      (Γ.map (MvPowerSeries.map e.valuation_ring_endomorphism)) := by
  obtain ⟨G₀, G₀', γ, w, w', q, pr, ⟨g₀, α, α', β, β', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩, n, n'⟩ := o
  have c := exists_uniform_bound_of_small_sq_integral zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous r.exists_uniform_valuation_bound_of_is_algebraic.1
  generalize hs : MvPowerSeries.map e.valuation_ring_endomorphism = s at c ⊢
  have polynomial_scale_index : ∀ g : transform_compatible e.s.N e.W, (g.map e.valuation_ring_endomorphism).map C = (g.map C).map s := fun g => by
    rw [← hs]; exact Matrix.ext fun i j => (map_C e.valuation_ring_endomorphism (g i j)).symm
  have hh : ∀ {G : transform_compatible e.s.N (BasePointFreeForms 1 e.W)}, (p : BasePointFreeForms 1 e.W) ∣ exists_open_root_multiplicity_bound e.H e.μ (G.map s) → (p : BasePointFreeForms 1 e.W) ∣ exists_open_root_multiplicity_bound e.H e.μ G := fun {G} d => by
    have := map_dvd (MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom) (dvd_trans d (dvd_of_eq
      (show exists_open_root_multiplicity_bound e.H e.μ (G.map s) = s (exists_open_root_multiplicity_bound e.H e.μ G) from (s.map_det _).symm)))
    rwa [map_natCast, ← hs, show ∀ f, MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom (MvPowerSeries.map e.valuation_ring_endomorphism f) = f
      from fun f => MvPowerSeries.ext fun i => (RingEquiv.ofBijective _ bij).symm_apply_apply _] at this
  have k : ∀ k ∈ ({α, α', β, β'} : Set _), valuation_transform_condition e.H Λ (k.map s) ∧ (k.map s).map constantCoeff = 1 := fun k m =>
    ⟨map_aeval_matrix (a2 k m).1 s, by rw [← supported_monomial_degree_bound e.valuation_ring_endomorphism, ← (a2 k m).2, ← hs]; rfl⟩
  refine ⟨_, _, γ.map e.valuation_ring_endomorphism, map_congruences w, map_congruences w', ?_, ⟨⟨eventually_comap_eq pr.wn.1 _, eventually_comap_eq pr.wn.2 _⟩, padic_subfield_map pr.up _, map_of_intertwining pr.adjoint_commutator_estimate _ rfl⟩,
    ⟨g₀.map e.valuation_ring_endomorphism, α.map s, α'.map s, β.map s, β'.map s, by rw [a1, Matrix.map_mul, map_canonical_polynomial], ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun d => n (hh d), fun d => n' (hh d)⟩
  · have := congrArg (·.map e.σ.toRingHom) q
    simp only [Matrix.map_mul, matrix_map_smul, map_natCast, map_pow] at this
    exact this
  · rintro _ (rfl | rfl | rfl | rfl) <;> exact k _ (by simp)
  · rw [polynomial_scale_index, ← Matrix.map_mul, a3, Matrix.map_mul]
  · rw [polynomial_scale_index, ← map_canonical_polynomial s, ← Matrix.map_mul, ← Matrix.map_mul, le_one_sub_inv_mul, Matrix.map_mul (L := _ * _)]
  · rw [iterate_two_pow_le_ack, polynomial_scale_index, local_number_field_estimate s c, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_canonical_polynomial, map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix (a2 β (by simp)).1 _))]
  · rw [polynomial_scale_index, ← Matrix.map_mul, iterate_ack_le_higher_ack, Matrix.map_mul]
  · rw [polynomial_scale_index, a7, Matrix.map_mul]
section
variable (K : PrimeAdicLiftingHypotheses p e.H e.μ ⊤) (T : CompatibleLevelOperators u τ' ι)
include T
theorem CompatibleLevelOperators.image_kernel_factorizations (φ φ' i) : differential_transform_compatible e.H (e.exi_103 a φ) (e.exi_103 b φ') (a.d i) (.id _) ι.toRingHom (1 : transform_compatible _ _)⁻¹ := by
  rw [differential_transform_compatible, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : transform_compatible _ a.R).map (a.d i) = 0 from Matrix.ext fun k l => by
    rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (T.t j).1.symm (funext fun c => ((T.t j).2 c).symm))
include K
theorem CompatibleLevelOperators.lie_projection_bound_mono (P : comm_ring_condition p A) {x x' Y} (h : matrix_lift_condition a (Ideal.span {(p : A)}) x x' Y) :
    matrix_lift_condition b (Ideal.span {(p : A)}) (x.comp ι.toRingHom) (x'.comp ι.toRingHom) Y := fun φ₀ => by
  obtain ⟨φ, l⟩ := exists_lift_of_mem e T.m.1
  obtain ⟨φ', l'⟩ := exists_lift_of_mem e T.m.2
  have := pull K (affine_relations_of_lift e T.m.1 l) K (affine_relations_of_lift e T.m.2 l') one_action_witt_lift (T.image_kernel_factorizations φ φ') (exists_adic_divided_powers K.hp.1 K.hp.2 P) (h φ).1 (h φ)
  rw [supported_monomial_degree_bound, supported_monomial_degree_bound, inv_one, Matrix.one_mul, Matrix.mul_one] at this
  exact self_adjoint_projection_replace this _ _
theorem CompatibleLevelOperators.pro_100 (P : comm_ring_condition p A) {φ : A →+* A} (l : Lift p φ) {G x k} (h : matrix_endomorphism_condition a φ G x k) : matrix_endomorphism_condition b φ G (x.comp ι.toRingHom) k := by
  obtain ⟨φ₀, l₀, h⟩ := h
  have q : ∀ f, ι (((ι.symm.toRingHom.comp φ₀).comp ι.toRingHom) f) = φ₀ (ι f) := fun f => ι.apply_symm_apply _
  generalize (ι.symm.toRingHom.comp φ₀).comp ι.toRingHom = φ' at q
  have l' : integral_matrix_polynomial_bound.Lift b φ' := fun f => by
    have := map_span_nat_cast_le ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l₀ (ι f)))
    rwa [← q, ← map_pow, ← map_sub, show ∀ f, ι.symm.toRingHom (ι f) = f from ι.symm_apply_apply] at this
  have o := affine_relations_of_lift e T.m.1 l₀
  have := invariant_siegel_family_comp K o K (affine_relations_of_lift e T.m.2 l') one_action_witt_lift (T.image_kernel_factorizations φ₀ φ') MonotoneOrbitBounds.ring_bifiltration_one ⟨1, (show ι.toRingHom.comp φ' = φ₀.comp ι.toRingHom from RingHom.ext q) ▸
    K.tendsto_of_flat_valuation_transfer (affine_relations_of_lift e T.m.2 l') (exists_adic_divided_powers K.hp.1 K.hp.2 o.pad.1) _, ((Matrix.one_mul _).trans (T.Φ φ₀ φ' l₀ q)).symm⟩
    ((Matrix.mul_one _).trans (by rw [supported_monomial_degree_bound, Matrix.one_mul]; rfl)) le_rfl P l h
  exact ⟨φ', l', by rwa [supported_monomial_degree_bound, Matrix.mul_one] at this⟩
end
variable (h3 : 3 < p) (G : PairedRepresentationBounds e e.v.σ τ')
include G
theorem valuation_endomorphism_commutes : τ'.comp e.ι = e.ι.comp e.valuation_ring_endomorphism := RingHom.ext fun _ => Subtype.ext ((G.co _).trans (e.hK.1 _).symm)
theorem exists_witt_matrix_extension (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (K : PrimeAdicLiftingHypotheses p e.H e.μ ⊤) (T : CompatibleLevelOperators u τ' ι) {r : BoundedProductRing e.toLoc} {P : WittCoordinateLift e} {h F f k} (m : fraction_generator_prime_residue_condition 𝒞 P.y y' u e.v.σ)
    (polynomial_degree_bound_1 : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (t : witt_matrix_compatibility a r P h F f k) : ∃ Q : WittCoordinateLift e, Q.a = u * P.a ∧ RationalAndLocalMatrixData e.v.σ P Q ∧ witt_matrix_compatibility b r Q (h.map e.σ)
      (F.map (MvPowerSeries.map e.valuation_ring_endomorphism)) (((MvPowerSeries.map e.valuation_ring_endomorphism).comp f).comp ι.toRingHom) (k.map (MvPowerSeries.map e.valuation_ring_endomorphism)) := by
  obtain ⟨⟨φ₀, l₀, t⟩, E, o, q⟩ := t
  obtain ⟨E', o', c, com_124, z, def_101, ist_100⟩ := T.on _ _ _ _ _ o m conjugate_period_lattice_refl
  obtain ⟨det_is_unit_1, w, m, l⟩ := m
  have z := zero_free_polydisc_iff_ring_bifiltration p 1 _ _ prod_vars_is_homogeneous r.exists_uniform_valuation_bound_of_is_algebraic.1.1 r.exists_uniform_valuation_bound_of_is_algebraic.1.2.1
  refine ⟨⟨y', u * P.a, _⟩, rfl, ⟨c, _, _, _, etale_solution_of_power_series (h := e.C (h * (k.map constantCoeff).map e.W.subtype)) com_124
    (by rw [← q]; exact polynomial_eq_self) polynomial_degree_bound_1 def_101, etale_solution_of_power_series com_124 polynomial_eq_self (mul_mem_matrix_set det_is_unit_1 polynomial_degree_bound_1) ist_100, fun f => G.co _,
    y', w, u, _, m, l, polynomial_eq_self⟩, T.pro_100 K z.2.2.1 (z.2.1 _ r.exists_uniform_valuation_bound_of_is_algebraic.1) ⟨φ₀, l₀, invariant_siegel_family_map t _ (exists_uniform_bound_of_small_sq_integral zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous r.exists_uniform_valuation_bound_of_is_algebraic.1)⟩, E', ?_, ?_⟩
  · rwa [← RingHom.comp_assoc _ e.ι, valuation_endomorphism_commutes G] at o'
  · rw [map_coefficient_eq, Matrix.map_mul]; rfl
include h3
theorem compatible_level_operators_of_equiv (c : M.Coprime p) {a : AnalyticLocalSection e.w 𝒞 e.s (3 * M)} (map_tensor_action_1 : a ∈ e.𝒜 _) (m : fraction_generator_prime_residue_condition 𝒞 y y' u e.v.σ) :
    ∃ (b : AnalyticLocalSection e.w 𝒞 e.s (3 * M)) (ι : b.R ≃+* a.R), CompatibleLevelOperators u τ' ι := by
  obtain ⟨-, w, h, l⟩ := id m
  obtain ⟨b, combine_algebra_blocks, ι, ⟨c₀, com_124, j, s, s'⟩, t⟩ := e.integral_matrix_bound_data.adic_lifting_of_twisted_difference _ τ' _ _ _ w (.inl ranked_height_criterion) G.co h a map_tensor_action_1
  have c' := (curve_point_vanishing_of_fiber_hypotheses h3).mul_left c
  have m' : 0 < 3 * M := Nat.pos_of_ne_zero fun z => (prod_vars_is_homogeneous (p := p)).ne_one (by simpa [z] using c')
  refine ⟨b, ι, ⟨map_tensor_action_1, combine_algebra_blocks⟩, ⟨_, _, m⟩, fun i => ⟨(congrArg ι (s.1 i).1).symm.trans (s'.1 i).1,
    fun c => (congrArg ι ((s.1 i).2 c)).symm.trans ((s'.1 i).2 c)⟩, e.integral_matrix_bound_data.iso _ a map_tensor_action_1 b combine_algebra_blocks c₀ com_124 ι j s s', ?_⟩
  rintro x z E z' v o ⟨-, w', h', l'⟩ q
  obtain ⟨E', o'⟩ := t x z E z' w' o h' (germ_bound_of_coordinate_lifts m' c' (conjugate_period_lattice_trans (l' _ m' c') (conjugate_period_lattice_trans q (is_symm_congr (l _ m' c')))))
  have def_101 := power_series_evaluation_comp h3 (Dvd.intro M rfl) s'.2 o
  have ist_100 := power_series_evaluation_comp h3 (Dvd.intro M rfl) s.2 o'
  rw [Units.val_one, supported_monomial_degree_bound, supported_monomial_degree_bound, Matrix.one_mul] at def_101 ist_100
  exact ⟨E', o', c₀, com_124, _, def_101, ist_100⟩
variable (fn : galois_level_hom_compatibility) (first_factor_relation_of_product : polynomial_family_property_1) (c : M.Coprime p) {a a' b b' : AnalyticLocalSection e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : CompatibleLevelOperators u τ' ι) (T' : CompatibleLevelOperators u' τ' ι') (h_arg_9792 : κ ∈ exists_subgroup_matrix_decomposition D p 3)
include fn first_factor_relation_of_product
theorem weight_orbit_of_intertwining (o : WeightReflectionOrbit e N α y) (m : fraction_generator_prime_residue_condition 𝒞 y z v e.v.σ) (m' : fraction_generator_prime_residue_condition 𝒞 (trdeg_of_independent_coordinate_polynomials α y) z' v' e.v.σ) (q : skew_adjoint_of_hermitian_contraction p β * v = v' * skew_adjoint_of_hermitian_contraction p α) :
    WeightReflectionOrbit e N β z := by
  obtain ⟨d, β₀, h_arg_7899, θ, h, c, k, k', rfl, t, h_loc_6316, s, s', q'⟩ := o
  obtain ⟨w, monodromy_sup⟩ := (e.weighted_monomial_mem.fix _ (.inl ranked_height_criterion)).2
  obtain ⟨W, exists_parity_witness, l⟩ := G.mem_level_three_of_related _ _ _ monodromy_sup
  have mem_sup_multiples_iff : fraction_generator_prime_residue_condition 𝒞 D.y₀ D.y₀ W e.v.σ := ⟨exists_parity_witness, w, monodromy_sup, l⟩
  have f := (integral_of_prime_tests t).mul ((integral_of_prime_tests e.weighted_monomial_mem.prime_power_move_estimate).pow N)
  rw [← action_iff_mul_action, q', action_iff_mul_action, fixes_residue_of_fixes_generators e.exi_138.1.2.2 f.2.2] at m'
  obtain ⟨β₁, k₁, rfl, q₁⟩ := residue_intertwining_of_congruence h3 fn k mem_sup_multiples_iff m
  obtain ⟨β₁', k₁', -, q₁'⟩ := residue_intertwining_of_congruence h3 fn k' mem_sup_multiples_iff m'
  refine ⟨d, β₁, β₁', θ, h, c, k₁, k₁', rfl, t, h_loc_6316, s, s', modulus_inj (mul_right_cancel_of_mem_fiber h3 exists_parity_witness.1 ?_)⟩
  rw [local_matrix_map_mul, local_matrix_map_mul β₁', mul_assoc, mul_assoc, q₁, ← commute_skew_adjoint h3 first_factor_relation_of_product e.toLocalSubgroupData mem_sup_multiples_iff f, ← mul_assoc, ← mul_assoc, q, q₁', mul_assoc, mul_assoc,
    ← local_matrix_map_mul, ← local_matrix_map_mul, q']
include c T T' h_arg_9792
theorem coordinate_relations_map {ξ coordinate_values Γ} (o : WeightReflectionOrbit e N α y) (t : IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ) : ∃ β z, WeightReflectionOrbit e N β z ∧
    IndicatorDecomposition e N b b' (u' * κ * u⁻¹) β z ((τ'.comp ξ).comp ι.toRingHom) ((τ'.comp coordinate_values).comp ι'.toRingHom) (Γ.map τ') := by
  obtain ⟨k, g, E, E', s, s', q⟩ := t
  obtain ⟨_, _, m₀⟩ := T.u0
  obtain ⟨_, _, m₀'⟩ := T'.u0
  have m0 : 0 < M := Nat.pos_of_ne_zero fun z => (prod_vars_is_homogeneous (p := p)).ne_one (by simpa [z] using c)
  obtain ⟨z, v, m, g1⟩ := G.polynomial_expression_bound_map_of_monomials h3 m0 c m₀ (mem_domain_of_admissible (integral_condition_of_series_eval s))
  obtain ⟨z', v', m', g2⟩ := G.polynomial_expression_bound_map_of_monomials h3 m0 c m₀' (mem_domain_of_admissible (integral_condition_of_series_eval s'))
  obtain ⟨β, h_loc_9736, rfl, w⟩ := residue_intertwining_of_congruence h3 fn k m m'
  obtain ⟨E₁, def_101, c₁, com_124, ζ, r1, r2⟩ := T.on _ _ _ _ _ s m g1
  obtain ⟨E₂, ist_100, c₂, mc', ζ', add_le_mul_add_div, mul_pow_add_sq_le⟩ := T'.on _ _ _ _ _ s' m' g2
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (prod_vars_is_homogeneous (p := p)).ne_zero)
  refine ⟨β, z, weight_orbit_of_intertwining h3 G fn first_factor_relation_of_product o m m' w, h_loc_9736, ?_, E₁, E₂, def_101, ist_100, ?_⟩
  · have i := unit_condition_iff_cartier.1 m.1.2.2
    have := conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 m₀.1.2.2) (valuation_relation_mul_left i (is_symm_congr g1))
    rw [mul_assoc, mul_inv_of_mem_fiber h3 m₀.1.1, inv_mul_of_mem_fiber h3 m.1.1, mul_one, one_mul] at this
    rw [← mul_one (skew_adjoint_of_hermitian_contraction p β), ← mul_inv_of_mem_fiber h3 m.1.1, ← mul_assoc, w]
    exact conjugate_period_lattice_trans (conjugate_period_lattice_of_intertwining i (conjugate_period_lattice_trans (valuation_relation_mul_left (fun _ => cartier_operator_and_inv m'.1) g) (conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv h_arg_9792) g2)))
      (valuation_relation_mul_left (fun _ => cartier_operator_and_inv (mul_mem_matrix_set m₀'.1 h_arg_9792)) this)
  rw [G.sg c₁ com_124 c₂ mc' _ α β ζ ζ' y z v v' E E' E₁ E₂ (((p : ℂ) ^ (2 * N))⁻¹ • Γ.map e.w.V.subtype) k r1 add_le_mul_add_div m m' w r2 mul_pow_add_sq_le
    (by rw [Matrix.smul_mul, ← q, inv_smul_smul₀ n0]), ← Matrix.smul_mul]
  refine congrArg (· * E₁) (Matrix.ext fun i j => ?_)
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, map_natCast, mul_inv_cancel_left₀ n0]
  exact (G.co _).symm
theorem subspace_weight_conjugate (bij : Function.Bijective e.valuation_ring_endomorphism) {j : e.W →+* A} {s : A →+* A} (q : s.comp j = j.comp e.valuation_ring_endomorphism) {x x' Γ}
    (h : subspace_weight e N a a' κ j x x' Γ) :
    subspace_weight e N b b' (u' * κ * u⁻¹) j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) := fun i f hf => by
  have z : e.valuation_ring_endomorphism.comp (RingEquiv.ofBijective _ bij).symm.toRingHom = .id _ :=
    RingHom.ext (RingEquiv.ofBijective _ bij).apply_symm_apply
  generalize (RingEquiv.ofBijective _ bij).symm.toRingHom = σ at z
  rw [← eval_rename_map_eq (σ := σ) (by rw [q, RingHom.comp_assoc, z]; rfl), ← map_natCast s, ← map_pow]
  refine map_dvd s (h i _ fun α y ξ coordinate_values Γ' o t => ?_)
  obtain ⟨β, y', o', t'⟩ := coordinate_relations_map h3 G fn first_factor_relation_of_product c T T' h_arg_9792 o t
  obtain ⟨w, d⟩ := hf _ _ _ _ _ o' t'
  rw [← eval_rename_map_eq (σ := σ) (by rw [valuation_endomorphism_commutes G, RingHom.comp_assoc, z]; rfl)] at d
  refine ⟨⟨e.v.σ.symm w, (e.valuation_le_pow_of_mem_pow _).2 (by rw [← G.nu, RingEquiv.apply_symm_apply]; exact (e.valuation_le_pow_of_mem_pow _).1 w.2)⟩,
    Subtype.ext (e.v.σ.injective ?_)⟩
  rw [← G.co, d]
  simp
omit h3 G fn first_factor_relation_of_product c T T' h_arg_9792
theorem prime_ideal_of_integral_selector (fn : galois_level_hom_compatibility) (first_factor_relation_of_product : polynomial_family_property_1) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (grp : even_theta_relations_condition_5) (integral_prime_of_group_and_rationality : rational_box_prime_integrality) :
    box_approximation_map_sigma := fun D 𝒞 g complexity_select_option => by
  obtain ⟨c1, -, K⟩ := MonotoneOrbitBounds.exists_adic_lifting_threshold ty nat exists_congruent_lift_of_small_coordinates _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, integral_prime_of_group_and_rationality⟩ := integral_prime_of_group_and_rationality D 𝒞 g complexity_select_option
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, ⟨k', scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩, st⟩ coordinate_field_const differential_coefficient_eval => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace integral_prime_of_group_and_rationality := fun P => (integral_prime_of_group_and_rationality p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ prod_vars_is_homogeneous (by omega) (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit)
  have h3 := K.hp.2
  simp only [pow_one] at integral_prime_of_group_and_rationality
  obtain ⟨τ', G⟩ := (local_pair_derivative_formula h3 fn grp).1
  have bij := (exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, prime_condition_map_embedding zero_free_polydisc_iff_ring_bifiltration bij 𝔞.ok⟩, rfl, rfl, ⟨_, map_mem_growth_subalgebra_1 (.inr rfl) shifted_commutator_sandwich_eq_zero, induced_homology_map mul_106 e.σ.toRingHom,
    ?_⟩, ⟨_, map_mem_growth_subalgebra_1 (.inr rfl) scaled_product_le_scaled_sq, induced_homology_map connected_invariant_open_comparison e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (integral_prime_of_group_and_rationality P P' coordinate_field_const).2.2.2.2 _ _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rwa [Matrix.map_mul] at this
  · have := (integral_prime_of_group_and_rationality Q Q' differential_coefficient_eval).2.2.2.2 _ _ card_orthogonal_set_le
    rwa [Matrix.map_mul, map_twisted_mul_iterate] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, map_tensor_action_1, ma', polynomial_degree_bound_1, h_loc_16070, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => mem_domain_of_admissible (integral_condition_of_series_eval o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => mem_domain_of_admissible (integral_condition_of_series_eval o.1))
  obtain ⟨b, ι, T⟩ := compatible_level_operators_of_equiv h3 G (c.pow_left 2) map_tensor_action_1 m
  obtain ⟨b', ι', T'⟩ := compatible_level_operators_of_equiv h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, derivation_coordinate_eq_sum, t1⟩ := exists_witt_matrix_extension G zero_free_polydisc_iff_ring_bifiltration K T m polynomial_degree_bound_1 t
  obtain ⟨Q₂, a2, deriv_eq_sub_base_value, t2⟩ := exists_witt_matrix_extension G zero_free_polydisc_iff_ring_bifiltration K T' m' h_loc_16070 t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := exists_uniform_bound_of_small_sq_integral zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous r.exists_uniform_valuation_bound_of_is_algebraic.1
  rw [map_twisted_mul_iterate, ← local_number_field_estimate _ (pow_comp_eq_comp_pow q N)] at t2
  have ψ' := subspace_weight_conjugate h3 G fn first_factor_relation_of_product (c.pow_left 2) T T' (mul_mem_matrix_set h_loc_16070 (inv_mem_matrix_set h3 polynomial_degree_bound_1)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.lie_projection_bound_mono K r.matrix_bound_of_embedding_weights.1 fun φ => self_adjoint_lie_projection_map s (ty φ) (map_span_nat_cast_le s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, local_number_field_estimate _ s1, Matrix.map_mul (f := MvPowerSeries.map e.valuation_ring_endomorphism), Matrix.map_mul (f := MvPowerSeries.map e.valuation_ring_endomorphism),
    map_weighted_eval_sum_iff (analytic_at_det_of_entries z), coordinate_bounds_map q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((integral_prime_of_group_and_rationality P P' coordinate_field_const).1 _ _ derivation_coordinate_eq_sum).1 e1, ((integral_prime_of_group_and_rationality Q Q' differential_coefficient_eval).1 _ _ deriv_eq_sub_base_value).1 e2, T.m.2, T'.m.2, a1 ▸ mul_mem_matrix_set m.1 polynomial_degree_bound_1,
    a2 ▸ mul_mem_matrix_set m'.1 h_loc_16070, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'

end finite_scale_index.RankedValueSpace.Y
