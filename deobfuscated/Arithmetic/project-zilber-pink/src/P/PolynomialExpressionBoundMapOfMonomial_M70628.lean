import P.GOfLefschetzAndSymmetricOperators_M10936
import P.MatrixBoundsOfEntrywiseApprox_M43356
import P.ExistsRationalIntertwinerOfWeightVanis_M76931
import P.ExistsIntermediateFieldWithIndepGenera_M94854

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix Complex finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.L Filter Topology
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
variable {D : IsHypersurfacePresentation} {s : HomogeneousMonomialCircuit} {E E' : DifferentialGeneratingSystem s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : transform_compatible s.s.N ℂ} {x y : complex_coordinate_condition D.n ℝ}
  {Z : complex_coordinate_condition s.s.N ℂ} {Λ : growth_subalgebra.IntegralLieBracketBasis s.l}

theorem exp_ad_and_neg_eq (Z : complex_coordinate_condition s.s.N ℂ) : ex s.H Z = scaled_matrix_intertwining (ad s.H.L ℂ Z) := by rw [ex, Ring.inverse_eq_inv', scaled_matrix_intertwining]
theorem exp_ad_cube_zero_inverse (h : ad s.H.L ℂ Z ^ 3 = 0) : SurjectiveParabolicLieEndomorphism s.H.L (ex s.H Z) ∧ ex s.H Z * ex s.H (-Z) = 1 := by
  rw [exp_ad_and_neg_eq, exp_ad_and_neg_eq, ad_neg_2]; exact ⟨parabolic_automorphism_of_ad h, scaled_matrix_mul_neg_eq_one h⟩
theorem ad_cube_eq_zero (h : wit_100 s.H s.μ Λ Z) : ad s.H.L ℂ Z ^ 3 = 0 := (pow_three _).trans ((g_of_lefschetz_and_symmetric_operators s).exi_200 h h h)
theorem cont_diff_at_transformed_operator (h : ad s.H.L ℂ Z ^ 3 = 0) (z : ℂ) : ad s.H.L ℂ (z • Z) ^ 3 = 0 := by rw [ad_smul_of_comm_ring, smul_pow, h, smul_zero]
theorem polynomial_subspace_smul_1 (h : wit_100 s.H s.μ Λ Z) (z : ℂ) : wit_100 s.H s.μ Λ (z • Z) := fun i e => h i (right_ne_zero_of_mul e)
theorem polynomial_subspace_top (h : wit_100 s.H s.μ Λ Z) : wit_100 s.H s.μ ⊤ Z := fun i e => ⟨(h i e).1, trivial⟩
theorem exists_separating_vanishing_polynomial : ex s.H (0 : complex_coordinate_condition s.s.N ℂ) = 1 := by simp [ex, ad_zero_2]
theorem zero_free_translate_iff : ZeroFreePolydisc s (ex s.H (-Z) * E) 0 x ↔ ZeroFreePolydisc s E Z x := by rw [ZeroFreePolydisc, neg_zero, exists_separating_vanishing_polynomial, Matrix.one_mul, ZeroFreePolydisc]
theorem zero_free_polydisc_zero_iff : ZeroFreePolydisc s E 0 y ↔ y ∈ D.X ∧ (∃ S, FilteredRationalSection E S) ∧ bounded_lattice_pairs_of_mem s.H.L (annihilate_creation_prod_of_vanish s) (annihilate_creation_prod_of_vanish s - E *ᵥ block_mem_lie_algebra_iff y) := by
  rw [ZeroFreePolydisc, neg_zero, exists_separating_vanishing_polynomial, Matrix.one_mul]; exact and_congr_right pairing_condition_iff_profile
theorem zero_free_polydisc_unique (a : ZeroFreePolydisc s E Z x) (b : ZeroFreePolydisc s E Z y) : x = y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := zero_free_polydisc_zero_iff.1 (zero_free_translate_iff.2 a)
  obtain ⟨k, -, v⟩ := zero_free_polydisc_zero_iff.1 (zero_free_translate_iff.2 b)
  have := congrArg (S *ᵥ ·) ((v.sta_101 lie_transform_eq.1 (h.valuation_det_le_of_span k) _).1 (v.fg_adjoin_and_is_transcendence_basis u))
  simp only [← (h.transform_intertwines_block _ _).1, sub_sub_sub_cancel_left] at this
  rw [mulVec_sub S, h.matrix_transform_bound_mono_1 m, h.matrix_transform_bound_mono_1 k, show block_mem_lie_algebra_iff x - block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (x - y) from funext fun _ => (ofReal_sub _ _).symm] at this
  exact sub_eq_zero.1 (analytic_eq_zero_of_vanishing (bounded_lattice_pairs_of_mem.wt (coordinate_condition_of_mem (connectedComponentIn_subset _ _ k)) this))
theorem zero_free_polydisc_of_bifiltration (p : ZeroFreePolydisc s E 0 y) (a : Lie.ProductFieldAutomorphism s.H.L q) (f : RingBifiltration s.H s.μ q) : ZeroFreePolydisc s (q * E) 0 y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := zero_free_polydisc_zero_iff.1 p
  obtain ⟨q', e⟩ := a.1.exists_right_inv
  have k := (bifiltration_iff_displacement_condition a.2 e).1 f
  refine zero_free_polydisc_zero_iff.2 ⟨m, ⟨_, h.algebraic_adjoin_of_dimension_gap a.2 e⟩, ?_⟩
  simpa only [mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] using
    k.add ((k.sta_101 lie_transform_eq.1 (SurjectiveParabolicLieEndomorphism.valuation_det_le_of_span a.2 e lie_transform_eq.1) _).2 (SurjectiveParabolicLieEndomorphism.up a.2 e u))
theorem exists_filtered_automorphism (p : ZeroFreePolydisc s E 0 y) (p' : ZeroFreePolydisc s E' 0 y) : ∃ q, Lie.ProductFieldAutomorphism s.H.L q ∧ RingBifiltration s.H s.μ q ∧ E' = q * E := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := zero_free_polydisc_zero_iff.1 p
  obtain ⟨-, ⟨S', h'⟩, u'⟩ := zero_free_polydisc_zero_iff.1 p'
  have k : ∀ v, E' *ᵥ S *ᵥ E *ᵥ v = E' *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, h'.ker, ← h.ker, mulVec_sub, h.eval_sum_smul_basis, sub_self]
  have e : E' * S * (E * S') = 1 := ext_iff_mulVec.2 fun z => by simp only [← mulVec_mulVec, k, h'.eval_sum_smul_basis, one_mulVec]
  have a : SurjectiveParabolicLieEndomorphism s.H.L (E' * S) := fun z => ext_iff_mulVec.2 fun v => by simp only [← mulVec_mulVec, ← h'.complex_linear_part_basis, h.as, h.eval_sum_smul_basis]
  have w := a.up e u
  rw [mulVec_sub, ← mulVec_mulVec (E *ᵥ _), k] at w
  exact ⟨_, ⟨IsUnit.of_mul_eq_one _ e, a⟩, (bifiltration_iff_displacement_condition a e).2 (by
    simpa only [sub_sub_sub_cancel_right] using u'.fg_adjoin_and_is_transcendence_basis ((u'.sta_101 lie_transform_eq.1 (h'.valuation_det_le_of_span m) _).2
      ((w.sta_101 (a.valuation_det_le_of_span e lie_transform_eq.1) (h'.valuation_det_le_of_span m) _).1 w))), ext_iff_mulVec.2 fun v =>
        (k v).symm.trans ((mulVec_mulVec _ _ _).trans (mulVec_mulVec _ _ _))⟩
theorem height_coordinates_eq_mul_vec {d α} (h : WeightedPullbackData D D d α) : SurjectiveParabolicLieEndomorphism D.L (intermediate_field_of_polynomial_hypotheses α) ∧ ∀ y, block_mem_lie_algebra_iff (trdeg_of_independent_coordinate_polynomials α y) = intermediate_field_of_polynomial_hypotheses α *ᵥ block_mem_lie_algebra_iff y := by
  rw [← show (exists_positive_trace_ratio α).map ofReal = intermediate_field_of_polynomial_hypotheses α from Matrix.ext fun i j => ofReal_ratCast _]
  exact ⟨(fib_100.Ab.product_automorphism_of_real ⟨isUnit_det_of_right_inverse (B := exists_positive_trace_ratio α⁻¹) (by rw [← matrix_transform_mul_1, mul_inv_eq_one_of_weighted_pullback h, trace_ratio_one]), hom_intertwines_ad h.2.1⟩).2,
    complexify_mul_vec_1 _⟩
theorem zero_free_polydisc_of_transform {d α} (p : ZeroFreePolydisc s E 0 y) (k : WeightedPullbackData D D d α) (e : E' * intermediate_field_of_polynomial_hypotheses α = E) : ZeroFreePolydisc s E' 0 (trdeg_of_independent_coordinate_polynomials α y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := zero_free_polydisc_zero_iff.1 p
  obtain ⟨a, b⟩ := height_coordinates_eq_mul_vec k
  have i : intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses α⁻¹ = 1 := by rw [← K.matrix_lift_mul_2, mul_inv_eq_one_of_weighted_pullback k, K.transform_single_one]
  have o : Function.Surjective (intermediate_field_of_polynomial_hypotheses α).mulVec := fun v => ⟨intermediate_field_of_polynomial_hypotheses α⁻¹ *ᵥ v, by rw [mulVec_mulVec, i, one_mulVec]⟩
  have g : ∀ v, E' *ᵥ intermediate_field_of_polynomial_hypotheses α *ᵥ v = E *ᵥ v := fun v => by rw [mulVec_mulVec, e]
  refine zero_free_polydisc_zero_iff.2 ⟨k.2.1.2 y m, ⟨intermediate_field_of_polynomial_hypotheses α * S, fun z => by rw [← mulVec_mulVec, g, h.eval_sum_smul_basis], o.forall₂.2 fun c v => by
    rw [← a.exists_integral_commutator_expansion, g, g, g, h.complex_linear_part_basis], o.forall.2 fun c z => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← a.exists_integral_commutator_expansion, g, h.as],
    o.forall.2 fun v => ?_⟩, by rwa [b, g]⟩
  have t : ∀ x, D.complex_structure_intertwine (trdeg_of_independent_coordinate_polynomials α x) *ᵥ intermediate_field_of_polynomial_hypotheses α *ᵥ v = 0 ↔ D.complex_structure_intertwine x *ᵥ v = 0 := fun x => by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, b, ← a.exists_integral_commutator_expansion]
    exact map_eq_zero_iff (intermediate_field_of_polynomial_hypotheses α).mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ i))
  rw [g, h.ker]
  exact ⟨fun c x n => by
    rw [← trace_one_ne_zero_of_finite_extension x, ← mul_inv_eq_one_of_weighted_pullback k, action_iff_mul_action, t]; exact c _ ((exists_left_inverse_pullback k).2.1.2 x n), fun c x n => (t x).1 (c _ (k.2.1.2 x n))⟩

theorem analytic_condition_of_extension (mem_of_iterate_smul_relation : N.theta_locus_cardinality_criterion) (analytic_condition_of_graded_generators : holds_after_finite_extension.differential_continuity_condition_36) : zero_free_polydisc_criterion := fun D s E y p => by
  refine ⟨fun x a => zero_free_polydisc_unique a p, fun q => zero_free_polydisc_of_bifiltration p, fun E' => exists_filtered_automorphism p, fun d α E' => zero_free_polydisc_of_transform p, fun Z h3 => ?_⟩
  obtain ⟨m, ⟨S, h⟩, u⟩ := zero_free_polydisc_zero_iff.1 p
  obtain ⟨Φ, f1, -, f2⟩ := mem_of_iterate_smul_relation D _ (mem_connectedComponentIn D.mem) y m
  have ana_103 : AnalyticAt ℂ (fun (z : ℂ) i j => lift E S (ex s.H (z • Z)) i j) 0 := analyticAt_pi_iff.2 fun i =>
    analyticAt_pi_iff.2 fun j => by
      simp only [lift, ex, ad_smul_of_comm_ring, smul_pow, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
  have symmetric_shear_conjugation : lift E S (ex s.H ((0 : ℂ) • Z)) = 1 := by rw [zero_smul, exists_separating_vanishing_polynomial, lift_one_1]
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ x, ZeroFreePolydisc s E (z • Z) x ∧ D.co D.y₀ x = Φ (lift E S (ex s.H (z • Z))) :=
    (ana_103.continuousAt.tendsto.eventually ((congrArg 𝓝 symmetric_shear_conjugation).le (f2 _ univ_mem))).mono fun z k => by
      obtain ⟨a, e⟩ := exp_ad_cube_zero_inverse (cont_diff_at_transformed_operator h3 z)
      obtain ⟨x, -, b, c⟩ := k ⟨isUnit_det_of_right_inverse (h.lift_mul_1.trans (by rw [e, lift_one_1])), h.lift_preserves_lie_automorphisms a⟩
      exact ⟨x, (h.real_pair_transform_of_vanishing u m a e).2 b, c⟩
  refine ⟨ev.choice.imp fun w k => ⟨h3, k.mono fun z => And.left⟩, fun w k => ?_⟩
  have a : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 := (f1.comp_of_eq ana_103 symmetric_shear_conjugation).congr ((ev.and k.2).mono
    fun z ⟨⟨x, b, c⟩, d⟩ => (zero_free_polydisc_unique b d ▸ c :).symm)
  obtain ⟨c, -⟩ := analytic_condition_of_graded_generators D
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, l (D.co D.y₀ x) = c.cd x := fun x n =>
    (congrArg l (c.bij.2 x n).2.2.symm).trans (LinearMap.congr_fun hl _)
  obtain rfl : w 0 = y := zero_free_polydisc_unique (zero_smul ℂ Z ▸ k.2.self_of_nhds) p
  have b : AnalyticAt ℝ w 0 := ((c.ana_103.1 _ (c.bij.2 _ m).1).comp_of_eq
    (((LinearMap.toContinuousLinearMap l).analyticAt _).comp a).restrictScalars (e _ m)).congr
      (k.2.mono fun z n => (congrArg c.pt (e _ n.1)).trans (c.bij.2 _ n.1).2.1)
  exact ⟨a, by simpa only [sub_zero] using b.differentiableAt.isBigO_sub⟩

def is_polynomial_map {N : ℕ} {ι : Type} (F : complex_coordinate_condition N ℂ → ι → ℂ) : Prop := ∀ i, (F · i) ∈ (MvPolynomial.aeval (R := ℂ) fun j (Z : complex_coordinate_condition N ℂ) => Z j).range
section
variable {N : ℕ} {ι κ : Type} {F G : complex_coordinate_condition N ℂ → ι → ℂ}
theorem is_polynomial_map.ev (h : is_polynomial_map F) (i : ι) : ∃ P, ∀ Z, MvPolynomial.eval Z P = F Z i := (h i).imp fun P e Z =>
  (MvPolynomial.comp_aeval_apply (fun j (Z : complex_coordinate_condition N ℂ) => Z j) (Pi.evalAlgHom ℂ _ Z) P).symm.trans (congrFun e Z)
theorem is_polynomial_map.const (v : ι → ℂ) : is_polynomial_map fun _ : complex_coordinate_condition N ℂ => v := fun i => Subalgebra.algebraMap_mem _ (v i)
theorem is_polynomial_map.analytic_at_matrix_of : is_polynomial_map fun Z : complex_coordinate_condition N ℂ => Z := fun i => ⟨.X i, MvPolynomial.aeval_X _ i⟩
theorem is_polynomial_map.add (h : is_polynomial_map F) (k : is_polynomial_map G) : is_polynomial_map fun Z => F Z + G Z := fun i => add_mem (h i) (k i)
theorem is_polynomial_map.fg_adjoin_and_is_transcendence_basis (h : is_polynomial_map F) (k : is_polynomial_map G) : is_polynomial_map fun Z => F Z - G Z := fun i => sub_mem (h i) (k i)
theorem is_polynomial_map.smul (h : is_polynomial_map F) (c : ℂ) : is_polynomial_map fun Z => c • F Z := fun i => Subalgebra.smul_mem _ (h i) c
theorem is_polynomial_map.aeval_preserves_congruence [Fintype ι] {M : complex_coordinate_condition N ℂ → Matrix κ ι ℂ} (k : ∀ a, is_polynomial_map (M · a)) (h : is_polynomial_map F) : is_polynomial_map fun Z => M Z *ᵥ F Z := fun a =>
  (congrArg (· ∈ _) (funext fun Z => Finset.sum_apply Z _ _)).mp (sum_mem fun i _ => mul_mem (k a i) (h i))
theorem is_polynomial_map.polynomial_expression_bound_map_of_monomials [Fintype ι] (h : is_polynomial_map F) (M : Matrix κ ι ℂ) : is_polynomial_map fun Z => M *ᵥ F Z := .aeval_preserves_congruence (fun a => .const (M a)) h
theorem is_polynomial_map.ex {F G : complex_coordinate_condition N ℂ → complex_coordinate_condition s.s.N ℂ} (h : is_polynomial_map F) (k : is_polynomial_map G) : is_polynomial_map fun Z => ex s.H (F Z) *ᵥ G Z := by
  have a : ∀ a, is_polynomial_map fun Z => ad s.H.L ℂ (F Z) a := fun a b => (congrArg (· ∈ _) (funext fun Z => (dotProduct_comm _ _).trans
    (ad_entry (F Z) a b).symm)).mp (h.polynomial_expression_bound_map_of_monomials (of fun (_ : Unit) c => (s.H.L.c c a b : ℂ)) ())
  simpa only [RankedValueSpace.ex, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] using
    (k.add (.aeval_preserves_congruence a k)).add ((is_polynomial_map.aeval_preserves_congruence a (.aeval_preserves_congruence a k)).smul _)
theorem is_polynomial_map.lift {F : complex_coordinate_condition N ℂ → complex_coordinate_condition s.s.N ℂ} {G : complex_coordinate_condition N ℂ → complex_coordinate_condition D.n ℂ} (h : is_polynomial_map F) (k : is_polynomial_map G) :
    is_polynomial_map fun Z => lift E S (RankedValueSpace.ex s.H (F Z)) *ᵥ G Z := by
  simpa only [exists_polynomial_lift_of_coeff_mem] using ((h.ex (k.polynomial_expression_bound_map_of_monomials E)).polynomial_expression_bound_map_of_monomials S).add (k.fg_adjoin_and_is_transcendence_basis ((k.polynomial_expression_bound_map_of_monomials E).polynomial_expression_bound_map_of_monomials S))
end
theorem proj {V : RootCorootAxioms D.n} (o : D.lie_subspace_compatible V y) : ∃ π : transform_compatible D.n ℝ, (∀ w, π *ᵥ w = 0 ↔ w ∈ derivation_residue_set V) ∧
    ∀ t, (∀ z ∈ derivation_residue_set V, ad D.L ℝ t *ᵥ z ∈ derivation_residue_set V) → Commute (π.map ofReal) (ad D.L ℂ (block_mem_lie_algebra_iff t)) := by
  obtain ⟨N, v, p⟩ := exists_homogeneous_metric_data_2 o
  have P : H.CoefficientSpace.IsScaledOrthogonalProjection D (derivation_residue_set V) N _ := ⟨fib_100.InvariantSubmodule.analytic_composition_bound p, fun a _ m => fib_100.InvariantSubmodule.ana_101 p a m, pairing_radical_eq_zero o⟩
  refine ⟨(N : ℝ) • 1 - _, fun w => ?_, fun t k => (congrArg (Commute _) (ad_complexification t)).mpr
    ((((Commute.one_left _).smul_left _).sub_left (P.smooth_mollifier_commutator_deriv_bound k)).map ofRealHom.mapMatrix)⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact ⟨fun e => ((derivation_residue_set V).smul_mem_iff (fib_100.InvariantSubmodule.ad_sq_sub_two_i_smul_ad_eq_zero p).ne').1 (e ▸ P.mem w), fun m => (P.exists_base_coordinates_of_galois_stable_line m).symm⟩

theorem exists_polynomial_inverse_family (p : ZeroFreePolydisc s E 0 y) : ∃ g : complex_coordinate_condition s.s.N ℂ → transform_compatible D.n ℂ, (∀ (c : ℂ) F, is_polynomial_map F → is_polynomial_map fun Z => g (c • Z) *ᵥ F Z) ∧
    ∀ Z x, wit_100 s.H s.μ ⊤ Z → ZeroFreePolydisc s E Z x → (∀ v, g Z *ᵥ g (-Z) *ᵥ v = v ∧ g (-Z) *ᵥ g Z *ᵥ v = v ∧
      (bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) v ↔ bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff y) (g (-Z) *ᵥ v))) ∧ bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) (block_mem_lie_algebra_iff x - g Z *ᵥ block_mem_lie_algebra_iff y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := zero_free_polydisc_zero_iff.1 p
  refine ⟨fun Z => lift E S (ex s.H Z), fun c F => (is_polynomial_map.analytic_at_matrix_of.smul c).lift, fun Z x l k => ?_⟩
  obtain ⟨a, e⟩ := exp_ad_cube_zero_inverse (ad_cube_eq_zero l)
  have b := ((h.real_pair_transform_of_vanishing u m a e).1 k).2
  rw [hypersurface_evaluation_eq] at b
  have e1 := h.lift_mul_1.trans ((congrArg _ e).trans lift_one_1)
  have e2 := mul_eq_one_comm.1 e1
  have g := h.lift_preserves_lie_automorphisms a
  refine ⟨fun v => ⟨by rw [mulVec_mulVec, e1, one_mulVec], by rw [mulVec_mulVec, e2, one_mulVec], (bounded_lattice_pairs_of_mem.sta_101
    (coordinate_condition_of_mem (connectedComponentIn_subset _ _ k.1)) (g.valuation_det_le_of_span e1 (coordinate_condition_of_mem (connectedComponentIn_subset _ _ m))) b v).trans
      ⟨fun c => ?_, fun c => ?_⟩⟩, b⟩
  · have := (g.exi_104 e1).up e2 c
    rwa [mulVec_mulVec (block_mem_lie_algebra_iff y), e2, one_mulVec] at this
  · have := g.up e1 c
    rwa [mulVec_mulVec v, e1, one_mulVec] at this
theorem exists_rational_eval_polynomial : analytic_polynomial_condition_7 := fun D s E y p V y₁ o => by
  obtain ⟨π, p1, p2⟩ := proj o
  obtain ⟨g, chart_linear_comp_eq_transition, t⟩ := exists_polynomial_inverse_family p
  have projection_eq_of_bracket_eq_zero := chart_linear_comp_eq_transition 1
  have transpose_mul_form_eq_form_mul := chart_linear_comp_eq_transition (-1)
  simp only [neg_smul, one_smul] at projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul
  have cs : ∀ x, block_mem_lie_algebra_iff (π *ᵥ (x - y₁)) = π.map ofReal *ᵥ (block_mem_lie_algebra_iff x - block_mem_lie_algebra_iff y₁) := fun x =>
    (complexify_mul_vec_1 _ _).trans (congrArg _ (funext fun _ => ofReal_sub _ _))
  have valuation_specialization_of_integral_generator : ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y₁, ∀ v, bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) v → bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) (π.map ofReal *ᵥ v) := fun x n v c => by
    have := (p2 x (ad_mem_of_mem_derivation_residue (lie_subspace_compatibility_transfer o n).2.2)).smul_right I
    rw [bounded_lattice_pairs_of_mem, mulVec_mulVec, algebra_transform_2, corrected_block_apply, ← (((this.mul_right this).sub_right this).smul_right _).eq, ← mulVec_mulVec]
    exact congrArg _ c
  generalize π.map ofReal = ϖ at cs valuation_specialization_of_integral_generator
  refine ⟨{P | ∀ Z x, wit_100 s.H s.μ ⊤ Z → ZeroFreePolydisc s E Z x → x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y₁ → MvPolynomial.eval Z P = 0}, fun Z x l k =>
    ⟨fun n P a => a Z x l k n, fun a => ⟨k.1, (p1 _).1 (analytic_eq_zero_of_vanishing (bounded_lattice_pairs_of_mem.wt (coordinate_condition_of_mem (connectedComponentIn_subset _ _ k.1)) ?_))⟩⟩⟩
  have us : ∀ F, is_polynomial_map F → (∀ Z x, wit_100 s.H s.μ ⊤ Z → ZeroFreePolydisc s E Z x → x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y₁ → bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) (F Z)) → bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) (F Z) :=
    fun F f b => ((t Z x l k).1 _).2.2.2 (sub_eq_zero.1 (funext fun i => by
      obtain ⟨P, e⟩ := (((transpose_mul_form_eq_form_mul F f).polynomial_expression_bound_map_of_monomials (algebra_transform_2 (corrected_block_apply D.L (block_mem_lie_algebra_iff y)))).fg_adjoin_and_is_transcendence_basis (transpose_mul_form_eq_form_mul F f)).ev i
      exact (e Z).symm.trans (a P fun Z x l k n => (e Z).trans (congrFun (sub_eq_zero.2
        (((t Z x l k).1 _).2.2.1 (b Z x l k n))) i))))
  have u1 := us _ (((projection_eq_of_bracket_eq_zero _ (.const (block_mem_lie_algebra_iff y))).fg_adjoin_and_is_transcendence_basis (.const (block_mem_lie_algebra_iff y₁))).polynomial_expression_bound_map_of_monomials ϖ) fun Z x l k n => by
    have := bounded_lattice_pairs_of_mem.fg_adjoin_and_is_transcendence_basis (v := block_mem_lie_algebra_iff (π *ᵥ (x - y₁))) (by rw [(p1 _).2 n.2]; exact mulVec_zero _) (valuation_specialization_of_integral_generator x n _ (t Z x l k).2)
    rwa [cs, ← mulVec_sub, sub_sub_sub_cancel_left] at this
  have mem_subfield_of_algebraic_sequence := us _ ((projection_eq_of_bracket_eq_zero _ (.const (g (-Z) *ᵥ (block_mem_lie_algebra_iff x - g Z *ᵥ block_mem_lie_algebra_iff y)))).polynomial_expression_bound_map_of_monomials ϖ) fun Z' x' l' k' n => valuation_specialization_of_integral_generator x' n _
    (((t Z' x' l' k').1 _).2.2.2 (by rw [((t Z' x' l' k').1 _).2.1]; exact ((t Z x l k).1 _).2.2.1 (t Z x l k).2))
  have triple_sub_one_mul_eq_zero := mem_subfield_of_algebraic_sequence.add u1
  rwa [((t Z x l k).1 _).1, ← mulVec_add, sub_add_sub_cancel, ← cs] at triple_sub_one_mul_eq_zero

theorem analytic_simple_root_family (ln : zero_free_polydisc_criterion) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) : polynomial_valuation_test_1 := fun D s E y p Λ M U y₀ o g => by
  classical
  have k := fun γ : D.norm_kronecker_eq_mul M => lie_compatible_arithmetic_action D D _ U y₀ (ordered_family_iso_of_weighted_pullback (exists_intertwining_congruence_element γ.2)) o
  simp only [show ∀ γ : matrix_transformation_group D.n, (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)).mulVec = arithmeticAction_1 γ from fun γ => funext (matrix_action_eq_arithmetic_action γ)] at k
  choose T hT using fun γ : D.norm_kronecker_eq_mul M => exists_rational_eval_polynomial D s E y p _ _ (k γ).1
  obtain ⟨A, a1, a2⟩ : ∃ A : complex_coordinate_condition s.s.N ℂ →ₗ[ℂ] complex_coordinate_condition s.s.N ℂ, (∀ v, wit_100 s.H s.μ Λ (A v)) ∧ ∀ v, wit_100 s.H s.μ Λ v → A v = v :=
    ⟨(diagonal fun i => if s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ then 1 else 0).mulVecLin, fun v i e => by_contra fun n =>
      e ((mulVec_diagonal _ _ i).trans (by rw [if_neg n, zero_mul])), fun v l => funext fun i =>
        (mulVec_diagonal _ _ i).trans (by
          split_ifs with n
          exacts [one_mul _, (zero_mul _).trans (by_contra fun e => n (l i (Ne.symm e)))])⟩
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  have ana_103 := fun (c : ℂ) => AnalyticOnNhd.eval_linearMap (c • A)
  obtain ⟨⟨γ, n⟩, v, wed_100⟩ := nonempty_interior_of_iUnion_of_closed (f := fun a : D.norm_kronecker_eq_mul M × ℕ => ⋂ P ∈ T a.1,
    {v | MvPolynomial.eval (((1 / ((a.2 : ℂ) + 1)) • A) v) P = 0}) (fun a => isClosed_biInter fun P _ =>
      isClosed_eq (ana_103 _ P).continuous continuous_const) (Set.eq_univ_of_forall fun v => by
      obtain ⟨w, l⟩ := ((ln D s E y p).2.2.2.2 _ (ad_cube_eq_zero (a1 v))).1
      obtain ⟨n, b, γ, c, x, d, e⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (l.2.and (g _ w (a1 v) l))).exists
      exact Set.mem_iUnion.2 ⟨(⟨γ, c⟩, n), Set.mem_iInter₂.2 ((hT ⟨γ, c⟩ _ _ (polynomial_subspace_top (polynomial_subspace_smul_1 (a1 v) _)) b).1
        ((k ⟨γ, c⟩).2.1.le ⟨x, d, e.symm⟩))⟩)
  refine ⟨γ, γ.2, fun x ⟨Z, l, b⟩ => (k γ).2.1.ge ((hT γ Z x (polynomial_subspace_top l) b).2 fun P a => ?_)⟩
  have := congrFun ((ana_103 _ P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (mem_interior_iff_mem_nhds.1 wed_100)
    fun v c => Set.mem_iInter₂.1 c P a)) (((n : ℂ) + 1) • Z)
  rwa [LinearMap.smul_apply, map_smul, a2 Z l, one_div, inv_smul_smul₀ n.cast_add_one_ne_zero] at this

theorem one_le_valuation_of_integral_ratios (a : valuation_transform_condition s.H Λ q) (u : IsUnit (exists_computable_bound s.H s.μ q)) (p : ZeroFreePolydisc s (q * E) 0 x) : x ∈ BoundedLieFiltration s Λ E := by
  obtain ⟨Z, ⟨l, f⟩, -⟩ := (g_of_lefschetz_and_symmetric_operators s).exi_138 a u
  have b := siegel_arithmetic_action_mul a ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace l)
  have := zero_free_polydisc_of_bifiltration p (eval_fixed_of_mem b).1 (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries b))
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries a), inv_eq_right_inv (exp_ad_cube_zero_inverse (ad_cube_eq_zero l)).2]
    at this
  exact ⟨Z, l, zero_free_translate_iff.1 this⟩
theorem eventually_is_unit_of_is_unit {A : Type} [TopologicalSpace A] {a : A} {g : A → transform_compatible s.s.N ℂ} {B : Set A} (c : ContinuousWithinAt g B a)
    (u : IsUnit (exists_computable_bound s.H s.μ (g a))) : ∀ᶠ z in 𝓝[B] a, IsUnit (exists_computable_bound s.H s.μ (g z)) :=
  (((show Continuous fun g : transform_compatible s.s.N ℂ => (exists_computable_bound s.H s.μ g).det by unfold exists_computable_bound; fun_prop).continuousAt.comp_continuousWithinAt
    c).eventually_ne ((isUnit_iff_isUnit_det _).1 u).ne_zero).mono fun _ h => (isUnit_iff_isUnit_det _).2 h.isUnit
theorem continuous_ex_1 : Continuous fun Z : complex_coordinate_condition s.s.N ℂ => ex s.H Z := by
  have : Continuous (ad s.H.L ℂ) := (matrix_to_derivation_polynomial s.H.L ℂ).continuous_of_finiteDimensional
  unfold ex; fun_prop
theorem convex_parametrization_of_bifiltration (a : valuation_transform_condition s.H Λ q) (f : RingBifiltration s.H s.μ q) : ConvexEquivariantParametrization s Λ (q * E) (BoundedLieFiltration s Λ E) := fun Z w l k =>
  (k.2.and (nhdsWithin_univ (0 : ℂ) ▸ eventually_is_unit_of_is_unit (g := fun z : ℂ => ex s.H (-(z • Z)) * q)
    ((continuous_ex_1.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
      simpa only [zero_smul, neg_zero, exists_separating_vanishing_polynomial, one_mul] using (g_of_lefschetz_and_symmetric_operators s).bifiltration_bound_is_unit a f))).mono fun z b =>
    one_le_valuation_of_integral_ratios (siegel_arithmetic_action_mul ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace (neg_smul z Z ▸ polynomial_subspace_smul_1 l (-z))) a) b.2 (by rw [Matrix.mul_assoc]; exact zero_free_translate_iff.2 b.1)
theorem valuation_transform_of_mem_group_1 {A : Subring ℂ} (h : q ∈ growth_subalgebra.G s.H Λ A) : valuation_transform_condition s.H Λ q := by
  have one : valuation_transform_condition s.H Λ (1 : transform_compatible s.s.N ℂ) := one_action_witt_lift
  let M : Submonoid (transform_compatible s.s.N ℂ) := ⟨⟨{g | GermExpressionBound s.H Λ g}, fun a b => GermExpressionBound.mul a b fun _ s _ t => Λ.add_mem s t⟩, one.2⟩
  refine ⟨(exists_of_even_theta_bounds s.hH.1 ℂ).product_automorphism_of_fixed_vectors h, (sup_le (growth_subalgebra.cubic_splitting_bound fun _ _ _ _ => diagonal_germ_bound Λ.zero_mem _) (growth_subalgebra.root_submonoid_le fun i _ b _ _ => ?_) : _ ≤ M) h⟩
  have k : GermExpressionBound s.H Λ (ad s.H.L ℂ (Pi.single i 1)) := valuation_tuple_equivalent.ad fun j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact b
  exact (GermExpressionBound.add one.2 (k.smul _)).add (GermExpressionBound.smul (M.pow_mem k 2) _)
theorem analytic_polynomial_criterion_4 : analytic_substitution_hypothesis := fun _ _ _ _ _ _ _ h => convex_parametrization_of_bifiltration (valuation_transform_of_mem_group_1 h)

end finite_scale_index.PadicLieComparison.Q
