import P.ExistsValuationAdaptedCoordinates_M10368
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.ExistsAevalCompatibleSpecialization_M29143
import P.ResidueFactorsThroughZmod_M13115

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
open Matrix Complex Filter Topology Metric finite_scale_index.L finite_scale_index.analytic_on_complex_ball.Y finite_scale_index.Z.PolynomialDifferentials_2
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra matrix_condition_mul_1 product_automorphism_inv analytic_germ_iff_analytic_at)
open finite_scale_index.analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 height_estimate_of_quartic_duplication sum_100)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients local_parameter_action_1)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation} {ψ : complex_coordinate_condition D.n ℝ → ℂ} {k : ℕ} {x : complex_coordinate_condition D.n ℝ} {Z Z' n : complex_coordinate_condition D.n ℂ} {P : ℕ} {𝒲 : Submodule ℂ (complex_coordinate_condition D.n ℂ)}
open finite_scale_index.E.ArithmeticCoordinates_2
open W (valuative_differential_condition matrix_sequence_congruence)

def not_countable_image_ball (a : D.CompactDomainData) (j : Fin a.m) : complex_coordinate_condition D.n ℂ := fun i => (a.N j i : ℂ)
def map_aeval_eq_zero_of_ker_le (a : D.CompactDomainData) : Submodule ℂ (complex_coordinate_condition D.n ℂ) := Submodule.span ℂ {Z | ∃ ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ, ∃ j, Z = ω *ᵥ not_countable_image_ball a j}
variable (a : D.CompactDomainData)
theorem coordinate_mem_linearized_chart (j : Fin a.m) : not_countable_image_ball a j ∈ map_aeval_eq_zero_of_ker_le a := Submodule.subset_span ⟨1, one_mem _, j, (one_mulVec _).symm⟩
theorem norm_bound_operator_action : Ab (map_aeval_eq_zero_of_ker_le a) := by
  have ind : ∀ A B A' B' : transform_compatible D.n ℂ, (∀ ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ, ω * A = A * ω ∧ ω * A' = A' * ω) →
      (∀ j, A * ad D.L ℂ (not_countable_image_ball a j) * B = A' * ad D.L ℂ (not_countable_image_ball a j) * B') → ∀ Z ∈ map_aeval_eq_zero_of_ker_le a, A * ad D.L ℂ Z * B = A' * ad D.L ℂ Z * B' :=
    fun A B A' B' c h Z m => by
      induction m using Submodule.span_induction with
      | mem Z m =>
        obtain ⟨ω, o, j, rfl⟩ := m
        rw [ad_rat_cast o, ← mul_assoc A, ← mul_assoc A', ← (c ω o).1, ← (c ω o).2, mul_assoc ω, mul_assoc ω, mul_assoc ω, mul_assoc ω, h]
      | zero => rw [ad_zero_2, mul_zero, zero_mul, mul_zero, zero_mul]
      | add _ _ _ _ i i' => rw [ad_add_3, mul_add, add_mul, mul_add, add_mul, i, i']
      | smul _ _ _ i => rw [ad_smul_of_comm_ring, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, i]
  have c : ∀ {ω}, ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ → ∀ x, Commute ω (ad D.L ℂ x) := chain_matrix_conditions_iff_descends.1
  have e : ∀ j, ad D.L ℂ (not_countable_image_ball a j) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun j => ad_int_cast_2 ℂ _
  have ist_101 : ∀ x, (∀ j, ad D.L ℂ x * ad D.L ℂ (not_countable_image_ball a j) = ad D.L ℂ (not_countable_image_ball a j) * ad D.L ℂ x) → ∀ Z ∈ map_aeval_eq_zero_of_ker_le a,
      ad D.L ℂ Z * ad D.L ℂ x = ad D.L ℂ x * ad D.L ℂ Z := fun x h Z m => by
    simpa only [mul_one, one_mul] using ind 1 (ad D.L ℂ x) (ad D.L ℂ x) 1 (fun ω o => ⟨Commute.one_right ω, c o x⟩)
      (fun j => by rw [mul_one, one_mul, h]) Z m
  have i0 : ∀ A B : transform_compatible D.n ℂ, (∀ ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ, ω * A = A * ω) → (∀ j, A * ad D.L ℂ (not_countable_image_ball a j) * B = 0) → ∀ Z ∈ map_aeval_eq_zero_of_ker_le a,
      A * ad D.L ℂ Z * B = 0 := fun A B o h Z m =>
    (ind A B 0 0 (fun ω m => ⟨o ω m, Commute.zero_right ω⟩) (fun j => (h j).trans (mul_zero _).symm) Z m).trans (mul_zero _)
  refine fun Z m Z' m' => ⟨ist_101 Z' (fun j => ist_101 _ (fun i => ?_) Z' m') Z m, fun Z'' m'' => (mul_one _).symm.trans (i0 _ 1
    (fun ω o => (c o Z).mul_right (c o Z')) (fun l => (mul_one _).trans (i0 _ _ (fun ω o => c o Z) (fun j => ?_) Z' m')) Z'' m'')⟩
  · have := ad_mul_vec_eq_commutator (L := D.L) (a.N j) (a.N i)
    rw [(a.adjoint_commutator_estimate j i i).1, ad_zero_2, eq_comm, sub_eq_zero] at this
    rw [e, e, ← map_mul, ← map_mul, this]
  · rw [mul_assoc, ← one_mul (ad D.L ℂ Z)]
    exact i0 1 _ (fun ω _ => Commute.one_right ω) (fun i => by
      rw [one_mul, ← mul_assoc, e, e, e, ← map_mul, ← map_mul, (a.adjoint_commutator_estimate i j l).2, map_zero]) Z m
theorem map_zeta_ratio_inv_action (j : Fin a.m) (ζ : ℂ) : a.complex_linear_combination_1 (Pi.single j ζ) = ζ • not_countable_image_ball a j := by
  rw [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rfl
theorem determinant_product_equations_of_fintype (j : Fin a.m) {ζ : ℂ} (h : 0 ≤ ζ.im) (i : Fin a.m) : 0 ≤ ((Pi.single j ζ : Fin a.m → ℂ) i).im := by
  rw [Pi.single_apply]; split_ifs; exacts [h, le_rfl]
theorem affine_relation_of_im_nonneg (j : Fin a.m) (hx : x ∈ D.X) {ζ : ℂ} (h : 0 ≤ ζ.im) : AffineRelationSystem x (ζ • not_countable_image_ball a j) := by
  rw [← map_zeta_ratio_inv_action]; exact a.pos _ (determinant_product_equations_of_fintype a j h) x hx
variable (ψ k P) in
def TupleClosureAxioms : Prop := ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, ψ (arithmeticAction_1 (γ ^ P) y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D (γ ^ P)) y ^ k * ψ y
variable (cn : smooth_continuity_condition_2)
include cn
theorem val_period_multiple (l : TupleClosureAxioms ψ k P) (j : Fin a.m) (hx : x ∈ D.X) (m : ℤ) : val ψ k x ((2 * (3 * P : ℕ) * m : ℂ) • not_countable_image_ball a j) = ψ x := by
  obtain ⟨γ, g1, -, lift_compatibility_of_intertwining⟩ := recursive_weight_bound zilber_pink_height_bound_holds_2 a 3 (Pi.single j m)
  rw [show (fun i => (2 * (3 : ℕ) * (Pi.single j m : Fin a.m → ℤ) i : ℂ)) = Pi.single j (2 * (3 : ℕ) * m : ℂ) from funext fun i => by
    rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp, map_zeta_ratio_inv_action] at lift_compatibility_of_intertwining
  have e : ∀ P : ℕ, D.e2 ((2 * (3 * P : ℕ) * m : ℂ) • not_countable_image_ball a j) = local_parameter D (γ ^ P) := fun P => by
    induction P with
    | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_smul, e_two_zero, pow_zero]; exact (matrix_lift_one (R := ℂ)).symm
    | succ P ih => rw [Nat.mul_succ, Nat.cast_add, mul_add, add_mul, add_smul, (norm_bound_operator_action a).add (Submodule.smul_mem _ _ (coordinate_mem_linearized_chart a j))
        (Submodule.smul_mem _ _ (coordinate_mem_linearized_chart a j)), ih, ← lift_compatibility_of_intertwining, pow_succ, analytic_on_complex_ball.P.local_parameter_mul]
  have b := local_parameter_action_1 (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (pow_mem g1 P))
  rw [val, e, symplectic_transform_formula zilber_pink_height_bound_holds_2 hx b.1 (b.2.2 x hx), l γ g1 x hx, mul_div_cancel_left₀ _ (pow_ne_zero _ ((cn D).1 _ b.1 x hx _ (b.2.2 x hx)).1)]
variable (c : HomogeneousConePresentation D) (P0 : 0 < P) {k' : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hψ : D.DifferentiablePointGerm ψ) (hf : f ∈ D.affine_pullback_mem) (hg : g ∈ D.affine_pullback_mem) (h_loc_24435 : TupleClosureAxioms ψ k P)
  (affine_lie_morphism_of_torsion_fixed : TupleClosureAxioms f (k + k') P) (eta_100 : TupleClosureAxioms g k' P) (e : ∀ y ∈ D.X, f y = ψ y * g y) (n0 : ∃ y ∈ D.X, g y ≠ 0)
include c P0 hψ hf hg h_loc_24435 affine_lie_morphism_of_torsion_fixed eta_100 e n0
theorem differentiable_on_fderiv_apply (j : Fin a.m) : ∃ C : ℝ, 0 ≤ C ∧ PeriodicAffineRelations ψ k (not_countable_image_ball a j) (2 * (3 * P : ℕ)) C := by
  have ms := fun ζ : ℂ => (map_aeval_eq_zero_of_ker_le a).smul_mem ζ (coordinate_mem_linearized_chart a j)
  have up : ∀ u w, D.DifferentiablePointGerm u → TupleClosureAxioms u w P → bounded_lattice_pairs_of_mem c.Ω (3 * P) fun q => val u w (c.pt q.2) (q.1 • not_countable_image_ball a j) := fun u w h l ζ z v wed_100 => by
    have hx := (c.bij.1 v wed_100).1
    have o := affine_relation_of_im_nonneg a j hx z
    refine ⟨analytic_cone_composition cn h c (F := fun ζ : ℂ => ζ • not_countable_image_ball a j) (analyticAt_id.smul analyticAt_const) (fun q => (norm_bound_operator_action a).algebraic_adjoin_of_dimension_gap (ms q)) wed_100 o, fun m => ?_⟩
    show val u w (c.pt v) ((2 * (3 * P : ℕ) * m + ζ) • not_countable_image_ball a j) = val u w (c.pt v) (ζ • not_countable_image_ball a j)
    rw [add_smul, (automorphy_factor_action cn (norm_bound_operator_action a) hx (ms _) (ms _) o (affine_relation_of_im_nonneg a j (chosen_value_spec o).1 (by simp))).2, val_period_multiple a cn l j (chosen_value_spec o).1]
    rfl
  have exists_simultaneous_valuation_decomposition : ∀ u w, u ∈ D.affine_pullback_mem → chart_arithmetic_condition c.Ω fun q => val u w (c.pt q.2) (q.1 • not_countable_image_ball a j) := fun u w h v wed_100 => by
    obtain ⟨C, b, C0, hC⟩ := scaled_span_pow_mul_mem zilber_pink_height_bound_holds_2 a cn h w (‖c.pt v‖ + 1)
    refine ⟨C, b, C0, ?_⟩
    filter_upwards [c.op.1.mem_nhds wed_100, (c.ana_103.1 v wed_100).continuousAt.tendsto.norm.eventually_le_const (lt_add_one _)] with v' m1 dot_product_singleton_words ζ z
    have := hC _ (c.bij.1 v' m1).1 dot_product_singleton_words _ _ (determinant_product_equations_of_fintype a j z) (by rw [map_zeta_ratio_inv_action]; exact chosen_value_spec (affine_relation_of_im_nonneg a j (c.bij.1 v' m1).1 z) :
      D.PeriodUniformization _ _ (transform_point (c.pt v') (D.e2 (ζ • not_countable_image_ball a j))))
    rwa [map_zeta_ratio_inv_action, Pi.norm_single] at this
  obtain ⟨y, hy, n1⟩ := n0
  obtain ⟨C, C0, hC⟩ := coordinate_pow_mem_of_homogeneous_system (mul_pos three_pos P0) c.op.1 c.op.2.1.isPreconnected (up ψ k hψ h_loc_24435) (up f _ hf.1 affine_lie_morphism_of_torsion_fixed) (up g _ hg.1 eta_100)
    (exists_simultaneous_valuation_decomposition f _ hf) (exists_simultaneous_valuation_decomposition g _ hg) (fun ζ z v wed_100 => by
      simp only [val]
      rw [e _ (chosen_value_spec (affine_relation_of_im_nonneg a j (c.bij.1 v wed_100).1 z)).1, pow_add, mul_div_mul_comm]) (c.bij.2 y hy).1 (by
      have := val_period_multiple a cn eta_100 j hy 0
      rw [Int.cast_zero, mul_zero] at this
      show val g k' (c.pt (c.cd y)) ((0 : ℂ) • not_countable_image_ball a j) ≠ 0
      rwa [(c.bij.2 y hy).2.1, this])
  refine ⟨C, C0, fun x hx ζ z => affine_relation_of_im_nonneg a j hx z, fun x hx m => ?_, fun x hx => ?_⟩
  · rw [← val_period_multiple a cn h_loc_24435 j hx m, ofReal_mul, ofReal_mul, ofReal_natCast, ofReal_intCast, ofReal_ofNat]
  · have := hC _ (c.bij.2 x hx).1
    simp only [(c.bij.2 x hx).2.1] at this
    exact this

theorem exists_nilpotent_stabilizer (s : valuative_differential_condition D) (b : ContainsSpecialLinear_1 D) (transfer_invariant_valuation_predicate : H.GradedWittAction a) : ∃ S : ℝ, ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.complex_linear_combination_1 fun j => I * t j)‖ ≤ S := by
  choose C C0 d using differentiable_on_fderiv_apply a cn c P0 hψ hf hg h_loc_24435 affine_lie_morphism_of_torsion_fixed eta_100 e n0
  replace d := fun j => (d j).mono (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j))
  have C1 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  generalize ∑ j, C j = A at d C1
  obtain ⟨V, hV⟩ : ∃ V, V = AddSubmonoid.closure {Z | ∃ r : ℝ, ∃ ω ∈ matrix_sequence_congruence D, ∃ j, Z = (r : ℂ) • (com_124 ω *ᵥ not_countable_image_ball a j)} := ⟨_, rfl⟩
  have w : ∀ s ∈ V, s ∈ map_aeval_eq_zero_of_ker_le a := hV ▸ (AddSubmonoid.closure_le (S := (map_aeval_eq_zero_of_ker_le a).toAddSubmonoid)).2 (by
    rintro _ ⟨r, ω, o, j, rfl⟩
    exact (map_aeval_eq_zero_of_ker_le a).smul_mem _ (Submodule.subset_span ⟨_, special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 o), j, rfl⟩))
  have pro_100 : ∀ δ : ℝ, 0 < δ → ∃ (ι : Type) (_ : Fintype ι) (v : ι → complex_coordinate_condition D.n ℂ),
      (∀ i, PeriodicAffineRelations ψ k (v i) (2 * (3 * P : ℕ)) A ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ V) ∧ (∀ s ∈ V, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i) ∧
      ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i ≤ δ * ∑ j, t j ∧
        ∑ i, (I * τ i) • v i = a.complex_linear_combination_1 fun j => I * t j := fun δ δ0 => by
    obtain ⟨ι, _, γ, η, q, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := residue_polynomial_specialization s b transfer_invariant_valuation_predicate P0 δ0
    have cast : ∀ (B : transform_compatible D.n ℚ) j, com_124 B *ᵥ not_countable_image_ball a j = fun i => ((B *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) i : ℂ) := fun B j => funext fun i => by
      simp [com_124, not_countable_image_ball, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]
    have lin : ∀ (r : ι → ℚ) (t : Fin a.m → ℝ), ∑ p : ι × Fin a.m, ((r p.1 * t p.2 : ℝ) : ℂ) • (com_124 (η p.1) *ᵥ not_countable_image_ball a p.2) =
        ∑ j, (t j : ℂ) • (com_124 (∑ i, r i • η i) *ᵥ not_countable_image_ball a j) := fun r t => by
      have : com_124 (∑ i, r i • η i) = ∑ i, (r i : ℂ) • com_124 (η i) := Matrix.ext fun _ _ => by simp [com_124, Matrix.sum_apply]
      simp only [this, Fintype.sum_prod_type_right, sum_mulVec, smul_mulVec, Finset.smul_sum, smul_smul, ofReal_mul, ofReal_ratCast,
        mul_comm]
    refine ⟨ι × Fin a.m, inferInstance, fun p => com_124 (η p.1) *ᵥ not_countable_image_ball a p.2, fun p => ⟨?_, fun r => hV ▸ AddSubmonoid.subset_closure
      ⟨r, _, (u1 p.1).2.2.1, _, rfl⟩⟩, fun s hs => ?_, fun t t0 => ⟨fun p => q p.1 * t p.2, fun p => mul_nonneg
        (Rat.cast_nonneg.2 (u1 p.1).2.1) (t0 p.2), ?_, ?_⟩⟩
    · have := (d p.2).conj cn (norm_bound_operator_action a) (coordinate_mem_linearized_chart a _) (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (pow_mem (u1 p.1).1 P)) (h_loc_24435 _ (u1 p.1).1)
      rwa [show local_parameter D (γ p.1 ^ P) = com_124 (inv_height_bound_iff_mul_mem (γ p.1 ^ P)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, cast, (u1 p.1).2.2.2,
        ← cast] at this
    · rw [hV] at hs
      induction hs using AddSubmonoid.closure_induction with
      | mem _ m =>
        obtain ⟨r, ω, o, j, rfl⟩ := m
        obtain ⟨r', rfl⟩ := u4 ω o
        refine ⟨_, Eq.trans ?_ (lin r' (Pi.single j r)).symm⟩
        rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ofReal_zero, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ i i' =>
        obtain ⟨r, rfl⟩ := i
        obtain ⟨r', rfl⟩ := i'
        exact ⟨r + r', by simp only [Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]⟩
    · rw [Fintype.sum_prod_type' fun i j => (q i : ℝ) * t j, ← Finset.sum_mul_sum]
      exact mul_le_mul_of_nonneg_right mem_subfield_of_algebraic_sequence (Finset.sum_nonneg fun j _ => t0 j)
    · simp only [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, mul_smul I, ← Finset.smul_sum]
      rw [lin, triple_sub_one_mul_eq_zero, show com_124 (1 : transform_compatible D.n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one]
      simp only [one_mulVec]
      rfl
  obtain ⟨ι, _, v, v1, v2, -⟩ := pro_100 1 one_pos
  obtain ⟨S, hS⟩ := exists_valuation_adapted_coordinates cn (norm_bound_operator_action a) w v1 hψ c (by positivity) v2 a.exists_finite_valuation_cover_2
  refine ⟨S, fun x hx t t0 => ge_of_tendsto (f := fun δ : ℝ => Real.exp (A * (δ * ∑ j, t j)) * S) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) 0 S (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ δ0 => ?_)⟩
  obtain ⟨ι, _, v, v1, -, v3⟩ := pro_100 δ δ0
  obtain ⟨τ, h_lt_532, h_le_5033, h_le_3396⟩ := v3 t t0
  have := ((hS x hx).pol_100 cn (norm_bound_operator_action a) w v1 (a.exists_finite_valuation_cover_2.2 hx) h_lt_532 Finset.univ 0 (zero_mem _)).2
  rw [zero_add, h_le_3396] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h_le_5033 C1))
    ((norm_nonneg _).trans (hS x hx 0 (zero_mem _)).2))

end finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
