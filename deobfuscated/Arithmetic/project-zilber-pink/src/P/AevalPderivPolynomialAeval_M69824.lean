import P.WeightedIrreducibilityBounds_M56581
import P.AevalPderivPolynomialAeval_M67570
import P.ExistsBoundedCounterexampleCondition_M46721
import P.AnalyticGrowthOfLocalBounds_M27638
import P.ExistsSectionDerivativeMatrix_M71544
import P.ValuationPowDegreeLeOfTotalDegreeLe_M11062
import P.ExistsPolynomialOfUnitDerivative_M11057

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C.SubringMatrices
open Matrix Finset Filter Topology finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P
open analytic_matrix_data (ScaledLaurentMonomialData)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization Is)
open analytic_on_complex_ball.P (intertwining_condition)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ψ : T.F →+* μ.M} {f f' : complex_coordinate_condition D.n ℝ → ℂ} {a a' : μ.M}
  {F G : T.R} {j : ℕ}
local notation "scaled_different_family" => algebraMap ℂ (HolomorphicCoordinatePair.M μ)

variable (μ) in
def AffineLieMorphism (f : complex_coordinate_condition D.n ℝ → ℂ) (a : μ.M) : Prop := ∀ y ∈ D.X, IntegralMatrixHypotheses μ y a (f y)
variable (μ) in
theorem AffineLieMorphism.ex (h : f ∈ D.affine_pullback_mem) : ∃ a, AffineLieMorphism μ f a :=
  (μ.valuation_eval_degree_bound f h 1 (intertwining_condition D).one_mem).imp fun _ q y hy => ⟨(q y hy one_ne_zero).1, (mul_one _).symm.trans (q y hy one_ne_zero).2⟩
theorem AffineLieMorphism.eq (h : AffineLieMorphism μ f a) (h' : AffineLieMorphism μ f' a') (e : ∀ y ∈ D.X, f y = f' y) : a = a' :=
  eq_of_local_integral_values fun y hy _ => by rw [(h y hy).2, e y hy]; exact h' y hy
theorem AffineLieMorphism.mul (h : AffineLieMorphism μ f a) (h' : AffineLieMorphism μ f' a') : AffineLieMorphism μ (fun y => f y * f' y) (a * a') := fun y hy => (h y hy).mul hy (h' y hy)
theorem AffineLieMorphism.pow (h : AffineLieMorphism μ f a) (n : ℕ) : AffineLieMorphism μ (fun y => f y ^ n) (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun y hy => IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer hy
  | succ n ih => simp only [pow_succ]; exact ih.mul h
theorem AffineLieMorphism.const (z : ℂ) : AffineLieMorphism μ (fun _ => z) (scaled_different_family z) := fun _ hy => IntegralMatrixHypotheses.const hy z
theorem AffineLieMorphism.aev_100 (h : AffineLieMorphism μ f a) (p : Fin K.N) :
    AffineLieMorphism μ (fun y => fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)) (μ.ξ (K.Bᵀ p) a) := fun y hy =>
  ⟨orbit_stable_under_action hy (h y hy).1 _, by
    show _ = fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)
    rw [Filter.EventuallyEq.fderiv_eq (f := fun u => μ.val (K.pt u) a) (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ hy).1)
      fun u p => (h _ (K.bij.1 u p).1).2.symm), ((μ.hom _ hy).2.2.2 _ (h _ hy).1).2.2.2.2.2]
    exact congrArg (fun z => μ.val y (μ.ξ z a)) (mulVec_single_one K.B p).symm⟩
def directional_polynomial_function_condition (Z : Fin (K.N + 1) → μ.M) : μ.M :=
  (of fun i => Fin.cons (Z i) fun p => μ.ξ (K.Bᵀ p) (Z i) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) μ.M).det
theorem AffineLieMorphism.exists_auxiliary_polynomial_degree_bound {Θ : Fin (K.N + 1) → complex_coordinate_condition D.n ℝ → ℂ} {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, AffineLieMorphism μ (Θ i) (Z i)) :
    AffineLieMorphism μ (fib_100.exists_auxiliary_polynomial_degree_bound K.toHomogeneousConePresentation Θ) (directional_polynomial_function_condition Z) := fun y hy => by
  unfold directional_polynomial_function_condition fib_100.exists_auxiliary_polynomial_degree_bound
  refine is_complex_matrix_lift.det hy fun i j => ?_
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i y hy, (h i).aev_100 p y hy]
theorem AffineLieMorphism.exists_leibniz_correction (h : AffineLieMorphism μ (coordinate_function o F) a) (h' : AffineLieMorphism μ (coordinate_function o G) a') : AffineLieMorphism μ (coordinate_function o (F * G)) (a * a') := fun y hy => by
  rw [coordinate_function_mul]; exact h.mul h' y hy
theorem AffineLieMorphism.exists_nonzero_theta_product (h : AffineLieMorphism μ (coordinate_function o F) a) (n : ℕ) : AffineLieMorphism μ (coordinate_function o (F ^ n)) (a ^ n) := fun y hy => by
  rw [coordinate_function, map_pow]; exact h.pow n y hy
theorem total_degree_pow_le_of_mul_le (h : T.ideal_tuple_condition j F) (n : ℕ) : T.ideal_tuple_condition (n * j) (F ^ n) := fun s x => by
  have := h s x
  simp only at this ⊢
  rw [map_pow, map_pow, this, mul_pow, pow_mul']

variable (μ) in
def MonomialPhaseOperator : Subring μ.M where
  carrier := {a | ∃ f ∈ D.affine_pullback_mem, AffineLieMorphism μ f a}
  mul_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (intertwining_condition D).mul_mem p r, q.mul s⟩
  one_mem' := ⟨_, (intertwining_condition D).one_mem, fun _ hy => IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer hy⟩
  add_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (intertwining_condition D).add_mem p r, fun y hy => (q y hy).add hy (s y hy)⟩
  zero_mem' := ⟨_, (intertwining_condition D).zero_mem, fun _ hy => IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy⟩
  neg_mem' := fun ⟨_, p, q⟩ => ⟨_, (intertwining_condition D).neg_mem p, fun y hy => (q y hy).exi_106 hy⟩
theorem scaled_family_mem (z : ℂ) : scaled_different_family z ∈ MonomialPhaseOperator μ := ⟨_, (intertwining_condition D).algebraMap_mem z, AffineLieMorphism.const z⟩
theorem xi_basis_mem_phase (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (p : Fin K.N) (a : μ.M) (h : a ∈ MonomialPhaseOperator μ) : μ.ξ (K.Bᵀ p) a ∈ MonomialPhaseOperator μ := by
  obtain ⟨𝓗, h1, h2, -⟩ := dyadic_quadratic_valuation_bound D K.toHomogeneousConePresentation
  obtain ⟨f, hf, l⟩ := h
  exact ⟨_, (h1 _).1 (h2 (fun v => f (K.pt v)) ((h1 _).2 (holds_after_finite_extension.AnalyticContinuation_1.mem_of_eq_on_domain hf fun y hy =>
    congrArg f (K.bij.2 y hy).2.1)) (Pi.single p 1)), l.aev_100 p⟩
theorem xi_mem_phase (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (x : complex_coordinate_condition D.n ℂ) (a : μ.M) (h : a ∈ MonomialPhaseOperator μ) : μ.ξ x a ∈ MonomialPhaseOperator μ := by
  obtain ⟨𝓗, h1, -, h3, -⟩ := dyadic_quadratic_valuation_bound D K.toHomogeneousConePresentation
  have v : ∀ p, μ.v p ∈ MonomialPhaseOperator μ := fun p => ⟨_, (h1 _).1 (h3 p), fun y hy => (μ.hom y hy).2.1 p⟩
  have Z : ∀ i j, ad D.L μ.M (K.B.map scaled_different_family *ᵥ μ.v) i j ∈ MonomialPhaseOperator μ :=
    lie_submodule_of_normalizer_reduction D.L.c (mul_vec_apply_mem_subring (A := K.B.map scaled_different_family) (fun k p => scaled_family_mem (K.B k p)) v)
  have two := scaled_family_mem (μ := μ) 2⁻¹
  rw [map_inv₀, map_ofNat] at two
  rw [μ.ch]
  refine sum_mem fun p _ => mul_mem ?_ (xi_basis_mem_phase dyadic_quadratic_valuation_bound p a h)
  rw [congrFun (μ.definable_exists_coordinates x) p]
  exact mul_vec_apply_mem_subring (A := K.A.map scaled_different_family) (fun p i => scaled_family_mem (K.A p i)) (mul_vec_apply_mem_subring (x := scaled_different_family ∘ x) (quadratic_matrix_entry_mem Z two) fun k => scaled_family_mem (x k)) p
theorem differential_polynomial_mem_phase (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, Z i ∈ MonomialPhaseOperator μ) : directional_polynomial_function_condition Z ∈ MonomialPhaseOperator μ := by
  unfold directional_polynomial_function_condition
  refine (TupleClosureAxioms.det (e := 0) fun i j => .reindex_bounded_family ?_).differential_elimination_bound
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i, xi_basis_mem_phase dyadic_quadratic_valuation_bound p _ (h i)]
theorem coordinate_pairing_mul_eq_one (c : valuation_matrix_subring.WeightedAutomorphyFactor μ K.N) : (of fun b p => c.δ b (μ.v p)) * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) = 1 :=
  Matrix.ext fun b j => (c.sp b (c.t j)).symm.trans ((c.dt b j).trans Matrix.one_apply.symm)
theorem coordinate_function_transform (g : T.G) (hF : T.ideal_tuple_condition j F) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) :
    coordinate_function o (T.ρ g⁻¹ F) y * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses (o.mat g)) y ^ (T.k * j) = coordinate_function o F (exists_positive_trace_ratio (o.mat g) *ᵥ y) := by
  obtain ⟨s, hs, e⟩ := (o.sc y hy).2 g
  have e1 := T.eval_smul_transform g⁻¹ F (g • o.sec y)
  rw [inv_smul_smul] at e1
  rw [pow_mul, ← e, coordinate_function, e1, mul_comm]
  exact (hF s _).symm.trans (congrArg (T.ev · F) hs.symm)

variable (transcendence_basis_specialization_step : ValuationPreservingRealization μ o m ψ)
include transcendence_basis_specialization_step
theorem exists_valuation_extension_adjoin {u : T.F} (hF : T.ideal_tuple_condition j F) (hG : T.ideal_tuple_condition j G) (e : T.φ u * T.ι G = T.ι F) (h : AffineLieMorphism μ (coordinate_function o F) a)
    (h' : AffineLieMorphism μ (coordinate_function o G) a') : ψ u * a' = a := by
  by_cases z : G = 0
  · have z' : F = 0 := local_inclusion_injective (by rw [← e, z, map_zero, mul_zero])
    have k : AffineLieMorphism μ (fun _ => 0) 0 := fun _ hy => IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy
    rw [h.eq k fun y _ => by rw [z', coordinate_function, map_zero], h'.eq k fun y _ => by rw [z, coordinate_function, map_zero], mul_zero]
  obtain ⟨y, hy, n⟩ := exists_nonzero_coordinate_value (o := o) hG z
  have fb : ∀ F : T.R, F ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun F g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
  refine eq_of_common_integral_witnesses hy (((eventually_coordinate_ne_zero μ hG hy n).and self_mem_nhdsWithin).mono fun x ⟨p, q⟩ => ⟨_, ?_, h x q⟩)
  have v := (transcendence_basis_specialization_step.val (o.sec x) u (coordinate_function o F x / coordinate_function o G x)).1 ⟨j, F, fb F, G, fb G, hF, hG, p, e, div_mul_cancel₀ _ p⟩
  rw [(o.sc x q).1] at v
  have := IntegralMatrixHypotheses.mul q v (h' x q)
  rwa [div_mul_cancel₀ _ p] at this
theorem lam (h : K.N = T.n) : ∃ l : μ.M, ∀ (z : Fin (T.n + 1) → T.R) (J : T.R) (t : Fin T.n → T.F) (Z : Fin (K.N + 1) → μ.M) (CommutingMultiplicative : μ.M),
    (∀ i, T.ideal_tuple_condition 1 (z i)) → z 0 ≠ 0 → T.ideal_tuple_condition (T.k * (T.n + 1) + 1) J → (∀ b, T.φ (t b) = T.ι (z b.succ) / T.ι (z 0)) →
    T.ι J = T.ι (z 0) ^ (T.k * (T.n + 1)) * T.compact_chart_density_gluing t → (∀ i, AffineLieMorphism μ (coordinate_function o (z (i.cast (congrArg (· + 1) h)))) (Z i)) →
    AffineLieMorphism μ (coordinate_function o J) CommutingMultiplicative → CommutingMultiplicative = l * directional_polynomial_function_condition Z ^ T.k := by
  obtain ⟨a₀, -⟩ := ((prime_field_principle_holds_1 T).2.2 m K.N).1 h (o.sec D.y₀)
  have c1 := (((prime_field_principle_holds_1 T).2.2 m _).2 a₀).1
  obtain ⟨c, hc, -⟩ := transcendence_basis_specialization_step.co _ a₀
  obtain ⟨ν, hν⟩ := AffineLieMorphism.ex μ (coordinate_function_mem_pullback o (j := 1) T.denominator_ne_zero_and_spec.2)
  have wei_121 := (isUnit_det_of_left_inverse (coordinate_pairing_mul_eq_one c)).ne_zero
  refine ⟨ν * ψ (T.h * (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det ^ T.k) /
    (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det ^ T.k, fun z J t Z CommutingMultiplicative map_zeta_ratio_inv_action z0 lift_residue_coordinates_2 ht hj int_109 blo_104 => ?_⟩
  have e1 : (of fun a b => T.d a (t b)).det = (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det *
      (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [← det_mul, ← det_submatrix_equiv_self (finCongr h) (of fun a b => T.d a (t b))]
    exact congrArg det (Matrix.ext fun a b => c1 _ _)
  have e2 : (of fun p b : Fin K.N => μ.ξ (K.Bᵀ p) (ψ (t (b.cast h)))).det = (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det *
      ψ (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [RingHom.map_det, ← det_mul]
    exact congrArg det (Matrix.ext fun p b => (DominatesAckermann.siegel_lattice_integrality ψ c1 _ _).trans (sum_congr rfl fun j _ => by rw [(hc j).1]; rfl))
  have bounded_complexity_polynomial_locus : ∀ b : Fin K.N, Z b.succ = ψ (t (b.cast h)) * Z 0 := fun b => (exists_valuation_extension_adjoin transcendence_basis_specialization_step (map_zeta_ratio_inv_action (b.cast h).succ) (map_zeta_ratio_inv_action 0)
    (by rw [ht, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_injective).2 z0)]) (int_109 b.succ) (int_109 0)).symm
  have d := total_degree_pow_le_of_mul_le (map_zeta_ratio_inv_action 0) (T.k * (T.n + 1))
  rw [mul_one] at d
  have spe_100 := exists_valuation_extension_adjoin transcendence_basis_specialization_step (u := T.h * (of fun a b => T.d a (t b)).det ^ T.k) lift_residue_coordinates_2 (ideal_tuple_condition_mul_4 d (j' := 1) T.denominator_ne_zero_and_spec.2)
    (by rw [hj, CompatibleLevelOperators.compact_chart_density_gluing, map_mul T.ι, map_pow T.ι]; ring) blo_104 ((AffineLieMorphism.exists_nonzero_theta_product (F := z 0) (int_109 0) _).exists_leibniz_correction hν)
  have hp : Z 0 ^ (T.k * (T.n + 1)) = (Z 0 ^ (K.N + 1)) ^ T.k := by rw [← h, pow_mul']
  rw [← spe_100, directional_polynomial_function_condition, differential_matrix_relation (fun p => μ.ξ (K.Bᵀ p)) Z _ bounded_complexity_polynomial_locus, e1, e2, hp, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ wei_121)]
  simp only [map_mul, map_pow, mul_pow]
  ring
omit transcendence_basis_specialization_step

theorem valuation_of_local_data (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (el : analytic_matrix_data.orthogonal_splitting_polynomial_estimate) (mul_idempotent_both : auxiliary_polynomial_data_condition) (ln : multivariate_polynomial_valuation_condition) : section_evaluation_eq_scaled_power := by
  intro T D o C m hm K h
  obtain ⟨μ⟩ := mul_idempotent_both D K
  obtain ⟨ψ, transcendence_basis_specialization_step⟩ := ln T D o C m hm K μ
  obtain ⟨l, hl⟩ := lam transcendence_basis_specialization_step h
  obtain ⟨c, total_degree_X_and_coeff_le_one, r⟩ := exists_field_of_partial_mem_ideal fun _ : Unit => l
  have main : ∀ I, ∀ y ∈ D.X, coordinate_function o (m.J I) y =
      μ.val c l * fib_100.exists_auxiliary_polynomial_degree_bound K.toHomogeneousConePresentation (fun i => coordinate_function o (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k := fun I y hy => by
    choose t ht using fun b : Fin T.n => (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, m.map_zeta_ratio_inv_action (I b.succ), m.map_zeta_ratio_inv_action (I 0), rfl⟩
    have e := m.jac I t ht
    have lift_residue_coordinates_2 := IntegralValuations.P.transpose_mul_symplectic_form (m := m) I
    by_cases z0 : m.z (I 0) = 0
    · have pair_eq_code_of_equality : coordinate_function o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) = fun _ => 0 :=
        funext fun _ => (congrArg (T.ev _) z0).trans (map_zero _)
      have eventually_eq_of_equal_invariants : m.J I = 0 := local_inclusion_injective (by
        rw [e, z0, map_zero, zero_pow (Nat.mul_pos T.kpos T.n.succ_pos).ne', zero_mul])
      have wei_121 : fib_100.exists_auxiliary_polynomial_degree_bound K.toHomogeneousConePresentation (fun i => coordinate_function o (m.z (I (i.cast (congrArg (· + 1) h))))) y = 0 :=
        det_eq_zero_of_row_eq_zero 0 fun j => by
          refine Fin.cases (congrFun pair_eq_code_of_equality y) (fun p => ?_) j
          show fderiv ℂ (fun v => coordinate_function o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) (K.pt v)) _ _ = 0
          rw [pair_eq_code_of_equality]; simp
      rw [eventually_eq_of_equal_invariants, wei_121, zero_pow T.kpos.ne', mul_zero, coordinate_function, map_zero]
    have homogeneous_system_of_integral_extension : ∀ g, analytic_matrix_data.rational_transform_condition_1 D g → coordinate_function o (m.J I) (exists_positive_trace_ratio g *ᵥ c) =
        μ.val c l * fib_100.exists_auxiliary_polynomial_degree_bound K.toHomogeneousConePresentation (fun i => coordinate_function o (m.z (I (i.cast (congrArg (· + 1) h))))) (exists_positive_trace_ratio g *ᵥ c) ^ T.k := fun g hg => by
      obtain ⟨g, rfl⟩ := (o.inj.2 g).2 (admissible_weight.exists_weighted_pullback_of_ordered_iso hg.1)
      obtain ⟨π, p, -⟩ := (prime_field_principle_holds_1 T).2.1 g
      have can := o.can.1 g⁻¹
      choose Z int_109 using fun i : Fin (K.N + 1) => AffineLieMorphism.ex μ (coordinate_function_mem_pullback o (can.2.1 1 _ (m.map_zeta_ratio_inv_action (I (i.cast (congrArg (· + 1) h))))))
      obtain ⟨CommutingMultiplicative, blo_104⟩ := AffineLieMorphism.ex μ (coordinate_function_mem_pullback o (can.2.1 _ _ lift_residue_coordinates_2))
      have q := hl (fun i => (T.ρ g⁻¹).toRingEquiv (m.z (I i))) _ (fun b => π (t b)) Z CommutingMultiplicative (fun i => can.2.1 1 _ (m.map_zeta_ratio_inv_action _))
        ((map_ne_zero_iff _ (T.ρ g⁻¹).toRingEquiv.injective).2 z0) (can.2.1 _ _ lift_residue_coordinates_2)
        (fun b => (p _).trans (by rw [ht, map_div₀]; exact congrArg₂ _ (ext_apply_inclusion _ _) (ext_apply_inclusion _ _)))
        (by rw [can.2.2 t (fun b => π (t b)) fun b => p _, ← ext_apply_inclusion _ (m.J I), ← ext_apply_inclusion _ (m.z (I 0)), e, map_mul, map_pow]) int_109 blo_104
      have v : coordinate_function o (T.ρ g⁻¹ (m.J I)) c = _ :=
        (blo_104 c total_degree_X_and_coeff_le_one).2.symm.trans ((congrArg (μ.val c) q).trans (IntegralMatrixHypotheses.mul total_degree_X_and_coeff_le_one ⟨r (), rfl⟩ ((AffineLieMorphism.exists_auxiliary_polynomial_degree_bound int_109).pow T.k c total_degree_X_and_coeff_le_one)).2)
      have w := (weight_submonoid.P.auxiliary_degree_bound_congr K.toHomogeneousConePresentation (fun i x hx => eq_div_of_mul_eq (pow_ne_zero _ (weight_submonoid.P.automorphy_factor_ne_zero_of_iso cn hg.1 hx))
        (coordinate_function_transform (o := o) g (m.map_zeta_ratio_inv_action (I (i.cast (congrArg (· + 1) h)))) hx)) total_degree_X_and_coeff_le_one).trans
        (weight_submonoid.P.auxiliary_polynomial_norm_bound K.toHomogeneousConePresentation hc ce cn (k := T.k * 1) hg.1 total_degree_X_and_coeff_le_one fun i => (coordinate_function_mem_pullback o (m.map_zeta_ratio_inv_action (I (i.cast (congrArg (· + 1) h))))).1)
      have w' := (eq_div_iff (pow_ne_zero _ (weight_submonoid.P.automorphy_factor_ne_zero_of_iso cn hg.1 total_degree_X_and_coeff_le_one))).1 w
      have ex : T.k * (T.k * (T.n + 1) + 1) = ((K.N + 1) * (T.k * 1) + 1) * T.k := by rw [h]; ring
      rw [← coordinate_function_transform g lift_residue_coordinates_2 total_degree_X_and_coeff_le_one, v, ex, pow_mul, mul_assoc, ← mul_pow]
      exact congrArg (fun s => μ.val c l * s ^ T.k) w'
    obtain ⟨Y, hY, -, specialize_coefficients⟩ := (hc D.n D.L c (holds_after_finite_extension.NaturalScalarFamilyCondition.mem_homogeneous_system_of_mem_domain total_degree_X_and_coeff_le_one)).2.2.2.2.2.1 y ((ce D c total_degree_X_and_coeff_le_one).1.ge hy)
    have cl := mem_closure_image (f := fun g : transform_compatible D.n ℝ => g *ᵥ c) (continuous_id.matrix_mulVec continuous_const).continuousAt
      ((el D).2.2.2.1 c total_degree_X_and_coeff_le_one Y ((ce D c total_degree_X_and_coeff_le_one).2.1.le hY))
    rw [← specialize_coefficients] at cl
    choose Z int_109 using fun i : Fin (K.N + 1) => AffineLieMorphism.ex μ (coordinate_function_mem_pullback o (m.map_zeta_ratio_inv_action (I (i.cast (congrArg (· + 1) h)))))
    obtain ⟨W, tez_100, twm_100⟩ := differential_polynomial_mem_phase dyadic_quadratic_valuation_bound fun i => ⟨_, coordinate_function_mem_pullback o (m.map_zeta_ratio_inv_action _), int_109 i⟩
    have hG := (intertwining_condition D).sub_mem (coordinate_function_mem_pullback o lift_residue_coordinates_2) ((intertwining_condition D).mul_mem ((intertwining_condition D).algebraMap_mem (μ.val c l)) ((intertwining_condition D).pow_mem
      (holds_after_finite_extension.AnalyticContinuation_1.mem_of_eq_on_domain tez_100 fun y hy => (AffineLieMorphism.exists_auxiliary_polynomial_degree_bound int_109 y hy).2.symm.trans (twm_100 y hy).2) T.k))
    refine sub_eq_zero.1 (isClosed_singleton.closure_subset_iff.2 ?_
      (((analytic_on_complex_ball.P.continuous_on_directional_derivative K.toHomogeneousConePresentation hG.1 y hy).mono ?_).mem_closure_image cl))
    · rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact sub_eq_zero.2 (homogeneous_system_of_integral_extension g hg)
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact hg.1.2.2.2 c total_degree_X_and_coeff_le_one
  refine ⟨μ.val c l, fun z => ?_, main⟩
  obtain ⟨I, p, -⟩ := m.scalar_eq_zero_of_tangent_relation (o.sec c)
  exact p (by rw [map_mul, show T.ev (o.sec c) (m.J I) = 0 from (main I c total_degree_X_and_coeff_le_one).trans (by rw [z, zero_mul]), mul_zero])
end PolynomialMethods.C.SubringMatrices
