import P.LinearDependenceOfMinpolyDegreeBound_M22116

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.J
open Matrix Complex Filter Topology Metric Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.weight_submonoid.P
open finite_scale_index.W (deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action Int compatible_level_coordinates valuative_differential_condition bounded_presentation_embedding matrix_sequence_congruence AnalyticParametrization TaggedMatrixPreservation isi_100 WronskianValuationBounds SubspaceDivisorData ThetaLevelHypotheses theta_relation_ideal_1 polynomial_witness_bound aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over rational_matrix_bound_2)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform eval_mem_weight_filtration)
open finite_scale_index.N.AnalyticDerivatives (analytic_at_subalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
open SiegelGeometry.scalar_extension_condition_1
variable {D : IsHypersurfacePresentation} {w k c δ Y : ℕ} {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} {f g : complex_coordinate_condition D.n ℝ → ℂ} {Γ : Subgroup (matrix_transformation_group D.n)}
abbrev EventuallyRingHom (D : IsHypersurfacePresentation) := MvPolynomial (Fin (differential_anticommutes_with_action D + 1)) ℂ

theorem exists_bounded_coset_representatives {G : Type} [Group G] {Γ Λ : Subgroup G} (h : 0 < Γ.relIndex Λ) :
    ∃ Δ : Finset G, Δ.card ≤ Γ.relIndex Λ ∧ (∀ δ ∈ Δ, δ ∈ Λ) ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  classical
  have := Subgroup.index_ne_zero_iff_finite.1 h.ne'
  haveI := Fintype.ofFinite (Λ ⧸ Γ.subgroupOf Λ)
  refine ⟨Finset.univ.image fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm,
    Finset.forall_mem_image.2 fun q _ => (q.out⁻¹).2, fun γ a =>
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩⁻¹)), ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm
theorem mul_mem_filtered_rational_section {k' : ℕ} (a : FilteredRationalSection D Γ 1 k f) (b : FilteredRationalSection D Γ 1 k' g) : FilteredRationalSection D Γ 1 (k + k') fun x => f x * g x :=
  filtered_section_one_iff.2 ⟨(intertwining_condition D).mul_mem (filtered_section_one_iff.1 a).1 (filtered_section_one_iff.1 b).1, fun γ i y m => by
    simp only [(filtered_section_one_iff.1 a).2 γ i y m, (filtered_section_one_iff.1 b).2 γ i y m]; ring⟩
theorem pow_succ_mem_filtered_section (a : FilteredRationalSection D Γ 1 k f) (n : ℕ) : FilteredRationalSection D Γ 1 (n * k) fun x => f x ^ n :=
  filtered_section_one_iff.2 ⟨(intertwining_condition D).pow_mem (filtered_section_one_iff.1 a).1 n, fun γ i y m => by simp only [(filtered_section_one_iff.1 a).2 γ i y m]; ring⟩
theorem filtered_section_linear_combination {ι : Type} [Fintype ι] {F : ι → complex_coordinate_condition D.n ℝ → ℂ} (a : ∀ i, FilteredRationalSection D Γ 1 k (F i)) (u : ι → ℂ) :
    FilteredRationalSection D Γ 1 k fun x => ∑ i, u i * F i x :=
  filtered_section_one_iff.2 ⟨pointwise_sum_mem _ fun i => (intertwining_condition D).smul_mem (filtered_section_one_iff.1 (a i)).1 _, fun γ i y m => by
    simp only [fun j => (filtered_section_one_iff.1 (a j)).2 γ i y m, Finset.mul_sum, mul_left_comm]⟩
theorem filtered_section_of_decomposition (l : Γ ≤ D.norm_kronecker_eq_mul 3) (h : D.OrthogonalTripotentDecomposition 3 k f) : FilteredRationalSection D Γ 1 k f := filtered_section_one_iff.2 ⟨h.1, fun γ i => h.2 γ (l i)⟩
theorem automorphic_transform_congr (cn : smooth_continuity_condition_2) (l : Γ ≤ D.norm_kronecker_eq_mul 3) (a : FilteredRationalSection D Γ 1 k f) {γ β : matrix_transformation_group D.n} (i : β ∈ D.norm_kronecker_eq_mul 3) (q : γ * β⁻¹ ∈ Γ) {x} (m : x ∈ D.X) :
    analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f x = analytic_on_complex_ball.height_estimate_of_quartic_duplication D β k f x := by
  have m' := matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) m
  rw [← inv_mul_cancel_right γ β, ← analytic_matrix_data.K.pullback_pullback_apply cn _ i m, analytic_on_complex_ball.height_estimate_of_quartic_duplication, analytic_on_complex_ball.height_estimate_of_quartic_duplication, analytic_on_complex_ball.height_estimate_of_quartic_duplication, (filtered_section_one_iff.1 a).2 _ q _ m',
    mul_div_cancel_left₀ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (l q)) m').1)]

theorem differential_order_growth_bound (fs : ∀ i, D.OrthogonalTripotentDecomposition 3 w (s · i)) {C : ℕ} (d0 : ∀ k j (f : Fin j → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, D.OrthogonalTripotentDecomposition 3 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ C * (k + 1) ^ (2 * differential_anticommutes_with_action D + 1))
    (hδ : δ = C * (w * (c + differential_anticommutes_with_action D) + 1) ^ (2 * differential_anticommutes_with_action D + 1)) (h : D.OrthogonalTripotentDecomposition 3 (w * c) f) : ∃ P : Polynomial (EventuallyRingHom D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0 := by
  let t : Fin (δ + 1) × (Fin (differential_anticommutes_with_action D) → Fin (δ + 1)) → Fin (differential_anticommutes_with_action D + 1) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((c + differential_anticommutes_with_action D) * δ - (∑ i, (α.2 i : ℕ) + c * α.1)) fun i => α.2 i)
  have residue_approximation_of_discrete_norm : ∀ α, (t α).degree + c * α.1 = (c + differential_anticommutes_with_action D) * δ := fun α => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
    exact Nat.sub_add_cancel ((add_le_add ((Finset.sum_le_card_nsmul _ _ δ fun i _ => Nat.lt_succ_iff.1 (α.2 i).2))
      (Nat.mul_le_mul_left c (Nat.lt_succ_iff.1 α.1.2))).trans_eq (by simp; ring))
  have hm := fun α (a : ℂ) => MvPolynomial.isHomogeneous_monomial (d := t α) a rfl
  obtain ⟨a, ha, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent ℂ fun α (x : D.X) =>
      eval (s x) (MvPolynomial.monomial (t α) 1) * f x ^ (α.1 : ℕ) => by
    have := d0 (w * ((c + differential_anticommutes_with_action D) * δ)) _ (fun i x => eval (s x) (MvPolynomial.monomial (t ((Fintype.equivFin _).symm i)) 1) *
      f x ^ (((Fintype.equivFin _).symm i).1 : ℕ)) (fun i => by
        rw [← residue_approximation_of_discrete_norm ((Fintype.equivFin _).symm i), mul_add, ← mul_assoc, mul_comm (w * c)]
        exact tripotent_decomposition_mul (homogeneous_eval_weight fs (hm _ 1)) (tripotent_decomposition_pow h _)) (li.comp _ (Fintype.equivFin _).symm.injective)
    have a : w * ((c + differential_anticommutes_with_action D) * δ) + 1 ≤ (w * (c + differential_anticommutes_with_action D) + 1) * (δ + 1) := by nlinarith [Nat.zero_le (w * (c + differential_anticommutes_with_action D))]
    have b := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a _))
    rw [mul_pow, ← mul_assoc, ← hδ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show ((δ + 1) * (δ + 1) ^ differential_anticommutes_with_action D) ^ 2 = (δ + 1) * (δ + 1) ^ (2 * differential_anticommutes_with_action D + 1) by generalize δ + 1 = u; ring] at b
    exact absurd (Nat.le_of_mul_le_mul_right b (by positivity)) (by omega)
  refine ⟨∑ α, Polynomial.monomial α.1 (MvPolynomial.monomial (t α) (a α)), fun z => h0 ?_, Polynomial.natDegree_sum_le_of_forall_le _ _
    fun α _ => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 α.1.2), fun x m u => ?_⟩
  · have := congrArg (fun P => (P.coeff α₀.1).coeff (t α₀)) z
    simp only [Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum] at this
    rw [Finset.sum_eq_single α₀ (fun α _ n => ?_) (by simp)] at this
    · simpa using this
    rw [Polynomial.coeff_monomial]
    split_ifs with q
    · exact (MvPolynomial.coeff_monomial _ _ _).trans (if_neg fun r => n (Prod.ext (Fin.ext q) (funext fun i =>
        Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective r) i.succ))))
    · rfl
  · have := congrFun ha ⟨x, m⟩
    rw [Finset.sum_apply] at this
    rw [Polynomial.eval₂_finset_sum, ← mul_zero (u ^ ((c + differential_anticommutes_with_action D) * δ)), ← show _ = (0 : ℂ) from this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.eval₂_monomial, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (hm α _), ← residue_approximation_of_discrete_norm α, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial]
    ring

section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (EventuallyRingHom D) B] [IsScalarTower ℂ (EventuallyRingHom D) B] [Algebra.IsIntegral (EventuallyRingHom D) B]
  [FaithfulSMul (EventuallyRingHom D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (EventuallyRingHom D) B Q) = eval (t ^ w • s x) Q) (wei_121 : 0 < w)
  (spe_100 : ∀ k f, FilteredRationalSection D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : Sig_100 D Γ Y)
include e2 in
theorem ev_aeval {b : B} (h : ∀ x t, ev x t b = t ^ (w * k) * f x) (P : Polynomial (EventuallyRingHom D)) (x : D.X) (t : ℂ) :
    ev x t (Polynomial.aeval b P) = P.eval₂ (eval (t ^ w • s x)) ((t ^ w) ^ k * f x) :=
  (Polynomial.hom_eval₂ P _ (ev x t).toRingHom _).trans (congrArg₂ P.eval₂ (RingHom.ext fun Q => e2 Q x t) (pow_mul t w k ▸ h x t))
include e1 e2 wei_121 spe_100 l
theorem exi_113 (map_mul_epsilon_eq : ∀ y ∈ D.X, ∃ f, D.OrthogonalTripotentDecomposition 3 (w * c) f ∧ f y = 1 ∧ ∀ x ∈ D.X, SiegelGeometry.HomogeneousEliminationData (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.norm_kronecker_eq_mul 3, x = arithmeticAction_1 γ y)
    (re : ∀ f, D.OrthogonalTripotentDecomposition 3 (w * c) f → ∃ P : Polynomial (EventuallyRingHom D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0) (v : Fin (differential_anticommutes_with_action D + 1) → ℂ) (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ)
    (h : ∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧ ∀ b ∈ T, ∀ γ ∈ D.norm_kronecker_eq_mul 3, (x b).1 = arithmeticAction_1 γ (x a) → b = a) : T.card ≤ δ := by
  classical
  choose F f1 f2 map_ring_bifiltration_exp_mul_exp using fun a : T => map_mul_epsilon_eq _ (x a).2
  have o := filtered_section_one_iff.1 (filtered_section_linear_combination (fun a => filtered_section_of_decomposition le_rfl (f1 a)) fun a => a / u a ^ c)
  obtain ⟨b, hb⟩ := spe_100 _ _ (filtered_section_of_decomposition l.1 o)
  obtain ⟨P, p0, p1, p2⟩ := re _ o
  have i := Algebra.IsIntegral.isIntegral (R := (EventuallyRingHom D)) b
  refine (Finset.card_le_card (t := ((minpoly (EventuallyRingHom D) b).map (eval v)).roots.toFinset) fun a m => Multiset.mem_toFinset.2
    ((Polynomial.mem_roots ((minpoly.monic i).map _).ne_zero).2 ?_)).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_le_of_dvd
        (minpoly.isIntegrallyClosed_dvd i (e1 _ _ fun y t =>
          (ev_aeval (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb P y t).trans ((p2 _ y.2 _).trans (map_zero _).symm))) p0).trans p1))))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (u a) wei_121
  have := ev_aeval (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb (minpoly (EventuallyRingHom D) b) (x a) t
  rw [minpoly.aeval, map_zero, ht, ← (h a m).2.1, Finset.sum_eq_single ⟨a, m⟩ (fun a' _ n => mul_eq_zero_of_right _
    ((map_ring_bifiltration_exp_mul_exp a' _ (x a).2 ⟨(u a')⁻¹ * u a, mul_ne_zero (inv_ne_zero (h _ a'.2).1) (h a m).1, by
      rw [mul_smul, ← (h a m).2.1, (h _ a'.2).2.1, inv_smul_smul₀ (h _ a'.2).1]⟩).resolve_right fun ⟨γ, i, q⟩ =>
        n (Subtype.ext ((h _ a'.2).2.2 a m γ i q).symm))) (by simp), f2 ⟨a, m⟩, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ (h a m).1)] at this
  exact (Polynomial.eval_map _ _).trans this.symm
theorem finite_fiber_interpolation_estimate (lv : F.CanonicalHeights_1) (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (bounded_aeval_int : absolute_value_hypothesis) (auxiliary_polynomial_substitution_1 : weight_submonoid.substitution_intermediate_valuation_condition) (fs : ∀ i, D.OrthogonalTripotentDecomposition 3 w (s · i))
    (fb : ∀ v (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ), (∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧
      ∀ b ∈ T, ∀ γ ∈ D.norm_kronecker_eq_mul 3, (x b).1 = arithmeticAction_1 γ (x a) → b = a) → T.card ≤ δ) (a : FilteredRationalSection D Γ 1 (w * k) f) {b : B}
    (hb : ∀ x t, ev x t b = t ^ (w * k) * f x) : (minpoly (EventuallyRingHom D) b).natDegree ≤ Y * δ := by
  classical
  obtain ⟨r, θ, 𝒯, bs⟩ := bounded_aeval_int D 3 three_pos dvd_rfl
  obtain ⟨k₀, wt⟩ : ∃ k, RationalBoxApproximation.DifferentialHeightData D 3 θ k := bs.full
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  choose Θ hΘ using fun i => spe_100 _ _ (filtered_section_of_decomposition l.1 (coordinate_decomposition wt i))
  have h_loc_22041 : ∀ Q x t, ev x t (aeval Θ Q) = eval (t ^ (k₀ + 1) • θ x) Q := fun Q x t =>
    (map_aeval_int_1 (ev x t) _ Q).trans (congrArg (eval · Q) (funext fun i => hΘ _ _ _))
  obtain ⟨Δ, d1, d2, d3⟩ := exists_bounded_coset_representatives l.2.1
  have a' : FilteredRationalSection D Γ 1 ((k₀ + 1) * (w * k)) fun x => f x * s x 0 ^ (k₀ * k) := by
    rw [show (k₀ + 1) * (w * k) = w * k + k₀ * k * w by ring]; exact mul_mem_filtered_rational_section a (pow_succ_mem_filtered_section (filtered_section_of_decomposition l.1 (fs 0)) _)
  obtain ⟨p, -, -, p1, p2⟩ := auxiliary_polynomial_substitution_1 D 3 _ (w * k) _ θ (Δ.image fun β => D.X.restrict (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β ((k₀ + 1) * (w * k))
    fun x => f x * s x 0 ^ (k₀ * k))) wt (Finset.forall_mem_image.2 fun β q => ⟨_, ((analytic_matrix_of_canonical_heights cn matrix_reduction_of_auxiliary_bounds lv D).2.2 β _ _
      (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (d2 β q))).1 (filtered_section_one_iff.1 a').1, rfl, fun γ i => let ⟨β', q', r⟩ := d3 _ (mul_mem (d2 β q) i)
        Finset.mem_image.2 ⟨β', q', funext fun x => ((analytic_matrix_data.K.pullback_pullback_apply cn β i x.2).trans (automorphic_transform_congr cn l.1 a' (d2 _ q') r x.2)).symm⟩⟩)
  replace p1 := scalar_of_preserves_annihilator (P := p) fun m => mul_comm (w * k) _ ▸ p1 m
  have projection_eq_of_bracket_eq_zero : p.eval₂ (aeval Θ).toRingHom (b * algebraMap (EventuallyRingHom D) B (.X 0) ^ (k₀ * k)) = 0 := e1 _ _ fun x t => by
    obtain ⟨β, q, r⟩ := d3 1 (one_mem _)
    refine (Polynomial.hom_eval₂ p _ (ev x t).toRingHom _).trans (Eq.trans (congrArg₂ p.eval₂ (RingHom.ext fun Q => h_loc_22041 Q x t)
      ((map_mul (ev x t) _ _).trans ?_)) ((p1 (t ^ (k₀ + 1)) (f x * s x 0 ^ (k₀ * k)) _).trans ((mul_eq_zero_of_right _ ((p2 x _).trans
        (Finset.prod_eq_zero (Finset.mem_image_of_mem _ q) (sub_eq_zero.2 (Eq.trans ?_ (automorphic_transform_congr cn l.1 a' (d2 β q) r x.2)))))).trans
          (map_zero _).symm)))
    · rw [map_pow, hb, e2, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
    · rw [analytic_on_complex_ball.height_estimate_of_quartic_duplication, one_matrix_action, show local_parameter D 1 = 1 from matrix_lift_one, automorphy_factor_one cn x.2, one_pow, div_one]
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun i => (wt.2 w fun x => s x 0 ^ k₀ * s x i).1 (by rw [add_one_mul]; exact tripotent_decomposition_mul (tripotent_decomposition_pow (fs 0) _) (fs i))
  have eva_104 : ∀ i, algebraMap (EventuallyRingHom D) B (.X 0 ^ k₀ * .X i) = aeval Θ (Q i) := fun i => e1 _ _ fun x t => by
    rw [e2, h_loc_22041, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (bracket_quadratic_form_le i), ← definable_formula_exists_arrays i x x.2]; simp; ring
  obtain ⟨T, hT, t0⟩ := bs.model.exists_bounded_eliminant_of_invariant_family _ exists_bounded_polynomial_coefficients
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (bs.model.ne _ exists_bounded_polynomial_coefficients)
  obtain ⟨v, S, s1, s2⟩ := adjoint_positivity_criterion (e := differential_anticommutes_with_action D) b (h := algebraMap (EventuallyRingHom D) B (.X 0) * aeval Θ (.X i₀ * ∏ i ∈ T, .X i)) (mul_ne_zero
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 (MvPolynomial.X_ne_zero 0)) fun z => mul_ne_zero i0 t0 (by
      have := h_loc_22041 (.X i₀ * ∏ i ∈ T, .X i) ⟨_, exists_bounded_polynomial_coefficients⟩ 1
      rw [z, map_zero] at this
      simpa using this.symm))
  have key : ∀ a ∈ S, ∃ (x : D.X) (u : ℂ), v 0 ≠ 0 ∧ v = u • s x ∧ ∃ γ ∈ D.norm_kronecker_eq_mul 3, a = u ^ k * analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (w * k) f x := fun a m => by
    obtain ⟨ψ, n, rfl, c⟩ := s2 a m
    simp only [map_mul, map_prod, MvPolynomial.aeval_X, c, MvPolynomial.eval_X, mul_ne_zero_iff] at n
    obtain ⟨x, m, μ, -, e⟩ := bs.model.image (fun i => ψ (Θ i)) (fun z => n.2.1 (congrFun z i₀)) ⟨T, hT, n.2.2⟩ fun j P q z =>
      (map_aeval_int_1 ψ Θ P).symm.trans (by
        rw [e1 (aeval Θ P) 0 fun x t => by rw [h_loc_22041, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul q, z x x.2, mul_zero, map_zero], map_zero])
    have h_loc_5319 : ∀ P, ψ (aeval Θ P) = eval (μ • θ x) P := fun P => (map_aeval_int_1 ψ Θ P).trans (congrArg (eval · P) e)
    have n0 := n.1
    have embed_doubled_index : ∀ i, v 0 ^ k₀ * v i = μ ^ w * (s x 0 ^ k₀ * s x i) := fun i => by
      have := congrArg ψ (eva_104 i)
      rw [c, h_loc_5319, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (bracket_quadratic_form_le i), ← definable_formula_exists_arrays i x m] at this
      simpa using this
    have mu_ne_zero : μ ^ w ≠ 0 := left_ne_zero_of_mul ((embed_doubled_index 0).symm.trans_ne (mul_ne_zero (pow_ne_zero _ n0) n0))
    have := (Polynomial.hom_eval₂ p _ ψ.toRingHom _).symm.trans ((congrArg ψ projection_eq_of_bracket_eq_zero).trans (map_zero ψ))
    rw [show ψ.toRingHom.comp (aeval Θ).toRingHom = eval (μ • θ x) from RingHom.ext h_loc_5319, show ψ.toRingHom _ =
      μ ^ (w * k) * (ψ b * v 0 ^ (k₀ * k) / μ ^ (w * k)) from (map_mul ψ _ _).trans (by
        rw [map_pow, c, MvPolynomial.eval_X, mul_div_cancel₀ _ (pow_mul μ w k ▸ pow_ne_zero _ mu_ne_zero)]), p1, p2 ⟨x, m⟩,
      mul_comm p.natDegree, mul_assoc, pow_mul, mul_eq_zero_iff_left (pow_ne_zero _ mu_ne_zero), Finset.prod_eq_zero_iff] at this
    obtain ⟨_, q', z⟩ := this
    obtain ⟨β, q, rfl⟩ := Finset.mem_image.1 q'
    have j := (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (d2 β q)) m).1
    refine ⟨⟨x, m⟩, μ ^ w * s x 0 ^ k₀ / v 0 ^ k₀, n0, funext fun i => ?_, β, d2 β q, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← embed_doubled_index, mul_div_cancel_left₀ _ (pow_ne_zero _ n0)]
    · replace z : _ = f (arithmeticAction_1 β x) * s (arithmeticAction_1 β x) 0 ^ (k₀ * k) / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D β) x ^ ((k₀ + 1) * (w * k)) := sub_eq_zero.1 z
      rw [show s (arithmeticAction_1 β x) 0 = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D β) x ^ w * s x 0 from (fs 0).2 β (d2 β q) x m,
        pow_mul μ, div_eq_iff (pow_ne_zero _ mu_ne_zero), ← eq_div_iff (pow_ne_zero _ n0)] at z
      change _ = _ * (f (arithmeticAction_1 β x) / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D β) x ^ (w * k))
      rw [z, div_pow]
      field_simp
      ring
  haveI : Nonempty D.X := ⟨⟨_, exists_bounded_polynomial_coefficients⟩⟩
  choose! x u v0 wed_100 γ g1 g2 using key
  have mul_vec_mem_ideal_1 : ∀ y y', mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y'} = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y} → ∃ γ ∈ D.norm_kronecker_eq_mul 3, y' = arithmeticAction_1 γ y := fun y y' q =>
    let ⟨γ, i, _, r, q⟩ := q.le (local_approximation_bound.subset_group_saturation _ _ rfl); ⟨γ, i, r ▸ q⟩
  obtain ⟨T', t1, t2, matrix_submodule_bound_combined⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun a => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {(x a).1}) (S : Set ℂ)
    (S.image fun a => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {(x a).1}) (by simp [Set.SurjOn])
  rw [← s1]
  refine (Finset.card_le_mul_card_image (f := fun a => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {(x a).1}) S Y (Finset.forall_mem_image.2 fun a₀ m₀ =>
    (Finset.card_le_card (t := Δ.image fun β => u a₀ ^ k * analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (w * k) f (x a₀)) fun a₁ q => ?_).trans
      (Finset.card_image_le.trans (d1.trans l.2.2)))).trans (Nat.mul_le_mul_left _ (matrix_submodule_bound_combined ▸ Finset.card_image_le.trans
        (fb v T' x u fun a m => ⟨fun z => v0 a (t1 m) (by rw [wed_100 a (t1 m), z, zero_smul]; rfl), wed_100 a (t1 m), fun b m' β i q =>
          t2 m' m (Set.ext fun y => ⟨?_, ?_⟩)⟩)))
  · obtain ⟨m₁, q⟩ := Finset.mem_filter.1 q
    obtain ⟨β, i, e⟩ := mul_vec_mem_ideal_1 _ _ q
    obtain ⟨β', q', r⟩ := d3 _ (mul_mem (g1 a₁ m₁) i)
    have j := (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) (x a₀).2).1
    have h1 : v 0 = u a₀ * s (x a₀) 0 := congrFun (wed_100 a₀ m₀) 0
    have h2 : v 0 = u a₁ * s (x a₁) 0 := congrFun (wed_100 a₁ m₁) 0
    rw [e, show s (arithmeticAction_1 β (x a₀)) 0 = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D β) (x a₀) ^ w * s (x a₀) 0 from (fs 0).2 β i _ (x a₀).2, ← mul_assoc] at h2
    refine Finset.mem_image.2 ⟨β', q', Eq.trans ?_ (g2 a₁ m₁).symm⟩
    rw [← automorphic_transform_congr cn l.1 a (d2 _ q') r (x a₀).2, ← analytic_matrix_data.K.pullback_pullback_apply cn _ i (x a₀).2, analytic_on_complex_ball.height_estimate_of_quartic_duplication, ← e,
      mul_right_cancel₀ (right_ne_zero_of_mul (h1.symm.trans_ne (v0 a₀ m₀))) (h1.symm.trans h2)]
    field_simp
    ring
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' i, _, rfl, by rw [q, matrix_mul_action_eq_comp_apply]⟩
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' (inv_mem i), _, rfl, by rw [q, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩
end

theorem dim (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (auxiliary_polynomial_substitution_1 : weight_submonoid.substitution_intermediate_valuation_condition) (bounded_aeval_int : absolute_value_hypothesis) (bp : linear_relations_analytic_matrix_condition) (fs : is_adjoint_weight_basis.filtered_section_integrality) (map_mul_epsilon_eq : dedekind_ideal_property)
    (d0 : orbit_analytic_derivative_condition) (h0 : E.integral_differential_tensor_lattice) : continuous_differential_condition_4 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := map_mul_epsilon_eq n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : Int_100 fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := by pb
  refine ⟨e, fun D ι X Γ Y k j f is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep l a li => ?_⟩
  obtain ⟨w, r, wei_121, tez_100, z, f₁, b₁⟩ := H₁ D X hn is_term_sum eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := exists_uniform_norm_bound lv fs three_pos dvd_rfl wei_121 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, spe_100⟩ := integral_algebra_trace_estimate count_le_succ_height_mul_pi wei_121 (fun i => (s1 i).1) s2
  replace spe_100 := fun k f (q : FilteredRationalSection D Γ 1 k f) => spe_100 k f (filtered_section_one_iff.1 q).1 (mul_vec_eq_zero_of_det_ne_zero Γ Y k _ l (pow_succ_mem_filtered_section q w))
  have dg := fun f => @finite_fiber_interpolation_estimate D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 wei_121 spe_100 l lv cn matrix_reduction_of_auxiliary_bounds bounded_aeval_int auxiliary_polynomial_substitution_1 s1 (exi_113 e1 e2 wei_121 spe_100 l (c := c₂) (fun y m =>
    (H₂ D X hn is_term_sum eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 3 w s three_pos dvd_rfl wei_121 s1 (fun k f => determinant_product_equations_of_pos 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((intertwining_condition D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => differential_order_growth_bound s1 (fun k j f => H₃ D ι X k j f is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep) rfl)
  have en : differential_anticommutes_with_action D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | eventually_eq_of_equal_invariants
  · exact Nat.zero_le _
  have a' : ∀ i, FilteredRationalSection D Γ 1 (w * k) fun x => f i x * f ⟨0, eventually_eq_of_equal_invariants⟩ x ^ (w - 1) := fun i => by
    rw [integral_matrix_hypotheses_transfer wei_121]; exact mul_mem_filtered_rational_section (a i) (pow_succ_mem_filtered_section (a _) _)
  choose b hb using fun i => spe_100 _ _ (a' i)
  have antilinear_part_eq : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, eventually_eq_of_equal_invariants⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (algebraic_of_affine_coordinates h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((minimal_relation_of_independent_eval count_le_succ_height_mul_pi _ (filtered_section_one_iff.1 (filtered_section_linear_combination a u)).1 _ (filtered_section_one_iff.1 (pow_succ_mem_filtered_section (a ⟨0, eventually_eq_of_equal_invariants⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (antilinear_part_eq u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, eventually_eq_of_equal_invariants⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (filtered_section_linear_combination a' u) (antilinear_part_eq u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (tez_100.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := mul_vec_eq_zero_of_det_ne_zero Γ Y k _ l (filtered_section_linear_combination a' u)
  have := e1 _ 0 fun x t => (ev_aeval (f := fun x => ∑ i, u i * (f i x * f ⟨0, eventually_eq_of_equal_invariants⟩ x ^ (w - 1))) e2 (antilinear_part_eq u) P x t).trans
    ((scalar_of_preserves_annihilator (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (projection_eq_of_bracket_eq_zero x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩

end finite_scale_index.polynomial_differentiation_condition_1.J
