import P.LiftUnique_M13043
import P.EventuallyScaleEstimateOfLiftAndShadow_M84734

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.Int_100
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates)

section analytic_on_complex_ball
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def analytic_on_complex_ball (S : Set X) : Subring (S → ℂ) where
  carrier := {F | ∃ F' : X → ℂ, (∀ p ∈ S, AnalyticAt ℂ F' p) ∧ ∀ p : S, F p = F' p}
  mul_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F * G, fun p hp => (h p hp).mul (h' p hp), fun p => by simp [e, e']⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F + G, fun p hp => (h p hp).add (h' p hp), fun p => by simp [e, e']⟩
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ => rfl⟩
  neg_mem' := fun ⟨F, h, e⟩ => ⟨-F, fun p hp => (h p hp).neg, fun p => by simp [e]⟩

def analytic_chart_of_analytic_at {S : Set X} (F : X → ℂ) (h : ∀ p ∈ S, AnalyticAt ℂ F p) : analytic_on_complex_ball S := ⟨fun p => F p, F, h, fun _ => rfl⟩

def eval_mv_power_series {S : Set X} (p : S) : analytic_on_complex_ball S →+* ℂ := (Pi.evalRingHom (fun _ : S => ℂ) p).comp (analytic_on_complex_ball S).subtype

def algebraic_relation_of_cofinite_specializations (S : Set X) : ℂ →+* analytic_on_complex_ball S :=
  (Pi.constRingHom S ℂ).codRestrict (analytic_on_complex_ball S) fun z => ⟨fun _ => z, fun _ _ => analyticAt_const, fun _ => rfl⟩

theorem analytic_ext {S : Set X} {a b : analytic_on_complex_ball S} (h : ∀ p, eval_mv_power_series p a = eval_mv_power_series p b) : a = b := Subtype.ext (funext h)

end analytic_on_complex_ball

theorem invariant_principal_open_of_differential_data (hC : holds_for_admissible_forms.differential_subfield_condition) (blo_104 : holds_for_admissible_forms.continuous_derivative_bound_3) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (conjugate_point_condition g d e)} {Γ : Subgroup (GermExpressionBound g)} (hc : InvariantPrincipalOpenData h S Γ) (hs : ∀ p ∈ S, p.2.1 ∈ holds_for_admissible_forms.weight_submonoid g)
    (hS : IsConnected S) : IsDomain (analytic_on_complex_ball S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (analytic_on_complex_ball S) := (eval_mv_power_series ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (analytic_on_complex_ball S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, upper_half_plane_twist⟩ := a.2
    obtain ⟨G, hG, h_loc_16674⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => analytic_ext fun q => (h_loc_16674 q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (analytic_ext fun p => (upper_half_plane_twist p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, evr_100, blm_100⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := blm_100 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((evr_100 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => exists_rational_matrix_polynomials γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := act_on_analytic_coordinates γ) (f := fun w => (s w).1)
        (((blo_104 g).2.2 γ).1 _ (hs _ ((evr_100 s hs').2 _ (mem_ball_self hr)))).continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, exists_rational_matrix_polynomials γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC g d _ h S Γ hc hS.isPreconnected G (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.der_100 γ hγ _ ((evr_100 s hs').2 w h1)
    have := congrArg (eval_mv_power_series ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (h_loc_16674 ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((upper_half_plane_twist ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem analytic_at_invariant_form_block {g : ℕ} (b : Bool) (v : invariant_forms_submodule (g + g)) : AnalyticAt ℂ (invariant_form_block b) v := by
  refine AnalyticAt.pi fun q => ?_
  simp only [invariant_form_block, holds_for_admissible_forms.scalar_tower_polynomial_comparison, sym, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : holds_for_admissible_forms.right_index_finset (g + g) => ℂ) _).analyticAt v

theorem analytic_at_of_nonzero_denominator (hA : valuative_descent_condition) {g M m : ℕ} (l : ℕ) (c₀ : FiniteRelationWitnesses g M) (b : Bool) (a : IntegralLieBracketBasis g) (q : EquivariantFiltrationFamily (g + g) (Fin m))
    (h : sym (invariant_form_block b q.1) ∈ exi_130 g) (h0 : number_field_evaluation_estimate M (sym (invariant_form_block b q.1)) c₀ ≠ 0) :
    AnalyticAt ℂ (fun q : EquivariantFiltrationFamily (g + g) (Fin m) => bounded_doubled_coordinates l c₀ (sym (invariant_form_block b q.1)) a) q := by
  have h1 : ∀ y, AnalyticAt ℂ (fun q : EquivariantFiltrationFamily (g + g) (Fin m) => exists_rational_intertwiner_of_weight_vanishing (sym (invariant_form_block b q.1)) y) q := fun y =>
    AnalyticAt.comp (g := fun v : invariant_forms_submodule g => exists_rational_intertwiner_of_weight_vanishing (sym v) y) (f := fun q : EquivariantFiltrationFamily (g + g) (Fin m) => invariant_form_block b q.1) (hA g y _ h)
      (AnalyticAt.comp (g := invariant_form_block b) (analytic_at_invariant_form_block b _) analyticAt_fst)
  exact (h1 _).div (h1 _) h0

theorem option_reindex_eq_iff {n : ℕ} {w : Option (Fin n) → ℂ} {f : Fin (n + 1) → ℂ} :
    w = bounded_weighted_family_estimate f ↔ ∀ i, f i = w (finSuccEquiv n i) :=
  ⟨fun h i => by simp [h, bounded_weighted_family_estimate], fun h => funext fun o => by simp [bounded_weighted_family_estimate, h]⟩

theorem algebraic_of_positive_order {h : ℕ} (hh : 0 < h) (k : ℤ) : IsAlgebraic ℚ (not_mem_of_residue_relations h k) := by
  refine IsAlgebraic.of_pow (n := 8 * h ^ 2) (by positivity) ?_
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have : not_mem_of_residue_relations h k ^ (8 * h ^ 2) = 1 := by
    rw [not_mem_of_residue_relations, ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp⟩
  rw [this]; exact isAlgebraic_one

theorem theta_quartic_addition_formula {g : ℕ} {h : ℤ} {ζ : ℤ → ℂ} {u : IntegralLieBracketBasis g → ℂ} (S : DerivationEmbeddingInvariance h ζ u) (κ : ℂ) (a : IntegralLieBracketBasis g) :
    ∃ s : (power_series_order_ideal g → Fin 2) → Fin 2, (u a / κ) ^ 4 = ∑ m, ζ (4 * h ^ 2 * (s m : ℕ) + 2 * h * map_aeval_eq_zero_of_ker_le (-a) (weighted_product_bound m)) / 2 ^ g *
      (u (h • weighted_product_bound m) / κ) ^ 3 * (u (-a + -a + h • weighted_product_bound m) / κ) := by
  obtain ⟨s, hs⟩ := S.riemann_theta_addition
  refine ⟨fun m => ⟨(s m % 2).toNat, by omega⟩, ?_⟩
  have e := hs a a a (-a) (-a) (by module)
  simp only [add_neg_cancel, zero_add, S.even] at e
  have e1 : (u a / κ) ^ 4 = 2 ^ g * (u a * u a * u a * u a) / (2 ^ g * κ ^ 4) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]; ring
  rw [e1, e, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e2 : (((s m % 2).toNat : ℕ) : ℤ) = s m - 2 * (s m / 2) := by omega
  rw [ArithmeticMatrixTheory.theta_periodic S (b := 4 * h ^ 2 * ((s m % 2).toNat : ℕ) + 2 * h * map_aeval_eq_zero_of_ker_le (-a) (weighted_product_bound m)) (s m / 2) (by rw [e2]; ring)]
  ring

theorem valuative_field_condition_of_matrix_bounds (hC : holds_for_admissible_forms.differential_subfield_condition) (blo_104 : holds_for_admissible_forms.continuous_derivative_bound_3) (hA : valuative_descent_condition) (hS : valuative_matrix_condition_2) (hE : intermediate_field_matrix_condition_4) : valuative_field_condition_2 := by
  intro g M m n h_loc_24748 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l hT hξ local_orbit_comparison hl p₀ hp₀ hind
  classical
  haveI := invariant_principal_open_of_differential_data hC blo_104 local_orbit_comparison.local_orbit_comparison local_orbit_comparison.hs local_orbit_comparison.conn
  have hlo_200 : 0 < 2 * l := by have := hl.pos; omega
  obtain ⟨⟨M', hM'⟩, ⟨_, ⟨hM, -⟩, -⟩, -⟩ := h_loc_24748
  let W : Fin (n + 1) → analytic_on_complex_ball 𝒮 := fun i => analytic_chart_of_analytic_at (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let augmented_inverse_family : MvPolynomial (Fin (n + 1)) ℚ →+* analytic_on_complex_ball 𝒮 := eval₂Hom ((algebraic_relation_of_cofinite_specializations 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_loc_11716 : ∀ p : 𝒮, (eval_mv_power_series p).comp augmented_inverse_family = rational_polynomial_eval fun i => p.1.1 (finSuccEquiv n i) := fun p => lift_unique_1 fun i => by
    rw [rational_polynomial_eval_var, RingHom.comp_apply, eval₂Hom_X']; rfl
  have coefficient_hom : ∀ i, augmented_inverse_family.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((algebraic_relation_of_cofinite_specializations 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact augmented_inverse_family.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → augmented_inverse_family.IsIntegralElem (algebraic_relation_of_cofinite_specializations 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (augmented_inverse_family.comp C) ((algebraic_relation_of_cofinite_specializations 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let invariant_form_matrix : Fin m → analytic_on_complex_ball 𝒮 := fun i => analytic_chart_of_analytic_at (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, augmented_inverse_family.IsIntegralElem (invariant_form_matrix i) := fun i => by
    obtain ⟨q, hq, e⟩ := mem_section_space_iff_integral.1 (hξ i)
    refine ⟨q, hq, analytic_ext fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := local_orbit_comparison.homogeneous_system_of_integral_extension p p.2
    rw [Polynomial.hom_eval₂, h_loc_11716, map_zero, ← funext (option_reindex_eq_iff.1 e1), show eval_mv_power_series p (invariant_form_matrix i) = val φ (ξ i) from e2 i]
    exact eval_eq_zero_of_specialization φ (hξ i) e
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (invariant_form_block b p.2.1) ∈ exi_130 g ∧ number_field_evaluation_estimate M (sym (invariant_form_block b p.2.1)) c₀ ≠ 0 ∧
      ∀ c, p.2.2 (cond b (I.u' c) (I.u c)) = tangent_minor_cross_identity M c₀ (sym (invariant_form_block b p.2.1)) c := by
    intro b p hp
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul, -, iterate_ack_le_higher_ack⟩ := (local_orbit_comparison.homogeneous_system_of_integral_extension p hp).1
    cases b
    exacts [⟨a1, a3, fun c => (iterate_ack_le_higher_ack c).1⟩, ⟨a2, le_one_sub_inv_mul, fun c => (iterate_ack_le_higher_ack c).2⟩]
  let U : Bool → IntegralLieBracketBasis g → analytic_on_complex_ball 𝒮 := fun b a => analytic_chart_of_analytic_at (fun p => bounded_doubled_coordinates l c₀ (sym (invariant_form_block b p.2.1)) a) fun p hp =>
    AnalyticAt.comp (g := fun q : EquivariantFiltrationFamily (g + g) (Fin m) => bounded_doubled_coordinates l c₀ (sym (invariant_form_block b q.1)) a)
      (analytic_at_of_nonzero_denominator hA l c₀ b a _ (hτ b p hp).1 (hτ b p hp).2.1) analyticAt_snd
  have log_104 : ∀ b a (p : 𝒮), eval_mv_power_series p (U b a) = theta_coefficient_1 (2 * l) (sym (invariant_form_block b p.1.2.1)) a / number_field_evaluation_estimate M (sym (invariant_form_block b p.1.2.1)) c₀ :=
    fun _ _ _ => rfl
  have iU : ∀ b a, augmented_inverse_family.IsIntegralElem (U b a) := by
    intro b
    have sys := fun p : 𝒮 => (hS g (2 * l) hlo_200 _ (hτ b p p.2).1).1
    have ite_101 : ∀ μ : power_series_order_ideal g → Fin 2, augmented_inverse_family.IsIntegralElem (U b (((2 * l : ℕ) : ℤ) • weighted_product_bound μ)) := fun μ => by
      let c : FiniteRelationWitnesses g M := fun i => ⟨8 * M' * μ i, by
        have := Nat.mul_le_mul_left (8 * M') (Nat.lt_succ_iff.1 (μ i).2); omega⟩
      have : U b (((2 * l : ℕ) : ℤ) • weighted_product_bound μ) = invariant_form_matrix (cond b (I.u' c) (I.u c)) := analytic_ext fun p => by
        refine Eq.trans ?_ ((hτ b p p.2).2.2 c).symm
        rw [log_104, tangent_minor_cross_identity, theta_coefficient_1]
        have h1 : (M' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h2 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h3 : (M : ℚ) = 16 * M' := by exact_mod_cast hM'
        refine congrArg (fun y => exists_rational_intertwiner_of_weight_vanishing _ y / _) (funext fun i => ?_)
        show _ = ((8 * M' * μ i : ℕ) : ℚ) / M
        simp only [Pi.smul_apply, smul_eq_mul, weighted_product_bound, h3]
        push_cast; field_simp; ring
      rw [this]; exact iX _
    refine exists_integral_fourth_power_expansion (κ := power_series_order_ideal g → Fin 2) augmented_inverse_family (U b)
      (ArithmeticMatrixTheory.finite_range_of_local_constancy _ (N := 8 * ((2 * l : ℕ) : ℤ) ^ 2) (by positivity) fun a ν => analytic_ext fun p => ?_) fun a => ?_
    · have e : (8 * ((2 * l : ℕ) : ℤ) ^ 2) • ν = (4 * ((2 * l : ℕ) : ℤ)) • (2 * ((2 * l : ℕ) : ℤ)) • ν := by module
      rw [log_104, log_104, e, ArithmeticMatrixTheory.theta_pair_lattice_translation (sys p), ArithmeticMatrixTheory.linearized_chart_zsmul_left, ArithmeticMatrixTheory.theta_periodic (sys p) (b := 0) (map_aeval_eq_zero_of_ker_le ν a) (by ring), (sys p).z0, one_mul]
    · let c : ((power_series_order_ideal g → Fin 2) → Fin 2) → (power_series_order_ideal g → Fin 2) → analytic_on_complex_ball 𝒮 := fun s μ =>
        algebraic_relation_of_cofinite_specializations 𝒮 (not_mem_of_residue_relations (2 * l) (4 * ((2 * l : ℕ) : ℤ) ^ 2 * (s μ : ℕ) + 2 * ((2 * l : ℕ) : ℤ) * map_aeval_eq_zero_of_ker_le (-a) (weighted_product_bound μ)) / 2 ^ g) *
          U b (((2 * l : ℕ) : ℤ) • weighted_product_bound μ) ^ 3
      have h0 : ∏ s, (U b a ^ 4 - ∑ μ, c s μ * U b (-a + -a + ((2 * l : ℕ) : ℤ) • weighted_product_bound μ)) = 0 := analytic_ext fun p => by
        obtain ⟨s, hs⟩ := theta_quartic_addition_formula (sys p) (number_field_evaluation_estimate M (sym (invariant_form_block b p.1.2.1)) c₀) a
        rw [map_prod, map_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp only [map_sub, map_pow, map_sum, map_mul, c, log_104]
        exact sub_eq_zero.2 hs
      obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 h0
      refine ⟨c s, _, fun μ => (iC _ ?_).mul _ ?_, sub_eq_zero.1 hs⟩
      · rw [div_eq_mul_inv]
        exact (algebraic_of_positive_order hlo_200 _).mul ((isAlgebraic_nat 2).pow g).inv
      · rw [pow_three]; exact (ite_101 μ).mul _ ((ite_101 μ).mul _ (ite_101 μ))
  obtain ⟨h_loc_14065, φ₀, e1, e2⟩ := local_orbit_comparison.homogeneous_system_of_integral_extension p₀ hp₀
  have h_inj_21 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := exists_extrema_of_bounded_zpow hT φ₀ (by rw [funext (option_reindex_eq_iff.1 e1)]; exact h_inj_21)
  have h_loc_10535 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (coordinate_mem_generated T i)).trans (option_reindex_eq_iff.1 e1 i)
  have h_loc_8329 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := augmented_inverse_integrality hE hT.1 augmented_inverse_family (eval_mv_power_series ⟨p₀, hp₀⟩) j (by
    rw [h_loc_11716]; exact lift_unique_1 fun i => by rw [rational_polynomial_eval_var, RingHom.comp_apply, rational_polynomial_eval_var, h_loc_10535])
  choose Z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun k => h1 _ (iC _ (algebraic_of_positive_order hlo_200 k))
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : GeneralPosition_1 g L := ⟨Z, V false, V true, j, affine_height_le_of_pullback_vanishes p₀.2, homogeneous_quotient_span_eq_iff p₀.2⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : divisor_section_space_1 T →+* ℂ, cross_ratio_specialization G c₀ l T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (eval_mv_power_series ⟨p, hp⟩)
    exact ⟨ψ, ⟨option_reindex_eq_iff.2 fun i => hψ _ (coefficient_hom i) _ (h_loc_10535 i), fun i => (hψ _ (iX i) _ (h_loc_8329 i)).symm,
      fun k => hψ _ (iC _ (algebraic_of_positive_order hlo_200 k)) _ (determinant_product_equations_of_fintype k),
      fun a => ⟨hψ _ (iU false a) _ (v2 false a), hψ _ (iU true a) _ (v2 true a)⟩⟩,
      fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, determinant_product_equations_of_fintype, fun a => ⟨v2 false a, v2 true a⟩⟩,
    ⟨option_reindex_eq_iff.2 h_loc_10535, fun i => (h_loc_8329 i).symm, determinant_product_equations_of_fintype, fun a => ⟨v2 false a, v2 true a⟩⟩, h3, fun p hp e => ?_⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext h_loc_8329]; exact h_loc_14065
  · obtain ⟨ψ, ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := exists_extrema_of_bounded_zpow hT ψ (by rw [funext (option_reindex_eq_iff.1 u1), e]; exact h_inj_21)
    obtain ⟨s, hs⟩ := exists_action_comp_embedding hT j j' fun i => by rw [hj' _ (coordinate_mem_generated T i), option_reindex_eq_iff.1 u1 i, e, h_loc_10535]
    have k : ∀ a ∈ divisor_section_space_1 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (algebraic_mem_section_space h)).trans (ha a h)),
      option_reindex_eq_iff.2 fun i => (k _ (coordinate_mem_generated T i)).trans (option_reindex_eq_iff.1 u1 i), fun i => (mem_subfield_of_algebraic_sequence i).trans (k _ (hξ i)).symm,
      fun i => (k _ (map_zeta_ratio_inv_action i)).trans (triple_sub_one_mul_eq_zero i),
      fun a => ⟨(k _ (v1 false a)).trans (u4 a).1, (k _ (v1 true a)).trans (u4 a).2⟩⟩

end SiegelGeometry.weighted_degree_sequence_condition.Int_100
