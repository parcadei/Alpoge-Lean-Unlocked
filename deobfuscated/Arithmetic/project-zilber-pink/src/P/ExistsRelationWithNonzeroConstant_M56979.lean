import P.AlgebraicIndependentOfAdjoinEqTop_M82925
import P.IsIntegralOfPrimeLocalTests_M83796
import P.BoundedLatticePairs_M92253

set_option autoImplicit false

noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.TorsionUniformization_1
open Polynomial finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.integer_exponent_data finite_scale_index.analytic_on_complex_ball.P
open integral_matrix_polynomial_bound (trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses pairing_condition_of_abs_det_le)
open G (period_comparison_family mk matrix_lattice_of_coprime_level mul_mem_evaluation_subspace_1 extension_apply_of_mem_2)

variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) {F F' : T.X → ℂ} {j : ℕ} {y : complex_coordinate_condition D.n ℝ}

theorem scaled_span_pow_mul_mem {f : ℕ → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i, f i ∈ D.affine_pullback_mem) (s : Finset ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ∑ i ∈ s, ‖f i y‖ + 1 ≤ C * (1 + ‖y‖) ^ k := by
  choose C k b using fun i => (h i).2
  refine ⟨∑ i ∈ s, |C i| + 1, ∑ i ∈ s, k i, fun y hy => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i hi => (b i y hy).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (analytic_on_complex_ball.P.one_le_log_norm_discr_sum y)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (analytic_on_complex_ball.P.one_le_log_norm_discr_sum y))

theorem projection_mem (x : T.X) : o.pr x ∈ D.X :=
  o.im.1.le ⟨x, rfl⟩

theorem exists_approx_of_decomposition_invariant (x : T.X) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) :=
  (o.im.2 _ _).1 (o.sc _ (projection_mem o x)).1

theorem homogeneous_ext_of_section (a : SurjectiveParabolicLieEndomorphism j F) (b : SurjectiveParabolicLieEndomorphism j F') (e : ∀ y ∈ D.X, F (o.sec y) = F' (o.sec y)) (x : T.X) : F x = F' x := by
  obtain ⟨s, k⟩ := exists_approx_of_decomposition_invariant o x
  rw [k, a, b, e _ (projection_mem o x)]

theorem parabolic_automorphism_smul (a : SurjectiveParabolicLieEndomorphism j F) (g : T.G) : SurjectiveParabolicLieEndomorphism j fun x => F (g • x) := fun s x => by
  simp only [T.adjoint_commutator_estimate]; exact a s _

theorem orbit_matrix_hom (g : T.G) : D.Hom D (o.mat g) :=
  ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1

theorem exists_computable_theta_level (a : SurjectiveParabolicLieEndomorphism j F) (g : T.G) (h : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses (o.mat g)) y ^ (T.k * j) ≠ 0 ∧
    F (o.sec (trdeg_of_independent_coordinate_polynomials (o.mat g) y)) = D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses (o.mat g)) y ^ (T.k * j) * F (g • o.sec y) := by
  obtain ⟨s, e, k⟩ := (o.sc y h).2 g
  rw [e, a, pow_mul, ← k]
  exact ⟨pow_ne_zero _ s.ne_zero, rfl⟩

theorem ranked_value_space_of_polynomial_relations {γ : matrix_transformation_group D.n} {g : T.G} (e : o.mat g = pairing_condition_of_abs_det_le γ.1) : intermediate_field_of_polynomial_hypotheses (o.mat g) = analytic_on_complex_ball.local_parameter D γ ∧ ∀ y, trdeg_of_independent_coordinate_polynomials (o.mat g) y = arithmeticAction_1 γ y :=
  e ▸ ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, congrFun (local_approximation_bound.action_matrix_mul_vec γ)⟩

def polynomial_eval_at_point (x : T.X) : (period_comparison_family D)[X] →ₐ[ℂ] ℂ := aevalTower (G.ev ⟨_, projection_mem o x⟩) (exists_approx_of_decomposition_invariant o x).choose.1
include m

theorem section_eval_eq_eval_map (s : ℂˣ) (h : y ∈ D.X) (P : (period_comparison_family D)[X]) : polynomial_eval_at_point o (s • o.sec y) P = P.eval₂ (G.ev ⟨y, h⟩ : period_comparison_family D →+* ℂ) s.1 := by
  have e : o.pr (s • o.sec y) = y := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm.trans (o.sc y h).1
  obtain ⟨I, n, -⟩ := m.scalar_eq_zero_of_tangent_relation (o.sec y)
  have k := congrArg (T.ev · (m.z (I 0))) ((exists_approx_of_decomposition_invariant o (s • o.sec y)).choose_spec.trans (congrArg (_ • o.sec ·) e))
  exact congrArg₂ (fun (a : D.X) b => P.eval₂ (G.ev a : period_comparison_family D →+* ℂ) b) (Subtype.ext e) (mul_right_cancel₀
    (left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n)) (by simpa only [m.map_zeta_ratio_inv_action (I 0) _ (o.sec y), pow_one] using k.symm))

theorem eval_monomial_section (a : period_comparison_family D) : SurjectiveParabolicLieEndomorphism j (polynomial_eval_at_point o · (monomial j a)) ∧ ∀ y (h : y ∈ D.X), polynomial_eval_at_point o (o.sec y) (monomial j a) = a.1 ⟨y, h⟩ := by
  refine ⟨fun s x => ?_, fun y h => ?_⟩
  · obtain ⟨t, k⟩ := exists_approx_of_decomposition_invariant o x
    rw [k, smul_smul]
    simp only [section_eval_eq_eval_map o m _ (projection_mem o x), eval₂_monomial, Units.val_mul]
    ring
  · have := section_eval_eq_eval_map o m 1 h (monomial j a)
    rwa [one_smul, eval₂_monomial, Units.val_one, one_pow, mul_one] at this

theorem mono (a : SurjectiveParabolicLieEndomorphism j F) (b : (fun y => F (o.sec y)) ∈ D.affine_pullback_mem) : ∃ P, ∀ x, polynomial_eval_at_point o x P = F x :=
  ⟨_, homogeneous_ext_of_section o (eval_monomial_section o m (mk b)).1 a (eval_monomial_section o m (mk b)).2⟩

theorem section_eval_mem_affine_pullback (P : (period_comparison_family D)[X]) : (fun y => polynomial_eval_at_point o (o.sec y) P) ∈ D.affine_pullback_mem :=
  mem_of_eq_on_domain (mul_mem_evaluation_subspace_1 (P.eval 1)) fun y h => by
    have := section_eval_eq_eval_map o m 1 h P
    rw [one_smul, Units.val_one, eval₂_at_one] at this
    exact this.trans (extension_apply_of_mem_2 _ h).symm

theorem eq_of_polynomial_eval_eq (P Q : (period_comparison_family D)[X]) (e : ∀ x, polynomial_eval_at_point o x P = polynomial_eval_at_point o x Q) : P = Q :=
  Polynomial.ext fun n => Subtype.ext (funext fun y => by
    have := eq_of_infinite_eval_eq (P.map (G.ev y : period_comparison_family D →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans (((section_eval_eq_eval_map o m (.mk0 s z) y.2 P).symm.trans ((e _).trans
        (section_eval_eq_eval_map o m (.mk0 s z) y.2 Q))).trans (eval_map _ _).symm))
    exact (coeff_map _ n).symm.trans ((congrArg (coeff · n) this).trans (coeff_map _ n)))

theorem exi_102 (f : T.R) : ∃ P, ∀ x, polynomial_eval_at_point o x P = T.ev x f := by
  obtain ⟨N, g, a, rfl⟩ := T.transfer_invariant_valuation_predicate f
  choose P e using fun j => (T.exists_finite_valuation_neighborhood (g j)).elim fun A k => ((o.op A).1 k.1).elim fun M t => mono o m (a j)
    ((o.exists_valuation_comparison_family M j (fun y => T.ev (o.sec y) (g j)) t.1).2 ⟨1, 1, fun _ => g j, fun _ => ⟨a j, fun b γ u v => k.2 b (t.2 b γ u v)⟩,
      fun y _ => by simp⟩).1
  exact ⟨∑ j ∈ Finset.range N, P j, fun x => by simp [e]⟩

variable (Y : G.IrreducibleChartCriterion) {C : D.LevelIndexedCoordinateFamily} {M : ℕ} (p : 0 < M) (i : Is o 1 C M m)
include Y in
theorem eventually_analytic_orbit_relation (g : T.G) (P : (period_comparison_family D)[X]) : ∃ Q, ∀ x, polynomial_eval_at_point o x Q = polynomial_eval_at_point o (g⁻¹ • x) P := by
  obtain ⟨c, -⟩ := Y.matrix_reduction_of_auxiliary_bounds D
  induction P using Polynomial.induction_on' with
  | add _ _ a b => exact ⟨a.choose + b.choose, fun x => by rw [map_add, map_add, a.choose_spec, b.choose_spec]⟩
  | monomial j a =>
    refine mono o m (parabolic_automorphism_smul (eval_monomial_section o m a).1 g⁻¹) (mem_of_eq_on_domain (G.affine_pullback_comp c c Y.hc Y.ce (orbit_matrix_hom o g⁻¹) (mul_mem (S := Subalgebra ℂ _)
      (s := intertwining_condition D) (pow_mem (automorphy_factor_mem Y.cn (intermediate_field_of_polynomial_hypotheses (o.mat g))) (T.k * j)) (section_eval_mem_affine_pullback o m (monomial j a)))) fun y h => ?_)
    have := (exists_computable_theta_level o (parabolic_automorphism_smul (eval_monomial_section o m (j := j) a).1 g⁻¹) g (y := trdeg_of_independent_coordinate_polynomials (o.mat g⁻¹) y) ((orbit_matrix_hom o g⁻¹).2 y h)).2
    rw [← G.action_iff_mul_action, ← map_mul, mul_inv_cancel, map_one, G.trace_one_ne_zero_of_finite_extension] at this
    simp only [inv_smul_smul] at this
    exact this

include i

theorem subgroup_mem_iff_exists_level_matrix (g : T.G) : g ∈ m.Γ ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, o.mat g = pairing_condition_of_abs_det_le γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using i.norm_kronecker_eq_mul g

include p in
theorem relation_height_data (a : SurjectiveParabolicLieEndomorphism j F) (b : (fun y => F (o.sec y)) ∈ D.affine_pullback_mem) (k : ∀ g ∈ m.Γ, ∀ x, F (g • x) = F x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, F x = ∑ i, c i * T.ev x (b i) := by
  obtain ⟨l, c, g, g1, g2⟩ := (o.exists_valuation_comparison_family M j _ p).1 ⟨b, fun γ u y h => by
    obtain ⟨g, e⟩ := (o.inj.2 (pairing_condition_of_abs_det_le γ.1)).2 (G.compatible_presentation_maps.exists_congruent_factor (β := pairing_condition_of_abs_det_le γ⁻¹.1) ⟨(G.congruence_subgroup_decomposition u).2.2, (G.congruence_subgroup_decomposition (inv_mem u)).2.2,
      by rw [← G.coordinate_map_mul_vec, inv_mul_cancel]; exact L.matrix_lift_one, by rw [← G.coordinate_map_mul_vec, mul_inv_cancel]; exact L.matrix_lift_one⟩)
    have := (exists_computable_theta_level o a g h).2
    rwa [(ranked_value_space_of_polynomial_relations o e).1, (ranked_value_space_of_polynomial_relations o e).2, k g ((subgroup_mem_iff_exists_level_matrix o m i g).2 ⟨γ, u, e⟩)] at this⟩
  exact ⟨l, c, g, homogeneous_ext_of_section o a (fun s x => by simp only [fun i => (g1 i).1 s x, Finset.mul_sum, mul_left_comm]) g2⟩

include Y in
theorem zero_free_polydisc_iff_ring_bifiltration {A : Subgroup T.G} (l : A ≤ m.Γ) (x : T.X) {g : T.G} (u : g ∈ m.Γ) (n : g ∉ A) :
    ∃ P, (∀ a ∈ A, ∀ y, polynomial_eval_at_point o (a • y) P = polynomial_eval_at_point o y P) ∧ polynomial_eval_at_point o (g • x) P ≠ polynomial_eval_at_point o x P := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (matrix_transformation_group D.n), ∀ γ, γ ∈ Λ ↔ γ ∈ D.norm_kronecker_eq_mul M ∧ ∃ a ∈ A, o.mat a = pairing_condition_of_abs_det_le γ.1 :=
    ⟨D.norm_kronecker_eq_mul M ⊓ (A.map o.mat.toHomUnits).comap (Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom), fun γ =>
      and_congr_right' (exists_congr fun a => and_congr_right' Units.ext_iff)⟩
  obtain ⟨b, -, s⟩ := Y.zero_free_polydisc_iff_ring_bifiltration D Λ fun γ h => fib_100.generated_le_of_subset (one_dvd M) ((hΛ γ).1 h).1
  obtain ⟨f, q, f1, pair_eq_code_of_equality⟩ := s _ (projection_mem o (g • x)) {o.pr x} (Set.singleton_subset_iff.2 (projection_mem o x)) (Set.finite_singleton _) (by
    rintro ⟨γ, h, _, rfl, e⟩
    obtain ⟨-, a, v, w⟩ := (hΛ γ).1 h
    obtain ⟨t, k⟩ := (o.im.2 _ _).1 (e.trans (((ranked_value_space_of_polynomial_relations o w).2 _).symm.trans (o.eqv a x).symm))
    exact n (inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem u) (l v)) x t (by rw [mul_smul, k, T.adjoint_commutator_estimate, inv_smul_smul])) ▸ v))
  obtain ⟨w, -, r, -⟩ := id q
  obtain ⟨e1, e2⟩ := eval_monomial_section o m (j := w) (mk (b q) ^ T.k)
  replace e2 : ∀ y ∈ D.X, polynomial_eval_at_point o (o.sec y) (monomial w (mk (b q) ^ T.k)) = f y ^ T.k := e2
  have v : ∀ x, polynomial_eval_at_point o x (monomial w (mk (b q) ^ T.k)) = 0 ↔ f (o.pr x) = 0 := fun x => by
    obtain ⟨t, k⟩ := exists_approx_of_decomposition_invariant o x
    rw [show polynomial_eval_at_point o x _ = t.1 ^ w * f (o.pr x) ^ T.k from
      ((congrArg (polynomial_eval_at_point o · _) k).trans (e1 t _)).trans (congrArg _ (e2 _ (projection_mem o x)))]
    simp [T.kpos.ne']
  refine ⟨_, fun a h => homogeneous_ext_of_section o (parabolic_automorphism_smul e1 a) e1 fun y t => ?_, fun z => f1 ((v _).1 (z.trans ((v x).2 (pair_eq_code_of_equality _ rfl))))⟩
  obtain ⟨γ, c, e⟩ := (subgroup_mem_iff_exists_level_matrix o m i a).1 (l h)
  obtain ⟨z, k⟩ := exists_computable_theta_level o e1 a t
  refine mul_left_cancel₀ z (k.symm.trans ?_)
  rw [e2 (trdeg_of_independent_coordinate_polynomials (o.mat a) y) ((orbit_matrix_hom o a).2 y t), e2 y t, (ranked_value_space_of_polynomial_relations o e).1, (ranked_value_space_of_polynomial_relations o e).2, r γ ((hΛ γ).2 ⟨c, a, h, e⟩) y t]
  ring

def pderiv_weighted_sum_homogeneous (real_imag_entry_realizations : analytic_integral_condition) : commutator_eq_pairing_smul m where
  H := (period_comparison_family D)[X]
  dom := have := G.prime_quotient_substitution_relations Y (D := D); inferInstance
  isi_100 := have := G.prime_quotient_substitution_relations Y (D := D); have := G.isi_100 (Y.matrix_reduction_of_auxiliary_bounds D).choose Y real_imag_entry_realizations; inferInstance
  ev := polynomial_eval_at_point o
  inj := eq_of_polynomial_eval_eq o m
  transfer_invariant_valuation_predicate P := ⟨_, _, fun j => (eval_monomial_section o m (P.coeff j)).1, P.as_sum_range⟩
  inc := exi_102 o m
  eventually_analytic_orbit_relation := eventually_analytic_orbit_relation o m Y
  full _ P a := relation_height_data o m p i a (section_eval_mem_affine_pullback o m P)
  zero_free_polydisc_iff_ring_bifiltration _ l x _ := zero_free_polydisc_iff_ring_bifiltration o m Y i l x

omit o m p i in
theorem polynomial_condition_of_entry_realizations (Y : G.IrreducibleChartCriterion) (real_imag_entry_realizations : analytic_integral_condition) : extension_with_monic_germ_criterion := fun D C M T o m p _ i => by
  obtain ⟨h, e1, e2⟩ : ∃ h : commutator_eq_pairing_smul m, (∀ P, (fun y => h.ev (o.sec y) P) ∈ D.affine_pullback_mem) ∧
      ∀ j F, SurjectiveParabolicLieEndomorphism j F → (fun y => F (o.sec y)) ∈ D.affine_pullback_mem → ∃ P, ∀ x, h.ev x P = F x :=
    ⟨pderiv_weighted_sum_homogeneous o m Y p i real_imag_entry_realizations, section_eval_mem_affine_pullback o m, fun _ _ => mono o m⟩
  refine ⟨h.exists_ring_maps_with_nilpotent_images, h.dyadic_quadratic_valuation_bound, h.ext, h.analytic_growth_of_local_bounds o.can.1, fun j F a => ⟨fun ⟨f, e⟩ => ⟨(mem_of_eq_on_domain (e1 f.1) fun y _ => (e _).symm).1,
    _, monic_X_sub_C f, fun y => by simp [e]⟩, fun ⟨b, P, p1, p2⟩ => ?_⟩⟩
  obtain ⟨c, k, g⟩ := scaled_span_pow_mul_mem (fun l => e1 (P.coeff l).1) (Finset.range P.natDegree)
  obtain ⟨Q, q⟩ := e2 j F a ⟨b, c, k, fun y t => by
    have := G.coordinate_derivative_of_simple_root (p1.map (h.exists_ring_maps_with_nilpotent_images.ev (o.sec y) : h.exists_ring_maps_with_nilpotent_images.R →+* ℂ)) (a := F (o.sec y)) (b := 1)
      (by rw [scaleRoots_one, eval_map]; exact p2 _)
    rw [p1.natDegree_map, norm_one, mul_one, Finset.sum_congr rfl fun l _ => congrArg norm (coeff_map _ l)] at this
    exact this.trans (g y t)⟩
  exact ⟨⟨Q, isIntegral_trans (A := h.LieRepresentationData) _ ⟨P, p1, h.inj _ _ fun x => (hom_eval₂ (R := h.LieRepresentationData) P _ (h.ev x : h.H →+* ℂ) Q).trans
    (((congrArg (P.eval₂ _) (q x)).trans (p2 x)).trans (map_zero _).symm)⟩⟩, q⟩

end finite_scale_index.ValuationLinearAlgebra.TorsionUniformization_1
