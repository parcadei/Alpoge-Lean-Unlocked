import P.FieldRangeLeOfRatiosGenerate_M97992
import P.AevalPreservesCongruence_M21707

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integer_exponent_data.W
open MvPolynomial Set Function finite_scale_index.exists_large_orbit_image_subset finite_scale_index.valuation_polynomial_data_1 Matrix
open SiegelGeometry (HomogeneousEliminationData)
open PolynomialMethods (is_dependent_over_set ZeroFreePolydisc)
open PolynomialMethods.M (GermExpressionBound)
section
variable {a : AnalyticDomainData} {T : CompatibleLevelOperators} (pt : ℂˣ × a.Y ≃ T.X) (g : a.G ≃* T.G)
structure ProductCoordinateModel (Γ : Subgroup a.G) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) {e : ℕ} (m : T.PadicComplexRealization)
    (ε : m.κ ≃ (Fin (e + 1) → κ)) (s : ℂ) : Prop where
  norm_kronecker_eq_mul : ∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ
  ev : s ≠ 0 ∧ ∀ y i, T.ev (pt (1, y)) (m.z i) = (∏ l, a.ev y (θ (ε i l))) * s
  deg : m.e = Fintype.card κ + 1
  exists_bounded_eliminant_of_invariant_family : ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l
def derivation_cut_out_in_weight_bound : Prop := ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e R, a.LevelEliminationConditions Γ w θ 𝒯 → T.k = w * (e + 1) →
  (∀ m ε, ProductCoordinateModel pt g Γ θ 𝒯 (e := e) m ε 1 → ∃ c : Alg_100, c ≠ 0 ∧ ∀ I, GermExpressionBound m R (c • m.J I)) →
  ∃ m ε s, ProductCoordinateModel pt g Γ θ 𝒯 (e := e) m ε s ∧ (∀ I, GermExpressionBound m R (m.J I)) ∧ ∃ E : Finset Alg_100, (∀ c ∈ E, is_dependent_over_set R c) ∧
    ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.CompatibleLevelCorrespondences σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
      (∀ y y', ℛ 1 y y' → HomogeneousEliminationData (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.compatible_automorphisms σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
        ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
          ∃ s : ℂˣ, T.orbit_approximation σ Φ A (pt (t, y)) (s • pt (t', y'))
end
theorem zero_free_homogeneous_component {κ : Type} {R : ℕ} {P : MvPolynomial κ Alg_100} (h : ZeroFreePolydisc R P) (j : ℕ) : ZeroFreePolydisc R (homogeneousComponent j P) :=
  ⟨(totalDegree_le_of_support_subset fun d m => mem_support_iff.2 fun z => mem_support_iff.1 m (by
    rw [coeff_homogeneousComponent, z, ite_self])).trans h.1, fun d => by
      rw [coeff_homogeneousComponent]; split_ifs; exacts [h.2 d, PolynomialMethods.AckermannBounds_1.zero_is_dependent (PolynomialMethods.AckermannBounds_1.projective_scaling_pos (h.2 0))]⟩
namespace paired_coordinate_locus_1
variable {a : AnalyticDomainData} {k e : ℕ} {S : paired_coordinate_locus_1 a k} {κ : Type} [Fintype κ] {Z : κ → a.H} {V : κ → S.F} {Γ : Subgroup a.G} {χ : Finset (κ →₀ ℕ)}
theorem coeff_eq_aeval_homogeneous_component_1 (r : ∀ i, S.integral_weight_condition (k * 1) (V i) (Z i)) (P : MvPolynomial κ Alg_100) (j : ℕ) :
    (aeval (fun i => (r i).compare_compatible_matrix_images) P).1.coeff j = aeval V (homogeneousComponent j P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q u v => simp only [map_add, Subalgebra.coe_add, Polynomial.coeff_add, u, v]
  | monomial d c =>
    have h := isHomogeneous_monomial c (rfl : d.degree = _)
    rw [specialize_eq_monomial_aeval r h, Polynomial.coeff_monomial, homogeneousComponent_of_mem h]
    simp only [eq_comm (a := j), apply_ite (aeval V), map_zero]
theorem normalized_coordinate_power_identity {I : Fin (a.n + 1) → κ} {Q : MvPolynomial κ Alg_100} (q : Q.IsHomogeneous (k * (a.n + 1) + 1))
    (h : V (I 0) ^ (k * (a.n + 1)) * S.det_eq_vandermonde_sum (fun b => V (I b.succ) / V (I 0)) ^ k = aeval V Q) (n : V (I 0) ≠ 0) (n' : aeval V Q ≠ 0)
    (π : S.F →+* S.F) (c : ∀ c ∈ Q.coeffs, π (algebraMap Alg_100 _ c) = algebraMap Alg_100 _ c) (r : ∀ i l, V l ≠ 0 → π (V i / V l) = V i / V l)
    (i : κ) : π (V i) * S.exists_section_derivative_matrix π ^ k = V i := by
  replace r := fun i => r i _ n
  have e : aeval V Q = aeval (fun i => V i / V (I 0)) Q * V (I 0) ^ (k * (a.n + 1) + 1) := by
    rw [← homogeneous_aeval_mul q]; simp only [div_mul_cancel₀ _ n]
  have p : π (aeval (fun i => V i / V (I 0)) Q) = aeval (fun i => V i / V (I 0)) Q := by
    rw [aeval_def, eval₂_eq, map_sum]
    exact Finset.sum_congr rfl fun d m => by
      rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]; simp only [r, map_prod, map_pow]
  have d := S.weighted_determinant_map π fun b => V (I b.succ) / V (I 0)
  simp only [r] at d
  rw [e] at h n'
  rw [pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ n)] at h
  have t := congrArg π h
  rw [map_mul, p, map_pow] at t
  rw [← div_mul_cancel₀ (V i) n, map_mul, r, mul_assoc]
  exact congrArg _ (mul_left_cancel₀ (left_ne_zero_of_mul n') (by rw [← mul_assoc, ← t, ← mul_pow, mul_comm (π _), ← d, h]))
variable (m : FreeGradedGenerators Z V Γ e χ)
include m
theorem FreeGradedGenerators.smul {b : Alg_100} (exi_122 : b ≠ 0) : FreeGradedGenerators (fun i => Z i * algebraMap ℂ a.H b.1) (fun i => V i * algebraMap Alg_100 S.F b) Γ e χ := by
  have n : b.1 ≠ 0 := fun z => exi_122 (Subtype.ext z)
  have v : ∀ y f, a.ev y (f * algebraMap ℂ a.H b.1) = a.ev y f * b.1 := fun y f => by rw [map_mul, AlgHom.commutes]; rfl
  refine ⟨fun i => (m.re i).mul (S.integral_weight_const b), m.op, fun i γ g => by rw [map_mul, AlgEquiv.commutes, ← mul_assoc, m.exists_valuation_comparison_family i γ g],
    fun j f u => ?_, m.free, m.zero_free_polydisc_iff_ring_bifiltration, fun y => (m.wz y).imp fun I h => ⟨(v _ _).trans_ne (mul_ne_zero h.1 n), ?_⟩, m.common_positive_degree,
    fun y => (m.p1 y).imp fun c h => ⟨h.1, fun i t => (v _ _).trans_ne (mul_ne_zero (h.2 i t) n)⟩, fun w c u => ?_⟩
  · obtain ⟨P, p, rfl⟩ := m.full j f u
    exact ⟨_, p.C_mul (b.1⁻¹ ^ j), by rw [homogeneous_aeval_mul (p.C_mul _), map_mul, aeval_C, mul_right_comm, ← map_pow, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ n, one_pow, map_one, one_mul]⟩
  · rw [show a.exists_auxiliary_polynomial_degree_bound ((fun i => Z i * algebraMap ℂ a.H b.1) ∘ I) = algebraMap ℂ a.H b.1 ^ _ * a.exists_auxiliary_polynomial_degree_bound (Z ∘ I) from (congrArg det (Matrix.ext fun i => Fin.cases (mul_comm _ _)
      fun p => ((a.d p).leibniz _ _).trans (by rw [Derivation.map_algebraMap, smul_zero, zero_add]; rfl))).trans (det_smul _ _),
      map_mul, map_pow, AlgHom.commutes]
    exact mul_ne_zero (pow_ne_zero _ n) h.2
  obtain ⟨y, h⟩ := m.p2 w c fun j P p z => u j P p (by rw [homogeneous_aeval_mul p, z, zero_mul])
  exact ⟨((Units.mk0 _ n)⁻¹ * y.1, y.2), fun i => (h i).trans (by
    rw [v, pow_one, pow_one, mul_assoc]; exact congrArg _ ((Units.mk0 _ n).mul_inv_cancel_left _).symm)⟩
theorem FreeGradedGenerators.sum_abs_log_finite_places_le {E : Finset Alg_100} (fx : ∀ π : S.F →+* S.F, (∀ c ∈ E, π (algebraMap Alg_100 _ c) = algebraMap Alg_100 _ c) →
    (∀ i l, V l ≠ 0 → π (V i / V l) = V i / V l) → ∀ i, π (V i) * S.exists_section_derivative_matrix π ^ k = V i) {σ : ℂ ≃+* ℂ} {Λ ℛ} (s : ∀ c ∈ E, σ c.1 = c.1)
    (r : a.CompatibleLevelCorrespondences σ Λ ℛ) (l : ∀ N, Λ N ≤ Γ) (p : ∀ y y', ℛ 1 y y' → HomogeneousEliminationData (fun i => σ (a.ev y (Z i))) fun i => a.ev y' (Z i)) :
    ∃ Φ, S.T.compatible_automorphisms σ Φ ∧ (∀ i, Φ (m.dyadic_quadratic_valuation_bound.z i) = m.dyadic_quadratic_valuation_bound.z i) ∧ ∀ N (A : Subgroup a.G), 0 < N → (∀ γ ∈ Λ N, γ ∈ A) → ∀ y y' : S.X,
      ℛ N y.2 y'.2 → ∃ s : ℂˣ, S.T.orbit_approximation σ Φ A y (s • y' : S.X) := by
  have key : ∀ (σ : ℂ ≃+* ℂ) ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.CompatibleLevelCorrespondences σ Λ ℛ → (∀ y y', ℛ 1 y y' →
      HomogeneousEliminationData (fun i => σ (a.ev y (Z i))) fun i => a.ev y' (Z i)) → ∃ π : S.F →+* S.F, (∀ x, CanonicalAnticommutationRelations σ ℛ x (π x)) ∧
        ∀ i, π (V i) * S.exists_section_derivative_matrix π ^ k = V i := fun σ ℛ s r p =>
    (exists_anticommuting_endomorphism r).imp fun π q => ⟨q, fx π (fun c h => (anticommutation_partner_unique r (q _) (algebraic_constant_anticommutation c)).trans (congrArg _ (Subtype.ext (s c h)))) fun i j n =>
      have n := mt (m.re j).z.1 n
      have h := (m.re i).hol_100 (m.re j) n
      anticommutation_partner_unique r (q _) ⟨1, one_pos, _, _, _, _, n, n, h, h, fun y y' z => (p y y' z).imp fun c z => ⟨z.1, congrFun z.2 i, congrFun z.2 j⟩⟩⟩
  obtain ⟨π, q, f⟩ := key σ ℛ s r p
  obtain ⟨π', q', f'⟩ := key σ.symm _ (fun c h => σ.symm_apply_eq.2 (s c h).symm) (compatible_level_correspondences_symm r) fun y' y z =>
    (p y y' z).elim fun c z => ⟨σ.symm c⁻¹, by simp [z.1], _root_.funext fun i => conjugate_orbit_symm z.1 (congrFun z.2 i)⟩
  refine ⟨algebraic_adjoin_of_dimension_gap (fun x => anticommutation_partner_unique r (q _) (q' x).symm) (fun x => anticommutation_partner_unique (compatible_level_correspondences_symm r) (q' _) (q x).symm)
    (trace_span_of_paired_scalars r m q f) (trace_span_of_paired_scalars (compatible_level_correspondences_symm r) m q' f'), S.automorphism_compatible_of_map_constants (fun _ => rfl) fun c => ⟨_, rfl, anticommutation_partner_unique r (q _) (algebraic_constant_anticommutation c)⟩,
    fun i => Subtype.ext (real_part_coordinate_eq m f i), fun N A n h y y' z => ?_⟩
  obtain ⟨c, c0, d⟩ := p _ _ (((r.tot N n).2.2 _ _ z).2 1 (one_dvd N))
  have c1 := mul_ne_zero c0 y'.1.ne_zero
  exact ⟨.mk0 _ (div_ne_zero ((map_ne_zero σ).2 y.1.ne_zero) c1), fun g z' => aeval_preserves_congruence r m q f (fun _ => rfl) n (l N)
    (y := y) (y' := _ • y') (c := c) z (congrFun d) ((mul_left_comm _ _ _).trans (div_mul_cancel₀ _ c1)) g fun γ o => z' γ (h γ o)⟩
omit m in
theorem dedekind_condition_of_paired_locus (S : paired_coordinate_locus_1 a k) : derivation_cut_out_in_weight_bound (a := a) (T := S.T) (.refl _) (.refl _) := fun Γ w κ _ θ 𝒯 e R b hk H => by
  classical
  replace hk : k = w * (e + 1) := hk
  obtain ⟨v, u, -⟩ := S.polynomial_sum_range_bound b.toAnalyticParametrization
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset ((Fin (e + 1) → κ) →₀ ℕ), ∀ c, c ∈ χ ↔
      c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l :=
    ⟨_, fun _ => Finset.mem_filter.trans (and_congr_left' (Finsupp.finite_of_degree_eq _).mem_toFinset)⟩
  have m := supported_monomial_degree_bound b u hk hχ
  obtain ⟨c, c0, h⟩ := H m.dyadic_quadratic_valuation_bound (.refl _) ⟨fun _ => Iff.rfl, ⟨one_ne_zero, fun y i => (eval_monomial_section_1 (m.re i) rfl (1, y)).trans
    (congrArg₂ (· * ·) (map_prod _ _ _) (one_pow 1))⟩, rfl, hχ⟩
  choose P p1 p2 using h
  have c1 := inv_ne_zero c0
  have c2 : c⁻¹.1 ≠ 0 := fun z => c1 (Subtype.ext z)
  have m' := m.smul c1
  have z : ∀ y (i : Fin (e + 1) → κ), a.ev y ((∏ l, θ (i l)) * algebraMap ℂ a.H c⁻¹.1) = (∏ l, a.ev y (θ (i l))) * c⁻¹.1 :=
    fun y i => by rw [map_mul, map_prod, AlgHom.commutes]; rfl
  have q := fun I => homogeneousComponent_isHomogeneous (k * (a.n + 1) + 1) (P I)
  replace p2 := fun I => ((Polynomial.coeff_smul _ _ _).trans (congrArg _ (Polynomial.coeff_monomial_same _ _))).symm.trans
    ((congrArg (fun f : S.R => f.1.coeff (k * (a.n + 1) + 1)) (p2 I)).trans (coeff_eq_aeval_homogeneous_component_1 m.re (P I) _))
  have projection_eq_of_bracket_eq_zero : ∀ I : Fin (a.n + 1) → Fin (e + 1) → κ, ((∏ l, v (I 0 l)) * algebraMap Alg_100 S.F c⁻¹) ^ (k * (a.n + 1)) * S.det_eq_vandermonde_sum (fun b =>
      (∏ l, v (I b.succ l)) * algebraMap Alg_100 S.F c⁻¹ / ((∏ l, v (I 0 l)) * algebraMap Alg_100 S.F c⁻¹)) ^ k =
      aeval (fun i : Fin (e + 1) → κ => (∏ l, v (i l)) * algebraMap Alg_100 S.F c⁻¹) (homogeneousComponent (k * (a.n + 1) + 1) (P I)) :=
    fun I => ((homogeneous_aeval_mul (q I) _ _).trans ((congrArg (· * _) (p2 I).symm).trans (by
      have t : algebraMap Alg_100 S.F c * algebraMap Alg_100 S.F c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ c0, map_one]
      simp only [mul_div_mul_right _ _ (right_ne_zero_of_mul_eq_one t), Algebra.smul_def]
      rw [pow_succ', mul_mul_mul_comm, t, one_mul, mul_pow, mul_right_comm]))).symm
  obtain ⟨y⟩ := exists_algebraic_specialization_unit a
  obtain ⟨I, n, n'⟩ := m'.wz y
  replace n := mt (fun z => (congrArg (a.ev y) z).trans (map_zero _)) n
  refine ⟨m'.dyadic_quadratic_valuation_bound, .refl _, c⁻¹.1, ⟨fun _ => Iff.rfl, ⟨c2, fun y i => (eval_monomial_section_1 (m'.re i) rfl (1, y)).trans
    ((congrArg₂ (· * ·) (z y i) (one_pow 1)).trans (mul_one _))⟩, rfl, hχ⟩, fun I => ⟨_, zero_free_homogeneous_component (p1 I) _,
      Subtype.ext ((congrArg _ (projection_eq_of_bracket_eq_zero I)).trans (specialize_eq_monomial_aeval m'.re (q I)).symm)⟩, _, fun x t => ?_, fun σ Λ ℛ s r l p =>
    (m'.sum_abs_log_finite_places_le (normalized_coordinate_power_identity (q I) (projection_eq_of_bracket_eq_zero I) (mt (m'.re _).z.2 n) ((projection_eq_of_bracket_eq_zero I).symm.trans_ne (mt (integral_weight_coordinate_ratios m'.re n).z.2 (pow_ne_zero _ fun z =>
      n' ((congrArg _ z).trans (map_zero _)))))) s r l fun y y' t => ?_).imp fun Φ f => ⟨f.1, f.2.1, fun N A o h y y' t t' =>
        f.2.2 N A o h (t, y) (t', y')⟩⟩
  · obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 t
    exact (zero_free_homogeneous_component (p1 I) _).2 d
  obtain ⟨d, d0, t⟩ := p y y' t
  have curve_point_vanishing_of_fiber_hypotheses := (map_ne_zero σ).2 c2
  refine ⟨d ^ (e + 1) * c⁻¹.1 / σ c⁻¹.1, div_ne_zero (mul_ne_zero (pow_ne_zero _ d0) c2) curve_point_vanishing_of_fiber_hypotheses, _root_.funext fun i => ?_⟩
  simp only [z, Pi.smul_apply, smul_eq_mul, map_mul σ, map_prod σ, fun i => show a.ev y' (θ i) = d * σ (a.ev y (θ i)) from congrFun t i,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [mul_comm _ (σ _), ← mul_assoc, div_mul_cancel₀ _ curve_point_vanishing_of_fiber_hypotheses, mul_right_comm]
end paired_coordinate_locus_1
end finite_scale_index.integer_exponent_data.W
namespace finite_scale_index.integer_exponent_data.W
open finite_scale_index.valuation_polynomial_data_1
theorem exists_level_operators_of_finite_stabilizer (a : AnalyticDomainData) (k : ℕ) (c : a.FiniteIndexStabilizerSubgroup k) : ∃ T : CompatibleLevelOperators, T.k = k ∧ ∃ K : a.ProjectiveBoxChart T, derivation_cut_out_in_weight_bound K.pt K.g := by
  classical
  obtain ⟨S⟩ := nonempty_paired_locus c
  refine ⟨S.T, rfl, ⟨.refl _, .refl _, fun _ _ _ => rfl, fun γ y => ⟨S.bounded_doubled_coordinates γ y, Prod.ext (mul_div_cancel _ _).symm rfl, rfl⟩,
    fun _ => Iff.rfl, ⟨fun γ => S.automorphism_compatible_of_map_constants (fun _ => rfl) fun c => ⟨c, rfl, paired_coordinate_locus_1.action_algebra_map γ c⟩, rfl⟩,
    fun b => ⟨(S.r b).eval 1, fun y => (Polynomial.eval₂_at_one (a.ev y).toRingHom).symm⟩, fun A o i f m => ?_,
    fun Γ w κ _ θ 𝒯 e b hk => ?_⟩, S.dedekind_condition_of_paired_locus⟩
  · obtain ⟨l, c, x, h, q, rfl⟩ := S.height_comparison_of_local_bounds o m
    exact ⟨l, c, fun t => (q t).1.compare_compatible_matrix_images, fun t => ⟨paired_coordinate_locus_1.coefficient_bound_of_algebraic_independence.2 ⟨_, _, (q t).1, rfl⟩, fun γ g => Subtype.ext ((S.section_derivative_monomial γ rfl).trans
      (congrArg _ ((q t).2 γ g)))⟩, fun y => (map_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => (map_smul _ _ _).trans
        (congrArg _ ((paired_coordinate_locus_1.eval_monomial_section_1 (q t).1 rfl (1, y)).trans ((congrArg _ (one_pow i)).trans (mul_one _))).symm))⟩
  replace hk : k = w * (e + 1) := hk
  obtain ⟨v, u, E, fx⟩ := S.polynomial_sum_range_bound b.toAnalyticParametrization
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset ((Fin (e + 1) → κ) →₀ ℕ), ∀ c, c ∈ χ ↔
      c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l :=
    ⟨_, fun _ => Finset.mem_filter.trans (and_congr_left' (Finsupp.finite_of_degree_eq _).mem_toFinset)⟩
  have m := paired_coordinate_locus_1.supported_monomial_degree_bound b u hk hχ
  refine ⟨m.dyadic_quadratic_valuation_bound, .refl _, fun _ => Iff.rfl, fun y i => (paired_coordinate_locus_1.eval_monomial_section_1 (m.re i) rfl (1, y)).trans ((congrArg _ (one_pow 1)).trans
    ((mul_one _).trans (map_prod _ _ _))), fun A _ => A.card_le_univ.trans (Nat.le_succ _), hχ, E, fun σ Λ ℛ s r l p => ?_⟩
  have key : ∀ (σ : ℂ ≃+* ℂ) ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.CompatibleLevelCorrespondences σ Λ ℛ → (∀ y y', ℛ 1 y y' →
      SiegelGeometry.HomogeneousEliminationData (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ π : S.F →+* S.F, (∀ x, paired_coordinate_locus_1.CanonicalAnticommutationRelations σ ℛ x (π x)) ∧
        ∀ I : Fin (e + 1) → κ, π (∏ l, v (I l)) * S.exists_section_derivative_matrix π ^ k = ∏ l, v (I l) := fun σ ℛ s r p =>
    (paired_coordinate_locus_1.exists_anticommuting_endomorphism r).imp fun π q => ⟨q, fun I => Eq.trans (by
      rw [congrArg (S.exists_section_derivative_matrix π ^ ·) hk]; simp [Finset.prod_mul_distrib, pow_mul]) (Finset.prod_congr rfl fun t _ => fx π
      (fun c h => (paired_coordinate_locus_1.anticommutation_partner_unique r (q _) (paired_coordinate_locus_1.algebraic_constant_anticommutation c)).trans (congrArg _ (Subtype.ext (s c h)))) (fun i j x n h => paired_coordinate_locus_1.anticommutation_partner_unique r (q x)
        ⟨1, one_pos, _, _, _, _, n, n, h, h, fun y y' z => (p y y' z).imp fun c z =>
          ⟨z.1, congrFun z.2 i, congrFun z.2 j⟩⟩) (I t))⟩
  obtain ⟨π, q, f⟩ := key σ ℛ s r p
  obtain ⟨π', q', f'⟩ := key σ.symm _ (fun c h => σ.symm_apply_eq.2 (s c h).symm) (paired_coordinate_locus_1.compatible_level_correspondences_symm r) fun y' y z =>
    (p y y' z).elim fun c z => ⟨σ.symm c⁻¹, by simp [z.1], funext fun i => paired_coordinate_locus_1.conjugate_orbit_symm z.1 (congrFun z.2 i)⟩
  refine ⟨paired_coordinate_locus_1.algebraic_adjoin_of_dimension_gap (fun x => paired_coordinate_locus_1.anticommutation_partner_unique r (q _) (q' x).symm) (fun x => paired_coordinate_locus_1.anticommutation_partner_unique (paired_coordinate_locus_1.compatible_level_correspondences_symm r) (q' _) (q x).symm)
    (paired_coordinate_locus_1.trace_span_of_paired_scalars r m q f) (paired_coordinate_locus_1.trace_span_of_paired_scalars (paired_coordinate_locus_1.compatible_level_correspondences_symm r) m q' f'), S.automorphism_compatible_of_map_constants (fun _ => rfl) fun c => ⟨_, rfl, paired_coordinate_locus_1.anticommutation_partner_unique r (q _) (paired_coordinate_locus_1.algebraic_constant_anticommutation c)⟩,
    fun i => Subtype.ext (paired_coordinate_locus_1.real_part_coordinate_eq m f i), fun N A n h y y' t t' z => ?_⟩
  obtain ⟨c, c0, d⟩ := p y y' (((r.tot N n).2.2 y y' z).2 1 (one_dvd N))
  have c1 := mul_ne_zero (pow_ne_zero (e + 1) c0) t'.ne_zero
  refine ⟨.mk0 _ (div_ne_zero ((map_ne_zero σ).2 t.ne_zero) c1), fun g z' => paired_coordinate_locus_1.aeval_preserves_congruence r m q f (fun _ => rfl) n (l N)
    (y := (t, y)) (c := c ^ (e + 1)) z (fun I => ?_) ((mul_left_comm _ _ _).trans (div_mul_cancel₀ _ c1)) g
    fun γ o => z' γ (h γ o)⟩
  show a.ev y' _ = _ * σ (a.ev y _)
  simp [fun i => show a.ev y' (θ i) = c * σ (a.ev y (θ i)) from congrFun d i, Finset.prod_mul_distrib]

end finite_scale_index.integer_exponent_data.W
