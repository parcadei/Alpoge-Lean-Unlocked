import P.EtaleSolutionProductRatio_M66869
import P.FieldRangeLeOfRatiosGenerate_M20186
import P.MemOfCoordinateExtension_M83225
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.Y
open Matrix Complex Filter Topology Metric
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition zilber_pink_height_bound_13 analytic_matrix_condition_17)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra matrix_condition_mul_1 product_automorphism_inv)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients complex_structure_mul_projection_1 local_parameter_action_1)
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {g : transform_compatible D.n ℂ}

theorem eq_zero_of_recursive_divisibility : D.co x x = 0 := by
  rw [IsHypersurfacePresentation.co, show D.pm x *ᵥ block_mem_lie_algebra_iff x = 0 from N.AnalyticDerivatives.transformed_matrix_kills_kernel (N.AnalyticDerivatives.ad_mul_vec_self_1 _), mulVec_zero, smul_zero]
theorem e_two_zero : D.e2 0 = 1 := by rw [IsHypersurfacePresentation.e2, L.ad_zero_2]; simp
theorem automorphy_factor_eq_det (g : transform_compatible D.n ℂ) (x : complex_coordinate_condition D.n ℝ) : D.automorphy_factor_pow_ne_zero_and_continuous g x = D.automorphy_factor_pow_ne_zero_and_continuous (g * D.e2 (D.co D.y₀ x)) D.y₀ := by
  rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, eq_zero_of_recursive_divisibility, e_two_zero, mul_one, mul_assoc _ g]
theorem automorphy_factor_mem_ring {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → transform_compatible D.n ℂ} (h : theta_conjugation_relation 𝓡 A) (x : complex_coordinate_condition D.n ℝ) :
    (fun p => D.automorphy_factor_pow_ne_zero_and_continuous (A p) x) ∈ 𝓡 := by
  have k := ((((theta_conjugation_relation.const (D.exi_101 D.y₀)).mul h).mul (theta_conjugation_relation.const (D.e2 (D.co D.y₀ x)))).mul (theta_conjugation_relation.const (D.exi_101 D.y₀))).add
    (theta_conjugation_relation.const (1 - D.exi_101 D.y₀))
  convert sum_mem fun (σ : Equiv.Perm (Fin D.n)) (_ : σ ∈ Finset.univ) => 𝓡.smul_mem
    (prod_mem fun i (_ : i ∈ Finset.univ) => k (σ i) i) ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  ext p
  simp only [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, det_apply', Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
def transform_point (x : complex_coordinate_condition D.n ℝ) (g : transform_compatible D.n ℂ) : complex_coordinate_condition D.n ℝ := Classical.epsilon (real_pair_transform_condition D g x)
theorem chosen_value_spec (h : ∃ y, real_pair_transform_condition D g x y) : real_pair_transform_condition D g x (transform_point x g) := Classical.epsilon_spec h
theorem map_of_real_mul_vec_eq_complexify (g : transform_compatible D.n ℝ) (w : complex_coordinate_condition D.n ℝ) : g.map ofReal *ᵥ block_mem_lie_algebra_iff w = block_mem_lie_algebra_iff (g *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec ofRealHom g w i).symm
theorem eq_mul_vec_of_real_pair {g : transform_compatible D.n ℝ} (t : real_pair_transform_condition D (g.map ofReal) x y) : y = g *ᵥ x := by
  have e := t.2
  rw [map_of_real_mul_vec_eq_complexify, show block_mem_lie_algebra_iff y - block_mem_lie_algebra_iff (g *ᵥ x) = block_mem_lie_algebra_iff (y - g *ᵥ x) from funext fun i => (ofReal_sub _ _).symm] at e
  have := congrArg (D.complex_structure_intertwine y *ᵥ ·) e
  beta_reduce at this
  rw [mulVec_mulVec, complex_structure_mul_projection_1 t.1, smul_mulVec, e, N.AnalyticDerivatives.ad_of_real, map_of_real_mul_vec_eq_complexify] at this
  exact sub_eq_zero.1 (funext fun i => by simpa [block_mem_lie_algebra_iff] using congrArg im (congrFun this i))
theorem ad_int_cast_2 (R : Type) [CommRing R] (v : complex_coordinate_condition D.n ℤ) :
    ad D.L R (fun i => (v i : R)) = (Int.castRingHom R).mapMatrix (ad D.L ℤ v) := by
  ext i j; simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
theorem mono (p : Polynomial ℂ) (h : ∀ ζ : ℂ, 0 ≤ ζ.im → p.eval ζ ≠ 0) : ‖p.eval 0‖ ≤ ‖p.eval I‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im < 0) → ‖(s.map (0 - ·)).prod‖ ≤ ‖(s.map (I - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul]
      refine mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (ih fun a m => h a (Multiset.mem_cons_of_mem m))
        (norm_nonneg _) (norm_nonneg _)
      have := h r (Multiset.mem_cons_self _ _)
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, zero_re, zero_im, I_re, I_im]
      linarith
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (k _ fun r m => not_le.1 fun c => h r c (Polynomial.isRoot_of_mem_roots m)) (norm_nonneg _)
theorem map_pow_and_aeval_of_map_mul_right (a : D.CompactDomainData) (g : transform_compatible D.n ℂ) (c : Fin a.m → ℂ) (x : complex_coordinate_condition D.n ℝ) :
    ∃ p : Polynomial ℂ, ∀ ζ, p.eval ζ = D.automorphy_factor_pow_ne_zero_and_continuous (g * D.e2 (a.complex_linear_combination_1 (ζ • c))) x := by
  have k : local_section_family_1 (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).range fun ζ : ℂ => ζ • c := fun j =>
    (AlgHom.mem_range _).2 ⟨Polynomial.X * Polynomial.C (c j), by rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl⟩
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 (automorphy_factor_mem_ring ((theta_conjugation_relation.const g).mul (local_section_family_1.e2 (D := D) (k.exists_equivariant_coordinate_algebra fun j i => (a.N j i : ℂ)))) x)
  exact ⟨p, fun ζ => Eq.trans (by simp [Polynomial.aeval_fn_apply]) (congrFun hp ζ)⟩
def grw {X : Type} (ν : X → ℝ) (h : ∀ x, 1 ≤ ν x) : Subalgebra ℂ (X → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * ν x ^ c}
  mul_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C * C', c + c', mul_nonneg p p', fun x => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (a x) (b x) (norm_nonneg _) ((norm_nonneg _).trans (a x))⟩
  add_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C + C', c + c', add_nonneg p p', fun x => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((a x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p))
      ((b x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p')))⟩
  algebraMap_mem' r := ⟨‖r‖, 0, norm_nonneg _, fun x => by simp⟩
theorem analytic_chart_pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : complex_coordinate_condition D.n ℝ → ℂ}
    (h : D.DifferentiablePointGerm f) {c : E → complex_coordinate_condition D.n ℝ} {p : E} (m : ∀ᶠ q in 𝓝 p, c q ∈ D.X)
    (a : AnalyticAt ℂ (fun q => D.co D.y₀ (c q)) p) : AnalyticAt ℂ (fun q => f (c q)) p := by
  obtain ⟨φ, d, e⟩ := h
  obtain ⟨U, h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 (m.and a.eventually_analyticAt)
  have k := d.comp (fun q hq => (h1 q hq).2.differentiableAt.differentiableWithinAt) fun q (hq : q ∈ U) =>
    ⟨_, (h1 q hq).1, rfl⟩
  exact (cont_diff_at_transition h2 k.continuousOn (fun q hq v => DifferentiableAt.comp (f := fun t : ℂ => q + t • v) 0
    (k.differentiableAt (h2.mem_nhds (by simpa using hq))) (by fun_prop)) p h3).congr (m.mono fun q hq => (e _ hq).symm)

variable (weighted_projectors_mul_inverse : zilber_pink_height_bound_13)
include weighted_projectors_mul_inverse
theorem symplectic_transform_formula (hx : x ∈ D.X) (a : ProductFieldAutomorphism D g) (t : real_pair_transform_condition D g x y) : transform_point x g = y :=
  (((weighted_projectors_mul_inverse D).2.2 x hx).2.2.2 g y a t).1 _ (chosen_value_spec ⟨y, t⟩)
theorem action_iff_mul_action (hx : x ∈ D.X) (a : ProductFieldAutomorphism D g) (t : real_pair_transform_condition D g x y) {g' y'} (a' : ProductFieldAutomorphism D g') :
    real_pair_transform_condition D g' y y' ↔ real_pair_transform_condition D (g' * g) x y' := (((weighted_projectors_mul_inverse D).2.2 x hx).2.2.2 g y a t).2.1 g' y' a'
theorem eventually_analytic_orbit_relation (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → transform_compatible D.n ℂ} {p : E} (hx : x ∈ D.X)
    (ana_103 : theta_conjugation_relation (analytic_at_subalgebra p) G) (ga : ∀ q, ProductFieldAutomorphism D (G q)) (t : real_pair_transform_condition D (G p) x y) : (∀ᶠ q in 𝓝 p, real_pair_transform_condition D (G q) x (transform_point x (G q))) ∧
      Tendsto (fun q => transform_point x (G q)) (𝓝 p) (𝓝[D.X] y) ∧ AnalyticAt ℂ (fun q => D.co D.y₀ (transform_point x (G q))) p := by
  obtain ⟨Φ, analytic_at_of_det_ne_zero, -, h⟩ := permuted_coordinate_valuation_gap D _ exists_bounded_polynomial_coefficients y t.1
  have u := mul_nonsing_inv _ (ga p).1
  have a1 := theta_conjugation_relation.ana_103 (A := fun q => (G q * (G p)⁻¹ : transform_compatible D.n ℂ)) (ana_103.mul (theta_conjugation_relation.const _))
  have t1 : Tendsto (fun q => G q * (G p)⁻¹) (𝓝 p) (𝓝 1) := by rw [← u]; exact a1.continuousAt.tendsto
  have k : ∀ O ∈ 𝓝[D.X] y, ∀ᶠ q in 𝓝 p, transform_point x (G q) ∈ O ∧ real_pair_transform_condition D (G q) x (transform_point x (G q)) ∧
      Φ (G q * (G p)⁻¹ : transform_compatible D.n ℂ) = D.co D.y₀ (transform_point x (G q)) := fun O hO => (t1.eventually (h O hO)).mono fun q hq => by
    have a2 := matrix_condition_mul_1 (ga q) (product_automorphism_inv (ga p) u)
    obtain ⟨y', evr_100, blm_100, def_100⟩ := hq a2
    rw [action_iff_mul_action weighted_projectors_mul_inverse hx (ga p) t a2, nonsing_inv_mul_cancel_right _ _ (ga p).1] at blm_100
    rw [symplectic_transform_formula weighted_projectors_mul_inverse hx (ga q) blm_100]; exact ⟨evr_100, blm_100, def_100.symm⟩
  exact ⟨(k _ univ_mem).mono fun q h => h.2.1, fun O hO => (k O hO).mono fun q h => h.1,
    (analytic_at_of_det_ne_zero.comp_of_eq a1 u).congr ((k _ univ_mem).mono fun q h => h.2.2)⟩
variable (a : D.CompactDomainData)
theorem product_automorphism_of_coordinates (z : Fin a.m → ℂ) : ProductFieldAutomorphism D (D.e2 (a.complex_linear_combination_1 z)) := (weighted_projectors_mul_inverse D).1 _ (by
  simp only [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, L.ad_sum_1, L.ad_smul_of_comm_ring, ad_int_cast_2, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← map_mul, (a.adjoint_commutator_estimate _ _ _).2, map_zero, smul_zero, Finset.sum_const_zero])
theorem e_neg_mul_of_eigenvector {z z' : Fin a.m → ℂ} (h : z + z' = 0) : D.e2 (a.complex_linear_combination_1 z) * D.e2 (a.complex_linear_combination_1 z') = 1 := by
  rw [← (weighted_projectors_mul_inverse D).2.1, h, show a.complex_linear_combination_1 0 = 0 by simp [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1], e_two_zero]
theorem recursive_weight_bound (M : ℕ) (n : Fin a.m → ℤ) :
    ∃ γ ∈ D.norm_kronecker_eq_mul M, real_matrix_condition D.L D.y₀ γ ∧ local_parameter D γ = D.e2 (a.complex_linear_combination_1 fun j => 2 * M * n j) := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin a.m → ℤ) → transform_compatible D.n ℤ, ∀ n, B n = 1 + (M : ℤ) • ((2 : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) +
    (2 * M : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) ^ 2) := ⟨_, fun _ => rfl⟩
  have e : ∀ n, (Int.castRingHom ℂ).mapMatrix (B n) = D.e2 (a.complex_linear_combination_1 fun j => 2 * M * n j) := fun n => by
    rw [show (a.complex_linear_combination_1 fun j => 2 * M * n j) = (2 * M : ℂ) • fun i => ((∑ j, n j • a.N j) i : ℂ) by
      ext i; simp [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, Finset.mul_sum, mul_assoc], IsHypersurfacePresentation.e2, L.ad_smul_of_comm_ring, ad_int_cast_2, hB, map_add, map_one, map_zsmul,
      map_add, map_zsmul, map_zsmul, map_pow, smul_pow]
    module
  have inj : Function.Injective ((Int.castRingHom ℂ).mapMatrix : transform_compatible D.n ℤ →+* transform_compatible D.n ℂ) :=
    Matrix.map_injective Int.cast_injective
  have i : ∀ n n', n + n' = 0 → B n * B n' = 1 := fun n n' h => inj (by
    rw [map_mul, e, e, map_one]
    exact e_neg_mul_of_eigenvector weighted_projectors_mul_inverse a (funext fun j => by
      rw [Pi.add_apply, ← mul_add, ← Int.cast_add, show n j + n' j = 0 from congrFun h j]; simp))
  have m : ∀ n, ∀ x ∈ D.X, (B n).map (Int.cast : ℤ → ℝ) *ᵥ x ∈ D.X := fun n x hx => by
    obtain ⟨y, t⟩ := a.pos (fun j => 2 * M * n j) (fun j => by simp) x hx
    have t' : real_pair_transform_condition D (((B n).map (Int.cast : ℤ → ℝ)).map ofReal) x y := by
      rw [show ((B n).map (Int.cast : ℤ → ℝ)).map ofReal = _ from e n]; exact t
    exact eq_mul_vec_of_real_pair t' ▸ t.1
  have ia : real_matrix_condition D.L D.y₀ ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩ := ⟨fun x => inj (by
    rw [map_mul, map_mul, ← ad_int_cast_2, ← ad_int_cast_2, e, (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _).2, ← e]
    congr 2; exact funext fun i => (RingHom.map_mulVec (Int.castRingHom ℂ) (B n) x i).symm),
    Set.Subset.antisymm (Set.image_subset_iff.2 (m n)) fun x hx => ⟨_, m (-n) x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (L.lift_mul_inv_and_inv_mul (R := ℝ) ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩).1).trans (one_mulVec x))⟩⟩
  exact ⟨_, Subgroup.subset_closure ⟨ia, fun i j => by
    simp only [hB, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, ia, e n⟩
variable (cn : smooth_continuity_condition_2)
include cn
theorem exponential_coordinate_norm_bound {z : Fin a.m → ℂ} (hx : x ∈ D.X) (t : D.PeriodUniformization (a.complex_linear_combination_1 z) x y) :
    sum_100 D y * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ^ 2 = ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x * D.e2 (a.complex_linear_combination_1 (-star z + z))) x‖ := by
  have e : (D.e2 (a.complex_linear_combination_1 z)).map star = D.e2 (a.complex_linear_combination_1 (star z)) := by
    have e1 : (starRingEnd ℂ).mapMatrix (ad D.L ℂ (a.complex_linear_combination_1 z)) = ad D.L ℂ (a.complex_linear_combination_1 (star z)) := by
      ext i j; simp [ad, IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, Matrix.sum_apply]
    change (starRingEnd ℂ).mapMatrix _ = _
    rw [IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, map_add, map_add, map_one, ← e1, ← map_pow]
    congr 1; ext i j; simp [map_ofNat]
  rw [((cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z) x hx y t).2.2, e, inv_eq_right_inv (e_neg_mul_of_eigenvector weighted_projectors_mul_inverse a (add_neg_cancel _)), (weighted_projectors_mul_inverse D).2.1, mul_assoc]
theorem low {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im) (hx : x ∈ D.X) (t : D.PeriodUniformization (a.complex_linear_combination_1 z) x y) :
    sum_100 D x ≤ sum_100 D y * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ^ 2 := by
  obtain ⟨p, hp⟩ := map_pow_and_aeval_of_map_mul_right a (exists_bounded_integer_kernel_generators D x) (fun j => (2 * (z j).im : ℝ)) x
  obtain ⟨c1, -, -, c2, C, c, curve_point_vanishing_of_fiber_hypotheses, -⟩ := cn D
  have := mono p fun ζ h => by
    obtain ⟨y, t⟩ := a.pos (ζ • fun j => ((2 * (z j).im : ℝ) : ℂ)) (fun j => by
      rw [Pi.smul_apply, smul_eq_mul, im_mul_ofReal]; exact mul_nonneg h (mul_nonneg zero_le_two (hz j))) x hx
    obtain ⟨evr_100, blm_100, -⟩ := c1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) x hx y t
    rw [hp, blm_100]
    refine mul_ne_zero (fun c => ?_) evr_100
    by_cases e : x = y
    · subst e; exact (curve_point_vanishing_of_fiber_hypotheses x hx).1.ne' (by rw [sum_100, c, norm_zero])
    · exact (mul_pos (curve_point_vanishing_of_fiber_hypotheses x hx).1 (curve_point_vanishing_of_fiber_hypotheses y t.1).1).not_gt (by simpa [c] using c2 x hx y t.1 e)
  rwa [hp, hp, zero_smul, show a.complex_linear_combination_1 0 = 0 by simp [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1], e_two_zero, mul_one,
    show (I • fun j => ((2 * (z j).im : ℝ) : ℂ)) = -star z + z by
      ext j; apply Complex.ext <;> simp [two_mul], ← exponential_coordinate_norm_bound weighted_projectors_mul_inverse a cn hx t] at this
omit weighted_projectors_mul_inverse in
theorem norm_linear_combination_polynomial_bound : ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ z, ∀ x ∈ D.X, ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ≤ B * (1 + ‖z‖) ^ b := by
  obtain ⟨C, c, curve_point_vanishing_of_fiber_hypotheses, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (curve_point_vanishing_of_fiber_hypotheses _ exists_bounded_polynomial_coefficients).2.2.2.2
  have k : local_section_family_1 (grw (fun p : (Fin a.m → ℂ) × D.X => 1 + ‖p.1‖) fun p => by simp) Prod.fst := fun j =>
    ⟨1, 1, zero_le_one, fun p => by linarith [norm_le_pi_norm p.1 j]⟩
  obtain ⟨B, b, constantZero_1, hB⟩ := automorphy_factor_mem_ring ((local_section_family_1.e2 (D := D) (k.exists_equivariant_coordinate_algebra fun j i => (a.N j i : ℂ))).mul
    (local_section_family_1.e2 (v := fun p => D.co D.y₀ p.2.1) fun j => ⟨C, 0, C0, fun p => by
      linarith [norm_le_pi_norm (D.co D.y₀ p.2.1) j, (curve_point_vanishing_of_fiber_hypotheses _ p.2.2).2.2.2.2]⟩)) D.y₀
  exact ⟨B, b, constantZero_1, fun z x hx => by rw [automorphy_factor_eq_det]; exact hB (z, ⟨x, hx⟩)⟩
theorem scaled_span_pow_mul_mem {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : f ∈ D.affine_pullback_mem) (k : ℕ) (R : ℝ) : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x ∈ D.X, ‖x‖ ≤ R →
    ∀ z y, (∀ j, 0 ≤ (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y → ‖f y / D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x ^ k‖ ≤ C * (1 + ‖z‖) ^ c := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, c, curve_point_vanishing_of_fiber_hypotheses, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (curve_point_vanishing_of_fiber_hypotheses _ exists_bounded_polynomial_coefficients).2.2.2.2
  obtain ⟨B, b, constantZero_1, hB⟩ := norm_linear_combination_polynomial_bound a cn
  obtain ⟨T, hT⟩ : ∃ T, T = C * (1 + |R|) ^ c := ⟨_, rfl⟩
  have adjoint_relation_of_local_coordinates : 0 ≤ T := by rw [hT]; positivity
  refine ⟨|A| * (1 + T * C * B ^ 2) ^ e * T ^ k, b * 2 * e, by positivity, fun x hx hR z y hz t => ?_⟩
  have h1 := low weighted_projectors_mul_inverse a cn hz hx t
  have h2 := hB z x hx
  obtain ⟨x1, deformed_anticommutator, -, cubic_parameter_bound, -⟩ := curve_point_vanishing_of_fiber_hypotheses x hx
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, -⟩ := curve_point_vanishing_of_fiber_hypotheses y t.1
  have h3 : 1 ≤ T * sum_100 D x := cubic_parameter_bound.trans (by rw [hT]; gcongr; exact hR.trans (le_abs_self R))
  have h0 := hA y t.1
  have eventually_eq_of_equal_invariants := norm_nonneg (D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x)
  rw [norm_div, norm_pow]
  generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ = j at h1 h2 eventually_eq_of_equal_invariants
  have h4 : 1 ≤ T * (sum_100 D y * j ^ 2) := h3.trans (mul_le_mul_of_nonneg_left h1 adjoint_relation_of_local_coordinates)
  have T1 : 1 ≤ T := h3.trans (mul_le_of_le_one_right adjoint_relation_of_local_coordinates deformed_anticommutator)
  have h5 : 1 ≤ T * j := by
    refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg j) y2) adjoint_relation_of_local_coordinates
    nlinarith [mul_le_mul_of_nonneg_right T1 (mul_nonneg adjoint_relation_of_local_coordinates (sq_nonneg j))]
  have v1 : 1 ≤ (1 + ‖z‖) ^ (b * 2) := one_le_pow₀ (by simp)
  have abv_100 : 1 + ‖y‖ ≤ (1 + T * C * B ^ 2) * (1 + ‖z‖) ^ (b * 2) := by
    have s1 := mul_le_mul_of_nonneg_left h4 (norm_nonneg y)
    have s2 := mul_le_mul_of_nonneg_left h_le_4472 (mul_nonneg adjoint_relation_of_local_coordinates (sq_nonneg j))
    have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eventually_eq_of_equal_invariants h2 2) (mul_nonneg adjoint_relation_of_local_coordinates C0)
    rw [mul_pow, ← pow_mul] at mul_vec_eq_zero_of_det_ne_zero
    linarith
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (h0.trans ((mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) abv_100 e) (by positivity) (abs_nonneg A)).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := k) h5)).trans_eq ?_)))
  rw [mul_pow, mul_pow, ← pow_mul]; ring

end finite_scale_index.analytic_on_complex_ball.Y
