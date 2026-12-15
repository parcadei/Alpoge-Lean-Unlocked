import P.IsTranscendenceBasisSumElim_M34773
import P.EtaleSolutionProductRatio_M38721

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Ab
open Matrix Complex finite_scale_index.L finite_scale_index.IsHypersurfacePresentation Filter
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 matrix_condition_quadratic_update mem_of_coordinate_extension principal_map_idempotent map_mod_principal_mul padic_matrix_map_mul negative_imaginary_eigenprojection positive_imaginary_eigenprojection map_mod_intertwine)
open finite_scale_index.N.AnalyticDerivative_5 (transfer_derivation_bounds specialize_at_vanishing_parameter)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono normalized_inverse_data_mul_2 normalized_inverse_cast_iff normalized_inverse_data_of_real_iff exists_pow_bound)
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}

def eval_sum_elim_eq_algebra_map_mul (y : complex_coordinate_condition D.n ℝ) (v : transform_compatible D.n ℂ) : Bool → transform_compatible D.n ℂ
  | false => D.pm y * v * (1 - D.pm y)
  | true => (1 - D.exi_101 y) * v * D.exi_101 y
theorem the_104 {u v : transform_compatible D.n ℂ} (h : D.weighted_witt_matrix_condition (u - v) y) : eval_sum_elim_eq_algebra_map_mul y u = eval_sum_elim_eq_algebra_map_mul y v := by
  rw [IsHypersurfacePresentation.weighted_witt_matrix_condition, mul_sub _ u, mul_sub _ u, sub_mul (_ * u), sub_mul (_ * u), sub_eq_zero, sub_eq_zero] at h
  exact funext (Bool.rec h.1 h.2)
theorem block_decomposition_remainder (h : y ∈ D.X) (v : transform_compatible D.n ℂ) : D.weighted_witt_matrix_condition (v - (eval_sum_elim_eq_algebra_map_mul y v false + (1 - D.pm y) * eval_sum_elim_eq_algebra_map_mul y v true)) y := by
  have a : D.pm y * D.pm y = D.pm y := principal_map_idempotent (mem_of_coordinate_extension h)
  have b : D.exi_101 y * D.exi_101 y = D.exi_101 y := positive_imaginary_eigenprojection (padic_matrix_map_mul (mem_of_coordinate_extension h))
  have c : D.pm y * D.exi_101 y = 0 := (negative_imaginary_eigenprojection (map_mod_principal_mul (mem_of_coordinate_extension h))).2
  have d : D.exi_101 y * D.pm y = 0 := (map_mod_intertwine (A := D.complex_structure_intertwine y) (X := matrix_condition_quadratic_update (D.complex_structure_intertwine y)) (by
    simp only [matrix_condition_quadratic_update, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, mul_assoc])).symm.trans c
  simp only [IsHypersurfacePresentation.weighted_witt_matrix_condition, eval_sum_elim_eq_algebra_map_mul]
  generalize D.pm y = m at *
  generalize D.exi_101 y = l at *
  constructor
  · linear_combination (norm := noncomm_ring) a * (1 - l) * v * l * (1 - m) - a * v * (1 - m) * (1 - m) - m * v * a
  · linear_combination (norm := noncomm_ring) m * v * c + d * v * (1 - m) * l - (b + d + (1 - l) * c) * v * l * l -
      (1 - l - m) * v * b
theorem weighted_matrix_of_scale_eq_zero (h : y ∈ D.X) {z : transform_compatible D.n ℝ} (e : DomainScaleBound y y z = 0) : D.weighted_witt_matrix_condition (z.map ofReal) y := by
  have c : Commute (D.complex_structure_intertwine y) (z.map ofReal) := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification]
    exact Commute.map (sub_eq_zero.1 e : Commute _ z) ofRealHom.mapMatrix
  have a : Commute (D.pm y) (z.map ofReal) := ((c.smul_left I).sub_left (c.pow_left 2)).smul_left _
  have b : Commute (D.exi_101 y) (z.map ofReal) := (((c.smul_left I).add_left (c.pow_left 2)).smul_left _).neg_left
  rw [IsHypersurfacePresentation.weighted_witt_matrix_condition, a.eq, mul_assoc, mul_assoc, ← b.eq, ← mul_assoc (1 - _), mul_sub, sub_mul, mul_one, one_mul,
    show D.pm y * D.pm y = D.pm y from principal_map_idempotent (mem_of_coordinate_extension h), show D.exi_101 y * D.exi_101 y = D.exi_101 y from positive_imaginary_eigenprojection (padic_matrix_map_mul (mem_of_coordinate_extension h))]
  simp
theorem normalized_inverse_domain_scale {z : transform_compatible D.n ℝ} {μ : ℝ} (h : has_normalized_inverse_data μ ((2 : ℂ) • (eval_sum_elim_eq_algebra_map_mul y (z.map ofReal) false + eval_sum_elim_eq_algebra_map_mul y (z.map ofReal) true))) :
    has_normalized_inverse_data μ (DomainScaleBound y y z) := fun i j => by
  have e : ∀ a w : transform_compatible D.n ℝ, (2 : ℂ) • (N.AnalyticDerivatives.map_mod_principal (ofRealHom.mapMatrix a) * ofRealHom.mapMatrix w * (1 - N.AnalyticDerivatives.map_mod_principal (ofRealHom.mapMatrix a)) +
      (1 - matrix_condition_quadratic_update (ofRealHom.mapMatrix a)) * ofRealHom.mapMatrix w * matrix_condition_quadratic_update (ofRealHom.mapMatrix a)) =
      ofRealHom.mapMatrix (a * w * a - a * a * w - w * a * a - a * a * w * a * a) + I • ofRealHom.mapMatrix (a * w - w * a) :=
    fun a w => by
    have := I_mul_I
    simp only [map_sub, map_mul, N.AnalyticDerivatives.map_mod_principal, matrix_condition_quadratic_update, pow_two, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, mul_assoc]
    match_scalars <;> grind
  refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans (h i j))
  simp only [eval_sum_elim_eq_algebra_map_mul, IsHypersurfacePresentation.pm, IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification]
  refine Eq.trans ?_ (congrArg (fun A : transform_compatible D.n ℂ => |(A i j).im|) (e (ad D.L ℝ y) z)).symm
  rw [domain_scale_eq_ad_sub]
  generalize ad D.L ℝ y * z - z * ad D.L ℝ y = u
  generalize ad D.L ℝ y * z * ad D.L ℝ y - _ - _ - _ = u'
  simp
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ}
theorem pow_mul_pow_mem {ξ : X → complex_coordinate_condition D.n ℂ} (h : tra_130 w 1 fun x => ad D.L ℂ (ξ x)) :
    (tra_130 w 1 fun x => D.e2 (ξ x)) ∧ tra_130 w 1 fun x => transfer_derivation_bounds (D.e2 (ξ x)) :=
  have : tra_130 w 1 fun x => D.e2 (ξ x) := by
    simp only [IsHypersurfacePresentation.e2, pow_two]
    exact ((tra_130.const 1).add h).add ((h.matrix_evaluations_eq_on_domain h).smul _)
  ⟨this, ((tra_130.const _).matrix_evaluations_eq_on_domain this.trdeg_of_independent_coordinate_polynomials).matrix_evaluations_eq_on_domain (.const _)⟩
theorem stable_under_block_det {y : X → complex_coordinate_condition D.n ℝ} (h : tra_130 w 1 fun x => D.complex_structure_intertwine (y x)) {v : X → transform_compatible D.n ℂ} (k : tra_130 w m v) (b : Bool) :
    tra_130 w m fun x => eval_sum_elim_eq_algebra_map_mul (y x) (v x) b := by
  have a := ((h.smul I).fg_adjoin_and_is_transcendence_basis (h.matrix_evaluations_eq_on_domain h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.matrix_evaluations_eq_on_domain h)).smul (2 : ℂ)⁻¹).exi_106
  simp only [← pow_two] at a c
  cases b
  exacts [(a.matrix_evaluations_eq_on_domain k).r ((tra_130.const 1).fg_adjoin_and_is_transcendence_basis a), (((tra_130.const 1).fg_adjoin_and_is_transcendence_basis c).matrix_evaluations_eq_on_domain k).r c]
end
theorem norm_bound_operator_action {R S : Type} [NormedField R] [Norm S] {z : transform_compatible D.n R} {A : transform_compatible D.n S} {K μ : ℝ} (h : has_normalized_inverse_data μ z) (k : has_normalized_inverse_data (K * |μ|) A) :
    has_normalized_inverse_data (K * μ) A := fun i j => (k i j).trans_eq (by rw [abs_of_nonneg ((norm_nonneg _).trans (h i j))])

theorem exists_support_pairing (analytic_condition_of_graded_generators : holds_after_finite_extension.differential_continuity_condition_36) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) : differentiability_condition_2 := fun D => by
  obtain ⟨c, -⟩ := analytic_condition_of_graded_generators D
  obtain ⟨K, hK⟩ := (c.B.mulVecLin.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1).exists_norm_le
  have norm_sq_mul_pow_le_sum_of_squares : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖D.co D.y₀ y‖ ≤ |K| * B := fun y h B b =>
    ((hK _ ⟨_, (c.bij.2 y h).1, (c.bij.2 y h).2.2⟩).trans (le_abs_self K)).trans (le_mul_of_one_le_right (abs_nonneg K) (by linarith))
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := pow_mul_pow_mem (tra_130.exists_spanning_families_of_power_bound (w := fun (p : complex_coordinate_condition D.n ℝ × transform_compatible D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ has_normalized_inverse_data p.2.2 p.2.1) _ fun p B b h => norm_sq_mul_pow_le_sum_of_squares _ h.1 B b)
  obtain ⟨evr_100, blm_100⟩ := pow_mul_pow_mem (tra_130.exists_spanning_families_of_power_bound (w := fun (p : complex_coordinate_condition D.n ℝ × (Bool → transform_compatible D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, has_normalized_inverse_data p.2.2 (p.2.1 b)) _ fun p B b h => norm_sq_mul_pow_le_sum_of_squares _ h.1 B b)
  have def_100 := stable_under_block_det (y := Prod.fst) (tra_130.exists_spanning_families_of_power_bound 1 fun p B b h => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (h.2.1.trans_eq (one_mul B).symm)))
    ((evr_100.matrix_evaluations_eq_on_domain ((tra_130.wt fun _ _ h => h.2.2 false).add ((tra_130.const (1 - D.pm D.y₀)).matrix_evaluations_eq_on_domain (.wt fun _ _ h => h.2.2 true)))).r blm_100)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ((eventually_all.2 fun b => (stable_under_block_det (y := fun _ => D.y₀) (.const _)
    ((a2.matrix_evaluations_eq_on_domain (.wt fun _ _ h => normalized_inverse_data_of_real_iff.2 h.2)).r a1) b).ev).and (((def_100 false).add (def_100 true)).smul 2).ev).exists
  refine ⟨k, fun z => ?_⟩
  have g : theta_conjugation_relation (N.AnalyticPolynomialMaps.polynomial_function_subalgebra _) fun ξ => D.e2 ξ := local_section_family_1.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((theta_conjugation_relation.const (scaled_mul_mem_filtration D.L ℂ)⁻¹).mul g.trdeg_of_independent_coordinate_polynomials).mul (theta_conjugation_relation.const (scaled_mul_mem_filtration D.L ℂ))).mul (theta_conjugation_relation.const (z.map ofReal))).mul g
  have p : ∀ b, theta_conjugation_relation (N.AnalyticPolynomialMaps.polynomial_function_subalgebra _) fun ξ => eval_sum_elim_eq_algebra_map_mul D.y₀ (transfer_derivation_bounds (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((theta_conjugation_relation.const _).mul v).mul (theta_conjugation_relation.const _)) (((theta_conjugation_relation.const _).mul v).mul (theta_conjugation_relation.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ frame_residual).2 y h
  have u := (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ frame_residual).2.1 _ t1)
  have valuation_specialization_of_integral_generator := (((weighted_projectors_mul_inverse D).2.2 _ frame_residual).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (specialize_at_vanishing_parameter u)] at valuation_specialization_of_integral_generator
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((valuation_specialization_of_integral_generator _).1 (weighted_matrix_of_scale_eq_zero h e)).1 ((valuation_specialization_of_integral_generator _).1 (weighted_matrix_of_scale_eq_zero h e)).2),
    fun B μ b => ⟨fun q l => norm_bound_operator_action q (shifted_commutator_sandwich_eq_zero l (y, z, μ) B b ⟨h, q⟩), fun q r => normalized_inverse_domain_scale ?_⟩⟩
  have := norm_bound_operator_action (r false) (mul_106 (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← the_104 ((valuation_specialization_of_integral_generator (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (transfer_derivation_bounds _), mul_eq_one_comm.1 (specialize_at_vanishing_parameter u), one_mul, mul_one]
  exact block_decomposition_remainder frame_residual _

theorem domain_scale_iterate_identity (h : y ∈ D.X) (z : transform_compatible D.n ℝ) : (4 : ℝ) • DomainScaleBound y y z =
    -(DomainScaleBound y y (DomainScaleBound y y (DomainScaleBound y y (DomainScaleBound y y (DomainScaleBound y y z)))) + (5 : ℝ) • DomainScaleBound y y (DomainScaleBound y y (DomainScaleBound y y z))) := by
  have k := (local_approximation_bound.mem_homogeneous_system h).1
  simp only [domain_scale_eq_ad_sub, ofNat_smul_eq_nsmul]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) (A * A + 4) * k * z - 5 * A * k * z * A - 10 * A * A * z * k + 10 * k * z * A * A +
    5 * A * z * A * k - z * (A * A + 4) * k
theorem small {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} {x : Fin n → V} (li : LinearIndependent ℝ x) {d : V →ₗ[ℝ] V}
    (p : ∀ z, (4 : ℝ) • d z = -(d (d (d (d (d z)))) + (5 : ℝ) • d (d (d z)))) {t : Fin n → Fin n → ℝ}
    (e : ∀ i, ∑ j, t i j • x j = d (x i)) {ε : ℝ} (b : ∀ i j, |t i j| ≤ ε) (hε : n * ε ≤ 1 / 2) (i : Fin n) : d (x i) = 0 := by
  let L := Fintype.linearCombination ℝ x
  let T := Fintype.linearCombination ℝ t
  have c : ∀ u, d (L u) = L (T u) := fun u => by
    change d (∑ i, u i • x i) = L (∑ i, u i • t i)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← e]; rfl
  have s : ∀ u, ‖T u‖ ≤ ‖u‖ / 2 := fun u => by
    change ‖∑ j, u j • t j‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖u‖ * ε) fun j _ => (norm_smul (u j) (t j)).trans_le
      (mul_le_mul (norm_le_pi_norm u j) ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (b j j))).2 (b j)) (norm_nonneg _)
        (norm_nonneg _))).trans ?_)
    rw [Finset.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg u]
  have z : ∀ u, T u = 0 := fun u => norm_le_zero_iff.1 (by
    have := (congrArg norm ((injective_iff_map_eq_zero L).2 (fun u h => funext (Fintype.linearIndependent_iff.1 li u h))
      (show L ((4 : ℝ) • T u) = L (-(T (T (T (T (T u)))) + (5 : ℝ) • T (T (T u)))) by
        simp only [map_smul, map_neg, map_add, ← c]; exact p _))).trans_le ((norm_neg _).trans_le (norm_add_le _ _))
    rw [norm_smul, norm_smul, Real.norm_ofNat, Real.norm_ofNat] at this
    linarith [s (T u), s (T (T u)), s (T (T (T u))), s (T (T (T (T u)))), norm_nonneg (T u)])
  rw [show x i = L (Pi.single i 1) by simp [L], c, z, map_zero]
theorem vanishes_of_norm_gap {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {u : X → E}
    (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) (hz : ∀ t ∈ 𝒯, ‖u t‖ ≤ ε → u t = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ‖u t₀‖ ≤ ε) :
    ∀ t ∈ 𝒯, u t = 0 := fun t ht => hz t ht (not_lt.1 fun h => by
  obtain ⟨s, hs, e⟩ := hc.intermediate_value h₀ ht hu.norm.continuousOn ⟨h0, h.le⟩
  exact hε.ne' (e.symm.trans (norm_eq_zero.2 (hz s hs e.le))))
def tensor_coordinate_equiv (n : ℕ) : transform_compatible n ℝ →ₗ[ℝ] Fin n × Fin n → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Pointwise in
theorem mv_polynomial_differential_property : polynomial_derivative_condition := fun lv gram frobenius_semilinear_generation D => by
  obtain ⟨c₁, hs⟩ := frobenius_semilinear_generation D
  obtain ⟨c₂, hg⟩ := gram (Fin D.n × Fin D.n)
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := exists_pow_bound (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, fun G _ ρ 𝒯 A B F hA hB η v sh wed_100 τ hτ _ h0 hη hw => ?_⟩
  have h_loc_730 : HomogeneousMonomialCircuit (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨noe_100, n, w, hn, h_loc_18223, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB wed_100 h_loc_730 h_loc_730
  have st : PositiveTraceInvolution (ρ false) (ρ false) (exists_indicator_witnesses (ρ false) (ρ false) A⁻¹ v) := fun γ => indicator_witness_conjugation (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := is_transcendence_basis_sum_elim h_loc_18223 sp
  have s0 : Stab (DomainScaleBound (τ false) (τ false)) (exists_indicator_witnesses (ρ false) (ρ false) A⁻¹ v) := map_span_mem_of_generators _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact conjugate_mem_real_lattice_span lv F st hτ mem_indicator_witnesses (by rw [h0]; exact zero_mem _) γ)
  have vector_submodule_of_matrix : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ vector_submodule_of_matrix (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ translated_subobject_le hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (normalized_inverse_mono (noe_100 _ _ (h_loc_18223 i)).1 hBe a.1 a.2))
    (li.map' (tensor_coordinate_equiv _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have coeff_add_2 : Continuous fun t : Bool → complex_coordinate_condition D.n ℝ => ad D.L ℝ (t false) :=
    (matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := vanishes_of_norm_gap F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => DomainScaleBound (t false) (t false)
      (etale_solution_span_pow ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((coeff_add_2.matrix_mul continuous_const).sub (continuous_const.matrix_mul coeff_add_2)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (lattice_eq_real_span _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (mem_generated_submodule (sub ⟨i, rfl⟩))) (s0 _ (mem_generated_submodule (sub ⟨i, rfl⟩)))))
      simp only [domain_scale_sub_add] at hs
      refine funext fun p => congrFun₂ (small li (domain_scale_iterate_identity ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le vector_submodule_of_matrix) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, exists_square_decomposition_of_quartic, exi_119⟩ := h_loc_18223 i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact exists_square_decomposition_of_quartic b hb, by rw [← exi_119, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨evr_100, blm_100⟩ := (noe_100 _ _ (h_loc_18223 i)).2 _ rfl
      have := normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (normalized_inverse_cast_iff.2 (normalized_inverse_mono evr_100 hBe)) h1) (normalized_inverse_cast_iff.2 (normalized_inverse_mono blm_100 hBe)) p q
      refine ((congrArg (fun A : transform_compatible D.n ℝ => ‖A p q‖) (domain_scale_bound_transform lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ vector_submodule_of_matrix (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => map_span_mem_of_generators _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (mem_generated_submodule mem_indicator_witnesses))

end finite_scale_index.lie_matrix_subgroup.Ab
