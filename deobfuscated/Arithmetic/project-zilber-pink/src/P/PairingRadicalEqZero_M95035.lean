import P.AdMulResidueEqZero_M41786
import P.FgAdjoinAndIsTranscendenceBasis_M67993

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.L
open Matrix Module
open Complex Filter Topology
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {x y b : complex_coordinate_condition D.n ℝ}

theorem exists_orthogonal_projection_1 {n : ℕ} {L : IntegralLieBracket n} {R : Type} [Field R] (V : Submodule R (complex_coordinate_condition n R))
    (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ x = 0) → w = 0) (z : complex_coordinate_condition n R) :
    ∃ b ∈ V, ∀ x ∈ V, (z - b) ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ x = 0 := by
  obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm
    (f := (toBilin' (scaled_mul_mem_filtration L R)).restrict V)).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (h w w.2 fun x a =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨x, a⟩))) (toBilin' (scaled_mul_mem_filtration L R) z ∘ₗ V.subtype)
  refine ⟨b, b.2, fun x a => ?_⟩
  rw [sub_dotProduct, sub_eq_zero, ← toBilin'_apply', ← toBilin'_apply']
  exact (LinearMap.congr_fun e ⟨x, a⟩).symm
theorem pairing_radical_eq_zero (h : D.lie_subspace_compatible U y) : ∀ w ∈ derivation_residue_set U, (∀ x ∈ derivation_residue_set U, w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0) → w = 0 :=
  fun w a k => by_contra fun wei_121 => (quadratic_form_neg h.1 wei_121).ne
    (k _ (add_mem a ((derivation_residue_set U).smul_mem _ (ad_mem_of_mem_derivation_residue h.2.2 _ (ad_mem_of_mem_derivation_residue h.2.2 w a)))))
theorem real_pairing_zero_of_rat_pairing_zero {w : complex_coordinate_condition D.n ℚ} (h : ∀ x ∈ U, w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) : ∀ x ∈ derivation_residue_set U, cartier_operator_of_perfect_field w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 :=
  fun x a => (toBilin'_apply' _ _ _).symm.trans ((mul_vec_mem_of_generators (W := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℝ) (cartier_operator_of_perfect_field w)))).2 (fun z c =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [cartier_operator_of_perfect_field, scaled_mul_mem_filtration, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (h z c))) a)
theorem exists_orthogonal_lattice_correction {n : ℕ} {K : Type} [Field K] (ι : ℤ →+* K) (v : transform_compatible n ℤ) (N : K) (V : Submodule K (complex_coordinate_condition n K))
    (κ : transform_compatible n K) (h : ∀ i, (fun j => ι (v j i)) ∈ V ∧ ∀ x ∈ V, (N • Pi.single i (1 : K) - fun j => ι (v j i)) ⬝ᵥ κ *ᵥ x = 0)
    (z : complex_coordinate_condition n K) : v.map ι *ᵥ z ∈ V ∧ ∀ x ∈ V, (N • z - v.map ι *ᵥ z) ⬝ᵥ κ *ᵥ x = 0 := by
  have e : v.map ι *ᵥ z = ∑ i, z i • fun j => ι (v j i) := funext fun j => by simp [mulVec, dotProduct, mul_comm]
  refine ⟨e ▸ sum_mem fun i _ => V.smul_mem _ (h i).1, fun x a => ?_⟩
  rw [e, congrArg (N • ·) (pi_eq_sum_univ' z), Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, (h i).2 x a, smul_zero]
theorem residue_operator_single_one {n : ℕ} (i : Fin n) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) = Pi.single i 1 :=
  funext fun j => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]
theorem homogeneous_of_dot_eq_zero {N : ℕ} (is_compatible_lie_extension : 0 < N) (v : Fin D.n → complex_coordinate_condition D.n ℤ)
    (h : ∀ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v i) ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • Pi.single i (1 : ℚ) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v i)) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) :
    D.HomogeneousMetricData U N (of v)ᵀ :=
  ⟨is_compatible_lie_extension, fun a => (congrArg (fun b => b ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - b) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) (funext fun i =>
    (Int.castRingHom ℚ).map_mulVec _ a i)).mpr (exists_orthogonal_lattice_correction (Int.castRingHom ℚ) (of v)ᵀ N U _ h (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))⟩
theorem exists_homogeneous_metric_data_2 (h : D.lie_subspace_compatible U y) : ∃ N v, D.HomogeneousMetricData U N v := by
  choose b evr_100 blm_100 using fun i => exists_orthogonal_projection_1 U (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (pairing_radical_eq_zero h _ (rational_cast_mem_real_span a) (real_pairing_zero_of_rat_pairing_zero k)) j)) (Pi.single i 1)
  obtain ⟨N, is_compatible_lie_extension, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j, (b i j).den ∣ N := ⟨∏ p : Fin D.n × Fin D.n, (b p.1 p.2).den,
    Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))⟩
  choose c hc using hN
  refine ⟨N, _, homogeneous_of_dot_eq_zero is_compatible_lie_extension (fun i j => c i j * (b i j).num) fun i => ?_⟩
  rw [show (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun j => c i j * (b i j).num) = (N : ℚ) • b i from funext fun j => by
    rw [hc i j]; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mul_comm, ← mul_assoc], ← smul_sub]
  exact ⟨U.smul_mem _ (evr_100 i), fun x a => by rw [smul_dotProduct, blm_100 i x a, smul_zero]⟩
theorem bounded_annihilator_idempotent (h : y ∈ D.X) : D.pm y * D.pm y = D.pm y ∧ D.exi_101 y * D.exi_101 y = D.exi_101 y := by
  rw [pm_eq_coordinate_eval, hypersurface_evaluation_eq]
  exact adjoint_sub_eq_smul_imaginary_unit (coordinate_condition_of_mem (connectedComponentIn_subset _ _ h)) (by rw [sub_self, sub_self])
theorem matrix_condition_iff_lie_compatible (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (h : D.lie_subspace_compatible U y) {N v} (p : D.HomogeneousMetricData U N v) (a : x ∈ D.X) :
    D.weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) x ↔ D.lie_subspace_compatible U x := by
  have k := exists_orthogonal_lattice_correction (Int.castRingHom ℝ) v N (derivation_residue_set U) (scaled_mul_mem_filtration D.L ℝ) fun i => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single i 1)
    exact ⟨(congrArg (· ∈ derivation_residue_set U) (funext fun j => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])).mp (rational_cast_mem_real_span p1), fun z c => (congrArg (· ⬝ᵥ _)
      (funext fun j => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])).trans (real_pairing_zero_of_rat_pairing_zero p2 z c)⟩
  rw [show v.map (Int.cast : ℤ → ℂ) = (v.map (Int.castRingHom ℝ)).map ofReal from
    Matrix.ext fun i j => (ofReal_intCast _).symm]
  generalize v.map (Int.castRingHom ℝ) = w at k
  refine ⟨fun c => ⟨a, h.2.1, fun z m => ?_⟩, fun c => ?_⟩
  · rw [← (derivation_residue_set U).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0), ← mulVec_smul, sub_eq_zero.1 (pairing_radical_eq_zero h _
      (sub_mem ((derivation_residue_set U).smul_mem _ (rational_cast_mem_real_span m)) (k _).1) (k _).2), mulVec_mulVec, ← ((weighted_projectors_mul_inverse D).2.2 x a).2.2.1 w c,
      ← mulVec_mulVec]
    exact (k _).1
  have e : w * ad D.L ℝ x = ad D.L ℝ x * w := ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (pairing_radical_eq_zero h _ (sub_mem (k _).1 (ad_mem_of_mem_derivation_residue c.2.2 _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ ((N : ℝ) • ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_smul,
      ← mulVec_sub, ad_skew_adjoint, (k z).2 _ (ad_mem_of_mem_derivation_residue c.2.2 u m), neg_zero, sub_zero]
  have e1 : Commute (w.map ofReal) (D.complex_structure_intertwine x) := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification]
    exact Commute.map e ofRealHom.mapMatrix
  have c1 : Commute _ (D.pm x) := ((e1.smul_right I).sub_right (e1.pow_right 2)).smul_right _
  have c2 : Commute _ (D.exi_101 x) := (((e1.smul_right I).add_right (e1.pow_right 2)).smul_right _).neg_right
  exact ⟨by rw [← c1.eq, mul_assoc, mul_sub, mul_one, (bounded_annihilator_idempotent a).1, sub_self, mul_zero], by
    rw [mul_assoc, c2.eq, ← mul_assoc, sub_mul, one_mul, (bounded_annihilator_idempotent a).2, sub_self, zero_mul]⟩
theorem pairing_mem_iff (h : D.lie_subspace_compatible U y) : Lie.hermitian_pairing_eq_twice_norm_sq D.L y b ∈ exists_uniform_bound_of_small_sq_integral U ↔ b ∈ derivation_residue_set U := by
  have c : ∀ z ∈ derivation_residue_set U, block_mem_lie_algebra_iff z ∈ exists_uniform_bound_of_small_sq_integral U := fun z a => mem_cell_iff_scaled_bounds.2 fun φ =>
    mem_real_span_of_rational_duals.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)
  exact ⟨fun a => mem_real_span_of_rational_duals.2 fun φ => (congrArg (· ∈ U) (funext fun i => congrArg φ (hermitian_pairing_re b i))).mp
    (mem_cell_iff_scaled_bounds.1 a (φ ∘ₗ reLm.restrictScalars ℚ)), fun a => add_mem (c b a) ((exists_uniform_bound_of_small_sq_integral U).smul_mem I (c _ (ad_mem_of_mem_derivation_residue h.2.2 b a)))⟩
theorem slice_finrank_eq (h : D.lie_subspace_compatible U y) : finrank ℂ (D.slice U y) = D.dyadic_quadratic_valuation_bound U y := by
  have e : (derivation_residue_set U ⊓ D.pp y).map (complexify_coordinates_1 D y) = (D.slice U y).restrictScalars ℝ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b a => ⟨(pairing_mem_iff h).2 a.1, _, pm_mul_vec_eq_self h.1 a.2⟩) ?_
    rintro ξ ⟨a, η, c⟩
    have k : D.complex_structure_intertwine y *ᵥ ξ = -I • ξ := by
      rw [← c, mulVecLin_apply, mulVec_mulVec, ← smul_mulVec, IsHypersurfacePresentation.pm, mul_smul_comm, mul_sub, ← pow_succ', IsHypersurfacePresentation.complex_structure_intertwine,
        ad_cube_eq_neg (connectedComponentIn_subset _ _ h.1), mul_smul_comm, ← pow_two]
      congr 1
      match_scalars <;> ring_nf
      simp
      norm_num
    obtain ⟨u, v, rfl⟩ : ∃ u v, ξ = block_mem_lie_algebra_iff u + I • block_mem_lie_algebra_iff v :=
      ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => Complex.ext (by simp [block_mem_lie_algebra_iff]) (by simp [block_mem_lie_algebra_iff])⟩
    rw [complex_structure_mul_vec] at k
    obtain rfl : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [block_mem_lie_algebra_iff] using congrArg re (congrFun k i)
    exact ⟨u, ⟨(pairing_mem_iff h).1 a, -(ad D.L ℝ y *ᵥ u), funext fun i => by
      simpa [block_mem_lie_algebra_iff, mulVec_neg, neg_eq_iff_eq_neg, -mulVec_mulVec] using congrArg im (congrFun k i)⟩, rfl⟩
  have := (Submodule.equivMapOfInjective (complexify_coordinates_1 D y) hermitian_pairing_injective (derivation_residue_set U ⊓ D.pp y)).finrank_eq
  rw [e, finrank_residue_inf_plane h] at this
  exact (Nat.eq_of_mul_eq_mul_left two_pos (this.trans (finrank_real_of_complex (D.slice U y)))).symm

section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {L : IntegralLieBracket n} {t : ℂ}
theorem analytic_at_inverse_mul_vec {A B : ℂ → transform_compatible n ℂ} (a : AnalyticAt ℂ A t) (b : AnalyticAt ℂ B t) (h : (A t).det ≠ 0) (v : complex_coordinate_condition n ℂ) :
    AnalyticAt ℂ (fun s => ((A s)⁻¹ * B s) *ᵥ v) t := by
  obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det _).2 h.isUnit
  simp only [nonsing_inv_eq_ringInverse]
  exact ((LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap).toContinuousLinearMap.analyticAt _).comp
    (((analyticAt_inverse u).comp_of_eq a e.symm).mul b)
theorem cayley_path_differential (P : transform_compatible n ℂ) (y₀ y b₀ b₁ : complex_coordinate_condition n ℂ) {c : ℂ → complex_coordinate_condition n ℂ} {p : ℂ → transform_compatible n ℂ}
    (hc : c = fun s => ((1 - ad L ℂ (b₀ + s • b₁))⁻¹ * (1 + ad L ℂ (b₀ + s • b₁))) *ᵥ y)
    (hp : p = fun s => (2 : ℂ)⁻¹ • (I • ad L ℂ (c s) - ad L ℂ (c s) ^ 2)) (h : (1 - ad L ℂ (b₀ + t • b₁)).det ≠ 0)
    (h' : (p t * P + (1 - p t) * (1 - P)).det ≠ 0) :
    AnalyticAt ℂ (fun s => I • ((p s * P + (1 - p s) * (1 - P))⁻¹ *ᵥ p s *ᵥ y₀)) t := by
  have a : ∀ {c : ℂ → complex_coordinate_condition n ℂ}, AnalyticAt ℂ c t → AnalyticAt ℂ (fun s => ad L ℂ (c s)) t := fun h =>
    ((matrix_to_derivation_polynomial L ℂ).toContinuousLinearMap.analyticAt _).comp h
  have a1 := a (c := fun s => b₀ + s • b₁) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have a2 := a (c := c) (hc ▸ analytic_at_inverse_mul_vec (analyticAt_const.sub a1) (analyticAt_const.add a1) h y)
  have a3 : AnalyticAt ℂ p t := hp ▸ ((a2.const_smul (c := I)).sub (a2.pow 2)).const_smul (c := (2 : ℂ)⁻¹)
  simp only [mulVec_mulVec]
  exact (analytic_at_inverse_mul_vec ((a3.mul analyticAt_const).add ((analyticAt_const.sub a3).mul analyticAt_const)) a3 h'
    y₀).const_smul (c := I)
end

theorem cayley_action_block_embedding (m : b ∈ Lie.exists_ball_differentiable_scaled_chart D.L y) : (1 - ad D.L ℂ (block_mem_lie_algebra_iff b)).det ≠ 0 ∧
    ((1 - ad D.L ℂ (block_mem_lie_algebra_iff b))⁻¹ * (1 + ad D.L ℂ (block_mem_lie_algebra_iff b))) *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (Lie.projective_residue_value D.L y b) := by
  have u := m.2.det_pos.ne'
  rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, det_mul, det_mul] at u
  have e0 : ad D.L ℂ (block_mem_lie_algebra_iff b) = ofRealHom.mapMatrix (ad D.L ℝ b) := ad_complexification b
  have e1 := congrArg ofRealHom.mapMatrix (mul_nonsing_inv _ (right_ne_zero_of_mul (right_ne_zero_of_mul u)).isUnit)
  rw [map_mul, map_sub, map_one, ← e0] at e1
  refine ⟨det_ne_zero_of_right_inverse e1, ?_⟩
  rw [inv_eq_right_inv e1, e0, ← map_one ofRealHom.mapMatrix, ← map_add, ← map_mul]
  exact (complexify_mul_vec_1 _ _).symm
theorem analytic_at_real_comp {n : ℕ} {φ : complex_coordinate_condition n ℂ → ℂ} {S} {r : ℂ → complex_coordinate_condition n ℂ} {t : ℝ} (f : DifferentiableOn ℂ φ S) (a : AnalyticAt ℂ r t)
    (v : ∀ᶠ s in 𝓝 (t : ℂ), r s ∈ S) : AnalyticAt ℝ (fun t : ℝ => φ (r t)) t :=
  (((f.comp (s := {s | r s ∈ S ∧ AnalyticAt ℂ r s}) (fun _ h => h.2.differentiableAt.differentiableWithinAt)
    fun _ h => h.1).analyticAt (v.and a.eventually_analyticAt)).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt t)
theorem analytic_line_restriction_1 (ch : N.analytic_matrix_condition_17) {f} (hf : D.DifferentiablePointGerm f) {b₀ b₁ : complex_coordinate_condition D.n ℝ} : ∃ g : ℝ → ℂ, ∀ t, b₀ + t • b₁ ∈ Lie.exists_ball_differentiable_scaled_chart D.L y →
    Lie.projective_residue_value D.L y (b₀ + t • b₁) ∈ D.X → AnalyticAt ℝ g t ∧ g t = f (Lie.projective_residue_value D.L y (b₀ + t • b₁)) := by
  obtain ⟨φ, f1, f2⟩ := hf
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨c, hc⟩ : ∃ c : ℂ → complex_coordinate_condition D.n ℂ, c = fun s =>
    ((1 - ad D.L ℂ (block_mem_lie_algebra_iff b₀ + s • block_mem_lie_algebra_iff b₁))⁻¹ * (1 + ad D.L ℂ (block_mem_lie_algebra_iff b₀ + s • block_mem_lie_algebra_iff b₁))) *ᵥ block_mem_lie_algebra_iff y := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ → transform_compatible D.n ℂ, p = fun s => (2 : ℂ)⁻¹ • (I • ad D.L ℂ (c s) - ad D.L ℂ (c s) ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → complex_coordinate_condition D.n ℂ, r = fun s =>
    I • ((p s * D.pm D.y₀ + (1 - p s) * (1 - D.pm D.y₀))⁻¹ *ᵥ p s *ᵥ block_mem_lie_algebra_iff D.y₀) := ⟨_, rfl⟩
  refine ⟨fun t => φ (D.pm D.y₀ *ᵥ r t), fun t m x => ?_⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := ((ch D).1 _ frame_residual).2 _ x
  obtain ⟨e0, e1⟩ := cayley_action_block_embedding m
  rw [show block_mem_lie_algebra_iff (b₀ + t • b₁) = block_mem_lie_algebra_iff b₀ + (t : ℂ) • block_mem_lie_algebra_iff b₁ from funext fun i => by simp [block_mem_lie_algebra_iff]] at e0 e1
  generalize Lie.projective_residue_value D.L y (b₀ + t • b₁) = z at *
  have e2 : p t = D.pm z := by simp only [hp, hc, e1, IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine]
  have spe_100 : D.pm D.y₀ *ᵥ r t = D.co D.y₀ z := by rw [← shifted_commutator_sandwich_eq_zero, hr, IsHypersurfacePresentation.co, ← e2]
  have a := cayley_path_differential _ (block_mem_lie_algebra_iff D.y₀) _ _ _ hc hp e0 (by rwa [e2])
  rw [← hr] at a
  replace a : AnalyticAt ℂ (fun s => D.pm D.y₀ *ᵥ r s) t :=
    ((D.pm D.y₀).mulVecLin.toContinuousLinearMap.analyticAt _).comp a
  rw [← spe_100] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  exact ⟨analytic_at_real_comp f1 a ((tendsto_nhdsWithin_iff.2 ⟨a.continuousAt.tendsto, .of_forall fun s => by
    rw [Set.mem_setOf, mulVec_mulVec, (bounded_annihilator_idempotent frame_residual).1]⟩).eventually_mem (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ self_mem_nhdsWithin)), by rw [f2 _ x, ← spe_100]⟩

theorem lie_trace_nondegeneracy_of_extension (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) : F.lie_trace_nondegeneracy := by
  intro D U y h
  obtain ⟨shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -, -, -, -, mul_106⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h.1)
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := co D y h.1
  replace mul_106 := fun b a => (mul_106 b a).2.2 _ (lie_sub_of_sub h.2.1) (ad_mem_of_mem_derivation_residue h.2.2)
  have d : ∀ N v, D.HomogeneousMetricData U N v → D.subalgebra_compatibility U N := fun N v p => ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  refine ⟨(exists_homogeneous_metric_data_2 h).imp fun N p => p.elim (d N), fun N => ⟨fun p => ?_, fun p => p.elim (d N)⟩,
    (exists_orthogonal_projection_1 _ (pairing_radical_eq_zero h) y).imp fun a p => ⟨p.1, mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun x m => pairing_radical_eq_zero h _ ?_ fun z c => ?_⟩, lie_compatible_common_denominator h, small_range_sequence_of_det h.1,
    fun x a => ?_, slice_finrank_eq h, fun f f' a a' e => by_contra fun k => ?_, fun N v p x => matrix_condition_iff_lie_compatible weighted_projectors_mul_inverse h p⟩
  · choose v wed_100 using fun i => p.2 (Pi.single i 1)
    exact ⟨_, homogeneous_of_dot_eq_zero p.1 v (by simpa only [residue_operator_single_one] using wed_100)⟩
  · rw [mulVec_sub, ad_mul_vec_eq_neg_swap]
    exact sub_mem (neg_mem (ad_mem_of_mem_derivation_residue h.2.2 x m)) (lie_sub_of_sub h.2.1 x m a p.1)
  · exact (ad_skew_adjoint _ _ _).trans (neg_eq_zero.2 (p.2 _ (lie_sub_of_sub h.2.1 x m z c)))
  · obtain ⟨b, evr_100, rfl⟩ := shifted_commutator_sandwich_eq_zero.surjOn (c1.ge a)
    rw [(curve_point_vanishing_of_fiber_hypotheses b evr_100).1]
    exact ⟨fun m => ⟨(pairing_mem_iff h).2 ((mul_106 b evr_100).1 m.2), _, pm_mul_vec_eq_self h.1 (c2.le evr_100.1)⟩, fun m => ⟨a, (mul_106 b evr_100).2 ((pairing_mem_iff h).1 m.1)⟩⟩
  push Not at k
  obtain ⟨⟨x, x1, deformed_anticommutator⟩, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := k
  obtain ⟨u, u1, rfl⟩ := shifted_commutator_sandwich_eq_zero.surjOn (c1.ge x1.1)
  obtain ⟨v, v1, rfl⟩ := shifted_commutator_sandwich_eq_zero.surjOn (c1.ge map_zeta_ratio_inv_action.1)
  obtain ⟨g, g1⟩ := analytic_line_restriction_1 (y := y) (b₀ := u) (b₁ := v - u) ch a
  obtain ⟨g', g2⟩ := analytic_line_restriction_1 (y := y) (b₀ := u) (b₁ := v - u) ch a'
  have m := fun t (i : t ∈ Set.Icc (0 : ℝ) 1) => ad_mul_vec_eq_inclusion_mul_ad_mul_projection.add_smul_sub_mem u1 v1 i
  replace g1 := fun t i => g1 t (m t i) (c1.le (shifted_commutator_sandwich_eq_zero.mapsTo (m t i)))
  replace g2 := fun t i => g2 t (m t i) (c1.le (shifted_commutator_sandwich_eq_zero.mapsTo (m t i)))
  refine (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun t i => (g1 t i).1) (fun t i => (g2 t i).1) (fun t i => ?_)
    isPreconnected_Icc).elim (fun k => deformed_anticommutator ?_) fun k => determinant_product_equations_of_fintype ?_
  · rw [(g1 t i).2, (g2 t i).2]
    exact e _ ⟨c1.le (shifted_commutator_sandwich_eq_zero.mapsTo (m t i)), (mul_106 _ (m t i)).2 (add_mem ((mul_106 u u1).1 x1.2)
      ((derivation_residue_set U).smul_mem t (sub_mem ((mul_106 v v1).1 map_zeta_ratio_inv_action.2) ((mul_106 u u1).1 x1.2))))⟩
  · simpa using (g1 0 (by simp)).2.symm.trans (k 0 (by simp))
  · simpa using (g2 1 (by simp)).2.symm.trans (k 1 (by simp))

end finite_scale_index.L
