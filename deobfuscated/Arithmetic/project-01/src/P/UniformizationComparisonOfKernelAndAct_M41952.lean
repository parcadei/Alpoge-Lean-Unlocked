import P.AbelianUniformizationData_M61882
import P.FieldBoundOfComputable_M76701
import P.NormalizedCoordinatesMem_M61083

namespace NumberFieldEmbeddings_1

open Eff_100 ComplexArithmetic.K CategoryTheory AlgebraicGeometry Matrix

variable {K : Equ_100} {A A' : Abe_100 K} {e : Alg_100 →+* ℂ} {g k : ℕ} {ι : Type}

private theorem AffineRatioCover.uniformization_affine_ratio_condition (c : AffineRatioCover A.X ι) {σ U} {t : Fin g → _} {u : _ →+ WittCoordinateLift A σ}
    (x : AbelianUniformizationCondition (U := U) t u) {y : (Fin g → ℂ) → ι → ℂ} (hy : Continuous y) (y₀ : ∀ z, y z ≠ 0) {D} (hD : Dense D)
    (h : ∀ z ∈ D, c.represents_in_ratio_cover (u z).derivation_compatibility_of_realizations (y z)) (z : Fin g → ℂ) : c.represents_in_ratio_cover (u z).derivation_compatibility_of_realizations (y z) := by
  let c' : is_dependent_over_set.SmoothCoordinateFrame A.X ι :=
    { U := c.domain, t := c.ratio, vanishing_of_homogeneous_saturation := c.affine, cover := c.cover, one := c.tangent_minor_self_eq_one, inf := c.inf_eq,
      mul := c.ratio_mul, gen := c.generate }
  obtain ⟨-, j, hj, -⟩ := c'.exists_etale_solution (u z).derivation_compatibility_of_realizations
  have key (i) : y z i = y z j * ev (u z).derivation_compatibility_of_realizations (c.domain j) (c.ratio j i) := by
    obtain ⟨o, d⟩ := x.integral_of_derivation_valuation_bounds (c.domain j) (c.ratio j i)
    refine Set.EqOn.of_subset_closure (f := fun w => y w i)
      (g := fun w => y w j * ev (u w).derivation_compatibility_of_realizations (c.domain j) (c.ratio j i)) (fun w hw => ?_) (by fun_prop)
      (((continuous_apply j).comp hy).continuousOn.mul d.continuousOn) Set.inter_subset_left
      (hD.open_subset_closure_inter o) hj
    obtain ⟨k₁, k₂⟩ := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber c' (h w hw.2) j
    exact k₂ (k₁.1 hw.1) i
  exact ⟨j, hj, Ne.isUnit fun n => y₀ z (funext fun i => by rw [key, n, zero_mul, Pi.zero_apply]), key⟩

private theorem Com_100.dense_range_rational_periods (F : Com_100 A e g) :
    DenseRange fun q : polynomial_map_family_condition g → ℚ => F.period *ᵥ fun i => (q i : ℂ) :=
  F.flat_graded_frame.2.2.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)) (by fun_prop)

variable [NumberField K]

open private Com_100.exists_integral_of_interval_pairing FlatGradedFrame.eq_one_of_frame_mul_eq Com_100.is_of_fin_add_order_torsion
  from P.ExistsBoundAfterMatrixMap_M10231 in
private theorem Com_100.uniformization_comparison_of_kernel_and_action (F : Com_100 A e g) (F' : Com_100 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : compatible_group_actions K) (P : TranslatedThresholdFamily A) (P' : TranslatedThresholdFamily A') z w, IsOfFinAddOrder P → WittCoordinateLift.map A e rfl P = F.exp z →
      WittCoordinateLift.map A' e rfl P' = F'.exp (T z) → WittCoordinateLift.map A e rfl (s • P) = F.exp w → WittCoordinateLift.map A' e rfl (s • P') = F'.exp (T w)) :
    ∃ f : A.X ≅ A'.X, ∀ q : polynomial_map_family_condition g → ℚ, (F.exp (F.period *ᵥ fun i => (q i : ℂ))).derivation_compatibility_of_realizations ≫ f.hom.left =
      (F'.exp (T (F.period *ᵥ fun i => (q i : ℂ)))).derivation_compatibility_of_realizations := by
  obtain ⟨a, ha⟩ := Com_100.exists_integral_of_interval_pairing F F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := Com_100.exists_integral_of_interval_pairing F' F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (FlatGradedFrame.eq_one_of_frame_mul_eq F.flat_graded_frame ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (matrix_correspondence_iff_intertwining F.flat_graded_frame F'.flat_graded_frame).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.exists_map_of_matrix_correspondence F' linear
  have value : ∀ q, WittCoordinateLift.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (WittCoordinateLift.map A' e rfl : TranslatedThresholdFamily A' →+ _) := PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A') e rfl
  obtain ⟨f, ψ, hf, hψ⟩ := (number_field_matrix_spec K A A' e g F F' a linear).2 unit fun s =>
    (Com_100.smul_torsion_equivariance hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.exponent_comparison s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (Com_100.is_of_fin_add_order_torsion F N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  refine ⟨f, fun q => ?_⟩
  rw [← value, ← F.map_torsion, hφ, ← hψ]
  exact (Category.assoc _ _ _).trans
    (congrArg (specMap_1 e ≫ ·) (congrArg CommaMorphism.left (hf (F.torsion q))).symm)

open private AffineRatioCover.exi_108 AffineRatioCover.pullback_point_condition_iff from P.ExistsBoundAfterMatrixMap_M10231 in
private theorem Com_100.Isc_100.exists_affine_ratio_cover [Fintype ι] {F : Com_100 A e g} {X : SeparatingFormFamily g k _ _}
    (cover : F.Isc_100 X) {ψ : ι → V (Fin g) → ℂ} (s : X.TranslationInvariantForms ψ)
    (is_algebraic_of_is_integral_adjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ c : AffineRatioCover A.X ι, ∀ a, c.represents_in_ratio_cover (X.map a).derivation_compatibility_of_realizations fun i => ψ i (16 • a) := by
  obtain ⟨f, Λ, h⟩ := s.exists_integral_projective_family
  have tor := h.tor (e := e) is_algebraic_of_is_integral_adjoin
  obtain ⟨B, c, u, hu⟩ := tor.exists_equivariant_frame_lift K fun σ hσ =>
    h.exists_galois_intertwiner s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((residue_matrix_bound_1 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩
  obtain ⟨N, N₀, hN⟩ := cover.1
  obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have val (z) : F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (L.symm z) := (hT _).trans (congrArg u (by simp))
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (eve_101 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (val _).trans (congrArg u (L.symm_apply_apply _))⟩
  obtain ⟨φ, hφ⟩ := F.uniformization_comparison_of_kernel_and_action F' (L.symm.trans T.symm.toLinearEquiv) (fun z => by
    obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _) fun γ Q Q' z w fin hQ hQ' hw => by
      obtain ⟨a, ha, ha'⟩ := rep z
      obtain ⟨b, hb, hb'⟩ := rep w
      obtain ⟨σ, hσ⟩ := DualLieFrames.T.specialization_comparison e γ.1
      obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
      rw [hb']
      refine (hu.exists_independent_descent (g := γ) hσ (hQ'.trans ha') _).2 (h.equivariant_period_action s
        (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
        (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) ?_)
      rw [← ha, ← hb, ← hQ, ← hw]
      exact cover.wit_101 hσ Q
  let c' : AffineRatioCover B.X ι := ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul, c.gen⟩
  have all := (AffineRatioCover.exi_108 c' φ).uniformization_affine_ratio_condition F.exp_parameter_spec (y := fun z => f (L.symm z))
    (h.embeds.differentiable.continuous.comp L.symm.toLinearMap.continuous_of_finiteDimensional)
    (fun z => h.embeds.ne_zero _) F.dense_range_rational_periods (by
      rintro _ ⟨q, rfl⟩
      rw [AffineRatioCover.pullback_point_condition_iff, hφ, val]
      exact hu.co _)
  refine ⟨AffineRatioCover.exi_108 c' φ, fun a => ?_⟩
  obtain ⟨d, d₀, hd⟩ := h.value a
  have := all (L (eve_101 X.Ω a))
  rw [L.symm_apply_apply, hd, AffineRatioCover.pullback_point_condition_iff] at this
  rw [hN, AffineRatioCover.pullback_point_condition_iff]
  exact (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul c this).2 ⟨(Units.mk0 d d₀)⁻¹, (inv_smul_smul₀ d₀ _).symm⟩

theorem field_extension_condition_holds : arithmetic_geometry_condition_6 := by
  rintro K _ A e g F χ E k _ hχ hE k₀ inv N₀ ⟨n, rfl⟩
  have n₀ : n ≠ 0 := right_ne_zero_of_mul N₀
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨X, ⟨L, L₀, hL⟩, act⟩ := F.uniform_bound_on_compact_flats hχ hE k₀ inv
  obtain ⟨Y, h_mem_2487, hact, hY⟩ := X.normalized_coordinates_mem n₀
  have cover : F.Isc_100 Y := ⟨⟨((n : ℝ)⁻¹ : ℝ) • L, by rw [det_smul_of_tower]; simp [L₀, n₀], fun a => by
    rw [hY, hL, h_mem_2487, scale_estimate_real_smul, mulVec_smul, smul_mulVec]
    rfl⟩, hact ▸ act⟩
  have M₀ : 16 * (k * n) * (k * n) ≠ 0 := by positivity
  obtain ⟨B, κ, ω, infinite_place_bounds_1, split, low⟩ := cover.scaled_torsion_value_fixed M₀ (dvd_mul_right _ _)
  obtain ⟨m, -, ψ, s, hψ⟩ := SeparatingFormFamily.norm_transform_of_stabilizer_fixed M₀ dvd_rfl split infinite_place_bounds_1 (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨c, hc⟩ := cover.exists_affine_ratio_cover s fun i => (hψ i).is_algebraic_of_is_integral_adjoin
  obtain ⟨ker, exp⟩ := X.period_subgroup_kernel_bounds (u := fun z => F.exp (L *ᵥ z)) hL
  have up (x : V (Fin g)) : Y.map (n • x) = F.exp (L *ᵥ eve_101 X.Ω x) := by
    rw [hY, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ r₀, hL]
  have level (x : V (Fin g)) : 16 • n • x = ((16 * n : ℕ) : ℝ) • x := by rw [Nat.cast_smul_eq_nsmul, mul_smul]
  refine ⟨m, ⟨⟨F.exists_chart_for_parameter_fiber, F.parameter, F.exp, X.Ω, L, c, fun l x => ψ l (((16 * n : ℕ) : ℝ) • x), F.dim_eq, F.exp_parameter_spec,
    X.exi_130, L₀, k₀, ker, exp, fun l => ?_, fun l x hx => funext fun y => ?_, fun b => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨f, hf, val⟩ := (s.isTheta l).1
    refine ⟨fun z => f (((16 * n : ℕ) : ℂ) • z), by fun_prop, fun x => ?_⟩
    simp only [val, h_mem_2487, Prod.smul_fst, valuation_estimate_smul, scale_estimate_real_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_natCast]
    congr 2
    push_cast
    ring
  · have := congrFun ((s.isTheta l).2 _ ((up x).trans hx)) (((16 * n : ℕ) : ℝ) • y)
    rw [← this, level, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, smul_add, sym_smul_left_2, sym_smul_right]
    congr 2
    push_cast
    ring
  · obtain ⟨v, wed_100⟩ := s.weight_eq_mul_theta_coefficient (t := field_range_le_of_ratios_generate b) fun y hy => by
      obtain ⟨l, hl⟩ := X.integral _ ((hY y).symm.trans hy)
      rw [(inv_smul_eq_iff₀ r₀).1 hl, AdjointGeneratingTriple.integral_generator_mod_prime, smul_smul, sym_smul_left_2, sym_smul_right, lattice_embedding_pairing]
      generalize (AdjointGeneratingTriple.up b).1 ⬝ᵥ l.2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ l.1 = z
      exact ⟨z, by push_cast; field_simp⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, funext fun x => ?_⟩
    rw [generic_point_eq_orbit_eval X.exi_130, ← h_mem_2487, wed_100, Finset.sum_apply]
    rfl
  · have := hc (n • x)
    rwa [up, level] at this

end NumberFieldEmbeddings_1
