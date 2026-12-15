import P.TransferDerivationBounds_M89527

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Finset IsHypersurfacePresentation finite_scale_index.L Complex
open integral_matrix_polynomial_bound (Frame AnalyticLocalSection Over WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open RankedValueSpace (RationalMatrixAlgebraConditions transform_compatible_at OrthogonalTripotentDecomposition)

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p) {R : Type} [CommRing R] {M M' M'' d : ℕ} {y : complex_coordinate_condition D.n ℝ}
abbrev complex_of_rooted_direction_system (x : R →+* e.w.V) : R →+* ℂ := e.w.V.subtype.comp x
abbrev exists_combined_theta_data : ℂ →+* ℂ := e.v.σ.toRingHom
def PairedRepresentationBounds (k : transform_compatible e.s.N ℂ) : Prop := Mri_100 e.s.w k ∧ complex_scalar_tuple_condition e.v k ∧ ∃ k', complex_scalar_tuple_condition e.v k' ∧ k' * k = 1
def local_section_transform_1 (a : AnalyticLocalSection e.w C e.s M) (x : a.R →+* e.w.V) : transform_compatible e.s.m ℂ := (of fun i j => a.A i (e.s.low j).1).map (complex_of_rooted_direction_system e x)
def local_section_transform (a : AnalyticLocalSection e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R) : transform_compatible e.s.m ℂ := (of fun i j => a.d i (f j)).map (complex_of_rooted_direction_system e x)
structure ConjugateIntegralOrder (a : AnalyticLocalSection e.w C e.s M) (b : AnalyticLocalSection e.w C e.s M') (x : a.R →+* e.w.V) (η : b.R →+* a.R) (k : transform_compatible e.s.N ℂ) : Prop where
  g_of_lefschetz_and_symmetric_operators : PairedRepresentationBounds e k
  eval_complexity_bound : local_section_transform e a x (fun j => η (b.t j)) * local_section_transform_1 e b (x.comp η) = local_section_transform_1 e a x * (eval_sum_elim_eq_algebra_map_mul e.s.low k)ᵀ
  fr : ∀ ξ G G', e.ι.comp ξ = x → transform_compatible_at e a e.valuation_ring_endomorphism ξ G → transform_compatible_at e b e.valuation_ring_endomorphism (ξ.comp η) G' →
    G'.map (complex_of_rooted_direction_system e e.ι) * k = k.map (exists_combined_theta_data e) * G.map (complex_of_rooted_direction_system e e.ι)
variable {e} {a : AnalyticLocalSection e.w C e.s M} {b : AnalyticLocalSection e.w C e.s M'} {c : AnalyticLocalSection e.w C e.s M''} {x : a.R →+* e.w.V} {η : b.R →+* a.R}
  {k k' : transform_compatible e.s.N ℂ} {E E' : OrthogonalTripotentDecomposition e} {α : transform_compatible D.n ℚ}
theorem PairedRepresentationBounds.mul (h : PairedRepresentationBounds e k) (h' : PairedRepresentationBounds e k') : PairedRepresentationBounds e (k * k') :=
  let ⟨u, i, l⟩ := h.2.2; let ⟨u', i', l'⟩ := h'.2.2
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, u' * u, i'.mul i, by rw [mul_assoc, ← mul_assoc u, l, one_mul, l']⟩
theorem PairedRepresentationBounds.exi_104 (h : PairedRepresentationBounds e k) : ∃ u, PairedRepresentationBounds e u ∧ u * k = 1 :=
  let ⟨u, i, l⟩ := h.2.2; ⟨u, ⟨h.1.exi_104 l, i, k, h.2.1, mul_eq_one_comm.1 l⟩, l⟩
theorem PairedRepresentationBounds.isolate_weight_component (h : PairedRepresentationBounds e k) {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // e.s.w a = j}) (l : ℂ) (z : κ → ℂ)
    (z0 : z ≠ 0) (s : eval_sum_elim_eq_algebra_map_mul q k *ᵥ z = l • z) : e.v.ν l = 1 :=
  let ⟨u, g, i⟩ := h.exi_104
  complex_scalar_tuple_condition.exists_adjoin_coeffs_of_valuation_cover (U := eval_sum_elim_eq_algebra_map_mul q k) (U' := eval_sum_elim_eq_algebra_map_mul q u) (fun _ _ => h.2.1 _ _) (fun _ _ => g.2.1 _ _)
    (by rw [← block_diagonal_mul_2 q g.1 h.1, i, block_det_one]) z0 s
theorem product_unit_factor_mem (x : R →+* e.w.V) {g : transform_compatible e.s.N R} (u : IsUnit g) (f : Mri_100 e.s.w (g.map (complex_of_rooted_direction_system e x))) : PairedRepresentationBounds e (g.map (complex_of_rooted_direction_system e x)) :=
  let ⟨g', i⟩ := u.exists_left_inv
  ⟨f, fun _ _ => (e.valuation_le_pow_of_mem_pow _).1 (x _).2, g'.map (complex_of_rooted_direction_system e x), fun _ _ => (e.valuation_le_pow_of_mem_pow _).1 (x _).2,
    Matrix.map_mul.symm.trans (i ▸ Matrix.map_one _ (map_zero _) (map_one _))⟩
theorem mem_domain_of_series_evaluation (o : a.power_series_evaluation_condition x y E) : y ∈ D.X := (a.fr x y E o).1.choose_spec.1
theorem trace_one_ne_zero_of_finite_extension : trdeg_of_independent_coordinate_polynomials (D' := D) 1 y = y := (congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y)
theorem matrix_actions_of_mem_middle (o : a.power_series_evaluation_condition x y E) : a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials (D' := D) 1 y) E := (congrArg (a.power_series_evaluation_condition x · E) trace_one_ne_zero_of_finite_extension).mpr o
theorem orbit_approximation_even_scale (h : 0 < d) : WeightedPullbackData D D d 1 :=
  have o : D.Hom D 1 := ⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y h => (congrArg (· ∈ D.X) trace_one_ne_zero_of_finite_extension).mpr h⟩
  ⟨h, o, 1, o, mul_one _, mul_one _, fun i j => by constructor <;> simp only [one_apply] <;> split_ifs <;> simp⟩
theorem transform_single_one : intermediate_field_of_polynomial_hypotheses (1 : transform_compatible D.n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem is_unit_jacobian_det {f : Fin e.s.m → a.R} {z : b.R →+* e.w.V} {B : transform_compatible e.s.m ℂ} (h : local_section_transform e a x f * local_section_transform_1 e b z = local_section_transform_1 e a x * Bᵀ)
    (l : 1 ≤ e.v.ν B.det) : IsUnit (x (of fun i j => a.d i (f j)).det) := by
  have := congrArg (fun A => e.v.ν A.det) h
  simp only [det_mul, map_mul, det_transpose, local_section_transform, local_section_transform_1, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact (is_unit_iff_one_le_valuation_1 e).2 ((one_le_mul_of_one_le_of_one_le ((is_unit_iff_one_le_valuation_1 e).1 (a.translated_coordinate_estimate.map x)) l).trans (this.ge.trans
    (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuation_le_pow_of_mem_pow _).1 (z _).2))))
variable (H : IrreducibleChartCriterion e)
include H
theorem exists_residue_matrix_witness (m : a ∈ e.𝒜 M) (ξ : a.R →+* e.W) : ∃ G, transform_compatible_at e a e.valuation_ring_endomorphism ξ G :=
  let ⟨φ, f⟩ := (H.ok M a m).1; let ⟨G, u⟩ := H.fb M a m φ f ξ; ⟨G, φ, f, u⟩
theorem paired_splitting_comparison (m : 3 ∣ M) (o : a.power_series_evaluation_condition x y E) (o' : a.power_series_evaluation_condition x y E') : E' = E := by
  obtain ⟨γ, g, s, t⟩ := ((a.fr x y E o).2.2 y E').1 o'
  have w : D.analytic_sequence_of_auxiliary_hypotheses ⊥ y = {y} := Set.ext fun z => ⟨fun h => sub_eq_zero.1 ((mul_vec_mem_of_generators (W := ⊥)).2 (fun _ h =>
    (congrArg cartier_operator_of_perfect_field h).trans (funext fun _ => Rat.cast_zero)) h.2), fun h => (congrArg (· ∈ D.analytic_sequence_of_auxiliary_hypotheses ⊥ y) h).mpr (local_approximation_bound.mem_analytic_sequence_of_transform (mem_domain_of_series_evaluation o))⟩
  have := (H.c2 D ⊥ y γ ((Subgroup.closure_mono fun _ h => And.intro h.1 fun i j =>
    (Int.natCast_dvd_natCast.2 m).trans (h.2 i j) : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 3) g)
    ⟨local_approximation_bound.bot_lie_subspace_properties (mem_domain_of_series_evaluation o), fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, ← s])).2
  have k : inv_height_bound_iff_mul_mem γ = 1 := ext_of_mulVec_single fun i => (this _ (mem_matrix_centralizer_iff.2 fun x h => by
    rw [show x = 0 from h, ad_zero_2, zero_mulVec])).trans (one_mulVec _).symm
  rw [← t, show γ.1.map (Int.cast : ℤ → ℂ) = intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, k, transform_single_one,
    Matrix.mul_one]
theorem auxiliary_quartic_bounds (map_tensor_action_1 : a ∈ e.𝒜 M) (combine_algebra_blocks : b ∈ e.𝒜 M') (m : 3 ∣ M) (m' : 3 ∣ M') (cd : d.Coprime p) (hk : WeightedPullbackData D D d α)
    {g : GL (Fin e.s.N) a.R} (h : Over a b η g α) (o : a.power_series_evaluation_condition x y E) (o' : b.power_series_evaluation_condition (x.comp η) (trdeg_of_independent_coordinate_polynomials α y) E') :
    ∃ k, ConjugateIntegralOrder e a b x η k ∧ E' * intermediate_field_of_polynomial_hypotheses α = k * E := by
  have fl : Mri_100 e.s.w g.1 := h.2.1
  refine ⟨g.1.map (complex_of_rooted_direction_system e x), ⟨product_unit_factor_mem x g.isUnit (fl.map (map_zero _)), Matrix.ext fun i j => ?_, ?_⟩, ?_⟩
  · have u : ad e.s.L a.R (g.1 *ᵥ a.A i - ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) = g.1.map (-a.d i) * g⁻¹.1 := by
      rw [Units.eq_mul_inv_iff_mul_eq, ad_sub_1, sub_mul, ← h.1 i, ← h.2.2.1, one_smul, sub_add_cancel_right]; rfl
    have v : ∀ z, ad e.s.L ℂ (complex_of_rooted_direction_system e x ∘ z) = (ad e.s.L a.R z).map (complex_of_rooted_direction_system e x) := fun z => Matrix.ext fun i j => by
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
    have := eq_zero_of_weight_eq_zero (a.fr x y E o).2.1 (mem_domain_of_series_evaluation o) ((congrArg (Mri_100 e.s.w) ((v _).trans (congrArg (Matrix.map · (complex_of_rooted_direction_system e x)) u))).mpr
      (((fl.map (map_zero _)).mul (fl.exi_104 g.inv_mul)).map (map_zero _))) (e.s.low j).2
    rw [Function.comp_apply, Pi.sub_apply, ← congrFun (reindex_mul_vec e.s.low fl fun c l => absurd l (Fin.not_lt_zero _)) j, map_sub,
      sub_eq_zero] at this
    simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  · rintro ξ G _ rfl u ⟨φ, f, Y', t', rfl⟩
    obtain ⟨φ', f', s, w⟩ := e.integral_matrix_bound_data.nat M M' a map_tensor_action_1 b combine_algebra_blocks η g α d cd hk h φ f
    obtain ⟨Y, t, rfl⟩ := (H.ok M a map_tensor_action_1).2 φ' f' ξ G u
    have z := H.nat M M' a map_tensor_action_1 b combine_algebra_blocks φ' φ η g.1 f' f h.1 _ _ Y Y' t
      ((congrArg (fun q => RankedValueSpace.SelfAdjointLieProjection e.H (e.exi_103 b φ) (ad_mul_vec_decomposition e) (ξ.comp q) (e.valuation_ring_endomorphism.comp (ξ.comp η)) Y') s).mpr t')
    have w' : (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (ξ.comp φ') * (e.Φ a φ').map ξ :=
      (Matrix.map_mul (L := (e.Φ b φ).map η) (M := g.1) (f := ξ)).symm.trans ((congrArg (Matrix.map · ξ) w).trans
        (Matrix.map_mul (L := g.1.map φ') (M := e.Φ a φ') (f := ξ)))
    have r : Y' * (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (e.valuation_ring_endomorphism.comp ξ) * (Y * (e.Φ a φ').map ξ) := by
      rw [mul_assoc, w', ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) z
    replace r := congrArg (complex_of_rooted_direction_system e e.ι).mapMatrix r
    rw [map_mul, map_mul _ (g.1.map _)] at r
    exact r.trans (congrArg (· * _) (Matrix.ext fun i j => e.hK.1 (ξ (g.1 i j))))
  · obtain ⟨E₁, E₂, u, u', w⟩ := h.2.2.2 x y E o
    rw [paired_splitting_comparison H m o u, paired_splitting_comparison H m' o' u', Nat.cast_one, one_smul] at w
    exact w
theorem ConjugateIntegralOrder.comp (combine_algebra_blocks : b ∈ e.𝒜 M') {θ : c.R →+* b.R} (h : ConjugateIntegralOrder e a b x η k) (h' : ConjugateIntegralOrder e b c (x.comp η) θ k') :
    ConjugateIntegralOrder e a c x (η.comp θ) (k' * k) := by
  refine ⟨h'.g_of_lefschetz_and_symmetric_operators.mul h.g_of_lefschetz_and_symmetric_operators, ?_, fun ξ G G' s u u' => ?_⟩
  · rw [block_diagonal_mul_2 _ h'.g_of_lefschetz_and_symmetric_operators.1 h.g_of_lefschetz_and_symmetric_operators.1, transpose_mul, ← mul_assoc, ← h.eval_complexity_bound, mul_assoc, ← h'.eval_complexity_bound, ← mul_assoc]
    refine congrArg (· * _) (Matrix.ext fun i j => (congrArg (complex_of_rooted_direction_system e x) (value_direct_sum_ge_log_card (H.exists_polynomial_split_frame p _ _ b.t ⟨b.aeval_mem_span_of_quotient_span, b.tendsto_of_completion_fixed⟩ b.exists_unique_adic_variable_lift) b.dt a.aeval_mem_span_of_quotient_span
      a.tendsto_of_completion_fixed.toIsHausdorff η (a.d i) (θ (c.t j)))).trans ?_)
    simp only [map_sum, map_mul]
    rfl
  · obtain ⟨G₁, u₁⟩ := exists_residue_matrix_witness H combine_algebra_blocks (ξ.comp η)
    rw [← mul_assoc, h'.fr _ G₁ G' (s ▸ rfl) u₁ u', mul_assoc, h.fr ξ G G₁ s u u₁, Matrix.map_mul, mul_assoc]
theorem exists_rescaled_parameter_bounds {b b' : AnalyticLocalSection e.w C e.s 3} (combine_algebra_blocks : b ∈ e.𝒜 3) (mb' : b' ∈ e.𝒜 3) (cd : d.Coprime p) (hk : WeightedPullbackData D D d α)
    {x : b.R →+* e.w.V} {x' : b'.R →+* e.w.V} (o : b.power_series_evaluation_condition x y E) (o' : b'.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z η η' k k',
      RingHom.comp z η = x ∧ RingHom.comp z η' = x' ∧ ConjugateIntegralOrder e a b z η k ∧ ConjugateIntegralOrder e a b' z η' (k' * k) ∧ PairedRepresentationBounds e k' ∧ E' * intermediate_field_of_polynomial_hypotheses α = k' * E := by
  have h1 : WeightedPullbackData D D d 1 := orbit_approximation_even_scale hk.1
  have m : 3 ∣ 3 * 1 * d ^ 2 := dvd_mul_right 3 _
  obtain ⟨a₀, m₀, x₀, h_loc_230, g₀, ⟨E₀, h_loc_18639⟩, rfl, v₀⟩ := e.integral_matrix_bound_data.exists_pullback_evaluation 1 d 1 y b combine_algebra_blocks x E p.coprime_one_left cd h1 (mem_domain_of_series_evaluation o) (matrix_actions_of_mem_middle o)
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, rfl, v₁⟩ := e.integral_matrix_bound_data.exists_pullback_evaluation 1 d α y b' mb' x' E' p.coprime_one_left cd hk (mem_domain_of_series_evaluation o) o'
  obtain ⟨a, map_tensor_action_1, measure_parameter, θ₁, f₀, f₁, z, w₀, w₁, rfl, rfl, F, q⟩ := e.integral_matrix_bound_data.meet _ a₀ m₀ a₁ m₁ _ _ y _ _ h_loc_18639 o₁
  obtain ⟨k₀, r₀, s₀⟩ := auxiliary_quartic_bounds H m₀ combine_algebra_blocks m dvd_rfl cd h1 v₀ h_loc_18639 (matrix_actions_of_mem_middle o)
  obtain ⟨k₁, r₁, s₁⟩ := auxiliary_quartic_bounds H m₁ mb' m dvd_rfl cd hk v₁ o₁ o'
  obtain ⟨l₀, t₀, u₀⟩ := auxiliary_quartic_bounds H map_tensor_action_1 m₀ m m cd h1 w₀ q (matrix_actions_of_mem_middle h_loc_18639)
  obtain ⟨l₁, t₁, u₁⟩ := auxiliary_quartic_bounds H map_tensor_action_1 m₁ m m cd h1 w₁ q (matrix_actions_of_mem_middle o₁)
  rw [transform_single_one, Matrix.mul_one] at s₀ u₀ u₁
  obtain ⟨u, g, i⟩ := (r₀.g_of_lefschetz_and_symmetric_operators.mul t₀.g_of_lefschetz_and_symmetric_operators).exi_104
  refine ⟨_, a, map_tensor_action_1, z, measure_parameter.comp h_loc_230, θ₁.comp η₁, _, k₁ * l₁ * u, rfl, rfl, t₀.comp H m₀ r₀, ?_, (r₁.g_of_lefschetz_and_symmetric_operators.mul t₁.g_of_lefschetz_and_symmetric_operators).mul g, ?_⟩
  · rw [mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁)]; exact t₁.comp H m₁ r₁
  · rw [s₁, s₀, u₀, u₁, ← Matrix.mul_assoc k₀, ← Matrix.mul_assoc _ (k₀ * l₀), mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁),
      Matrix.mul_assoc]

end finite_scale_index.has_prescribed_valuation_exponents
