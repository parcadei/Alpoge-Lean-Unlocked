import P.DifferentialMembershipIff_M04459
import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.TorsionLatticeCriterion_M37848

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module CategoryTheory AlgebraicGeometry ComplexTorusAction Filter MonObj
open AbelianSetting_1 (Ground_1 AbelianVariety_1 height_representation_and_dense_point_condition theta_coordinate_height_bound)

variable {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {m : ℕ}

private def exists_curve_derivation_bound (c : A.AffineRatioCover m) : AffineRatioCover A.underlying_abelian_variety.to_abelian_variety_2.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def adapted_coordinate_lift (P : A.is_adapted_family) : WittCoordinateLift A.underlying_abelian_variety.to_abelian_variety_2 (RingHom.id K) := Additive.ofMul P

omit [NumberField K] in
private theorem adapted_coordinate_lift_zpow (P : A.is_adapted_family) (j : ℤ) : adapted_coordinate_lift (P ^ j) = j • adapted_coordinate_lift P := rfl

private theorem matrix_height_bound_mono_1 {g D D' : ℕ} {H H' : ℝ} {Ω : AbelianSetting_1.Siegel_1 g} (h : theta_coordinate_height_bound Ω D H)
    (hD : D ≤ D') (hH : H ≤ H') : theta_coordinate_height_bound Ω D' H' := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hD, c.trans hH⟩

private theorem ArithmeticComplexityBounds.one_le_log_norm_discr_sum {g k Γ} {X : ComplexTorusAction g k Γ} {D H} (h : X.ArithmeticComplexityBounds D H) : 1 ≤ H := by
  obtain ⟨S, -, h⟩ := h.finite_place_sum_bound
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)).trans h

private theorem torus_action_condition.mono {g k Γ} {X : ComplexTorusAction g k Γ} {S T} (h : torus_action_condition X S) (le : S ⊆ T) :
    torus_action_condition X T := fun r r₀ hr F hF z => h r r₀ hr F hF fun x hx => z x (le hx)

private theorem exists_period_cover_and_split_embedding (differential_membership_iff : height_representation_and_dense_point_condition) (free : ideal_norm_condition_3) (rules : dedekind_integrality_condition_17) (theta_bound_sq : number_field_ideal_condition_15)
    (principal : exists_split_polarized_torus_embedding) (exists_supported_symplectic_reduction : coordinate_weight_condition) (lift : dedekind_prime_ideal_condition_2) (law : dedekind_arithmetic_condition_71) (geometric_compatibility : number_field_ideal_factorization_condition)
    (point : valuation_lift_with_prescribed_residue) {e C} (height_bound_of_log_estimate : weighted_order_bound e C) {c : A.AffineRatioCover m} {P : A.is_adapted_family} {q : ℝ}
    (hq : c.affine_ratio_height_bound P q) {ε : Alg_100 →+* ℂ} {U} {t : Fin (dim A.underlying_abelian_variety.to_abelian_variety_2) → _}
    {u : _ →+ WittCoordinateLift _ (ε.comp (algebraMap K Alg_100))} (hu : AbelianUniformizationCondition (X := A.underlying_abelian_variety.to_abelian_variety_2) (U := U) t u) :
    ∃ (k : ℕ) (Z : PeriodCoverData (exists_curve_derivation_bound c) u k) (X : _) (a : _) (W : ComplexTorusAction (8 * A.relative_dimension_eq_one) 1 _) (ψ : Hom X W)
      (χ : Hom W X), Z.RelativeSlopeMeasure (e := ε) X ∧ (∀ j : ℤ, Z.witt_point_condition (j • adapted_coordinate_lift P) (j • a) ∧
        (j • a ∈ X.period_subgroup_locus ↔ j • adapted_coordinate_lift P = 0)) ∧ ψ.PolarizedTorusEmbedding ∧
        (∀ x, χ.real (ψ.real x) = x) ∧ 0 ≤ q ∧ W.directional_order_condition (ψ.real a) (weight_factor e C (8 * A.relative_dimension_eq_one) (finrank ℚ K)) q := by
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (exists_curve_derivation_bound c) U t u hu
  obtain ⟨X, hX⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨exists_bounded_rational_representation, ne, -⟩ := geometric_compatibility K _ ε m _ U t u hu k Z X hX
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z X (adapted_coordinate_lift P) hX
  obtain ⟨W, ψ, χ, hψ, hχ⟩ := principal _ _ _ X
  have index := index_ne_zero_and_le_finrank (K := K) (e := ε)
  have height : X.period_value_model_condition a q := by
    refine (rules _ _ _ X a q fixed).1 2 _ Z.embedding_comparison_of_local_bounds index.1 exists_bounded_rational_representation ne fun δ δ₀ => ?_
    filter_upwards [hq.eventually_lt_const (show q < q + δ / 4 by linarith), eventually_gt_atTop 0] with j hj j₀
    intro L _ _ i y hy
    obtain ⟨⟨x, hx⟩, e₁, -⟩ := ((differential_membership_iff.1 K A).2 (P ^ j)).2 m c
    obtain ⟨⟨x', hx'⟩, e₂, -⟩ := ((differential_membership_iff.1 K A).2 (P ^ j)⁻¹).2 m c
    obtain ⟨w, hw, e₃⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    have e₄ := free _ L K i _ _ y w hy hw
    have L₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
    rw [e₁ x hx, e₂ x' hx', div_lt_iff₀ (by positivity), ← add_div] at hj
    rw [← div_le_iff₀' L₀, e₄, e₃, mul_div_assoc]
    push_cast
    linarith
  have pass := theta_bound_sq _ _ _ W _ _ X ψ a hψ
  exact ⟨k, Z, X, a, W, ψ, χ, hX, fun j => ⟨(ha j).1, (ha j).2.1⟩, hψ, hχ, height.1,
    exists_supported_symplectic_reduction e C height_bound_of_log_estimate _ _ W _ _ q index.1 index.2 (pass.1.2 fixed) ((pass.2 index.1 fixed q).2 height)⟩

omit [NumberField K] in
private theorem exists_absolute_value_extension (σ : K →+* ℂ) : ∃ ε : Alg_100 →+* ℂ, ε.comp (algebraMap K Alg_100) = σ := by
  let _ := σ.toAlgebra
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K Alg_100 := .tower_top (K := ℚ) K
  exact ⟨_, (IsAlgClosed.lift : Alg_100 →ₐ[K] ℂ).comp_algebraMap⟩

private theorem exists_abelian_uniformization_2 (A : AbelianVariety_1 K) : ∃ (ε : Alg_100 →+* ℂ) (U : _) (t : Fin (dim A.underlying_abelian_variety.to_abelian_variety_2) → _)
    (u : _ →+ WittCoordinateLift _ (ε.comp (algebraMap K Alg_100))), AbelianUniformizationCondition (X := A.underlying_abelian_variety.to_abelian_variety_2) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (Alg_100 →+* ℂ) := ⟨(IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((AbelianSetting_1.differential_membership_iff.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K Alg_100))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem weight_products_le_number_field_bound (e C : ℕ → ℕ → ℕ) (g d : ℕ) : 128 * weight_factor e C (8 * g) d ≤ scaled_translated_frame_bound e C g d ∧
    d * weight_factor e C (8 * g) d ≤ scaled_translated_frame_bound e C g d := by
  unfold scaled_translated_frame_bound
  constructor <;> gcongr <;> omega

private theorem complex_structure_criterion {g k G Γ} {X : ComplexTorusAction g k Γ} {W : ComplexTorusAction G 1 Γ} {ψ : Hom X W} {χ : Hom W X}
    (h : ∀ x, χ.real (ψ.real x) = x) {ν : ℕ} {a} (o : ν • ψ.real a ∈ W.period_subgroup_locus) : ν • a ∈ X.period_subgroup_locus := by
  have := χ.real_map_mem_period_subgroup_1 o
  rwa [map_nsmul, h] at this

private theorem abelian_uniformization_descent (dense : is_fractional_ideal) (h_arg_1832 : endomorphism_embedding_condition) {c : A.AffineRatioCover m}
    {P : A.is_adapted_family} {ε : Alg_100 →+* ℂ} {U} {t : Fin (dim A.underlying_abelian_variety.to_abelian_variety_2) → _} {u : _ →+ WittCoordinateLift _ (ε.comp (algebraMap K Alg_100))}
    (hu : AbelianUniformizationCondition (X := A.underlying_abelian_variety.to_abelian_variety_2) (U := U) t u) {k} {Z : PeriodCoverData (exists_curve_derivation_bound c) u k} {X} (hX : Z.RelativeSlopeMeasure (e := ε) X)
    {a} (ha : Z.witt_point_condition ((1 : ℤ) • adapted_coordinate_lift P) ((1 : ℤ) • a)) (h : AbelianVariety_1.IsDense (AbelianVariety_1.hom_polynomial_submodule P)) :
    torus_action_condition X (.range fun ρ : Hom X X => ρ.real a) := by
  rw [one_smul, one_smul] at ha
  choose ρ hρ using fun f => h_arg_1832 K _ ε m _ U t u hu k Z X f hX
  refine (dense K _ ε m _ U t u hu k Z X _ (fun f : A.toGrp ⟶ A.toGrp => adapted_coordinate_lift (P ≫ f.hom.hom)) (fun f => (ρ f).real a)
    hX (fun f => ?_) fun O hO => ?_).mono (Set.range_comp_subset_range ρ fun ρ : Hom X X => ρ.real a)
  · refine (congrArg (·.left) (hρ f a)).trans ?_
    exact (congrArg (· ≫ f.hom.hom.left) ha).trans (Category.assoc _ _ _)
  · obtain ⟨_, ⟨f, rfl⟩, hf⟩ := h O hO
    exact ⟨f, hf⟩

private theorem abelian_log_bound_of_arithmetic_estimate {B : ℕ → ℕ → ℕ} (reduction_of_canonical_height_hypotheses : AbelianSetting_1.binary_growth_condition B) {c'}
    (linear : AbelianSetting_1.polynomial_jet_compatibility c') : AbelianSetting_1.uniform_double_index_bound fun g d => B g d * (c' (g, d, 1) + 1) := by
  intro K _ A m c P q hq g₀ h σ Λ hΛ
  obtain ⟨S, hS, sum⟩ := reduction_of_canonical_height_hypotheses K A m c P q hq g₀ h
  obtain ⟨h₁, h₂⟩ := linear K A S σ Λ 1 hS hΛ one_ne_zero
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  beta_reduce
  generalize B A.relative_dimension_eq_one (finrank ℚ K) = B at sum ⊢
  generalize c' (A.relative_dimension_eq_one, finrank ℚ K, 1) = D at h₁ h₂ ⊢
  have B₁ : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at sum
    linarith)
  have hD : D ≤ B * (D + 1) := by nlinarith
  have hH : D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) ≤
      (B * (D + 1) : ℕ) * (q + Real.log |(discr K : ℝ)|) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hD) D₀
    have := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) D)
    push_cast at *
    nlinarith
  exact ⟨h₁.imp fun _ o => ⟨o.1, matrix_height_bound_mono_1 o.2 hD hH⟩, fun Ω o => matrix_height_bound_mono_1 (h₂ Ω o) hD hH⟩

omit [NumberField K] in
private theorem relative_slope_measure_estimate {B : Abe_100 K} {ε : Alg_100 →+* ℂ} {g k g' k' : ℕ} {c : AffineRatioCover B.X (Fin m)}
    {u : (Fin g → ℂ) →+ WittCoordinateLift B (ε.comp (algebraMap K Alg_100))} {Z : PeriodCoverData c u k} {X} (hX : Z.RelativeSlopeMeasure X)
    {Ω : AbelianSetting_1.Siegel_1 g'} {N : Matrix (Fin g') (Fin g) ℂ} {Q : Matrix (Fin g) (Fin g') ℂ} (h_arg_12067 : Q * N = k' • 1)
    (hN : ∀ x ∈ X.period_subgroup_locus, ∃ l, N *ᵥ eve_101 X.Ω x = eve_101 Ω.1 (exists_kernel_vector_or_bounded_multiplier l))
    (hQ : ∀ l, ∃ x ∈ X.period_subgroup_locus, Q *ᵥ eve_101 Ω.1 (exists_kernel_vector_or_bounded_multiplier l) = eve_101 X.Ω x) : AbelianSetting_1.siegel_lattice_condition u.ker Ω k' := by
  have unit := Z.det_ne_zero.isUnit
  obtain ⟨R, hR⟩ := Z.exi_130.exists_continuous_linear_equiv_uniformization
  rw [hX.period] at hN hQ
  refine ⟨N * Z.linear⁻¹, Z.linear * Q, ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, h_arg_12067, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      mul_nonsing_inv _ unit]
  · obtain ⟨x, hx⟩ := R.surjective (Z.linear⁻¹ *ᵥ z)
    rw [hR] at hx
    obtain ⟨l, hl⟩ := hN x ((hX.periods x).2 (by
      rw [Z.coordinate_pow_eq_sum, hx, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
      exact hz))
    exact ⟨Sum.elim l.1 l.2, (finite_place_sum.ControlledFiberMap.period_map_eq_mul_vec Ω.1 _).symm.trans (hl.symm.trans (by rw [hx, mulVec_mulVec]))⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx, e₁⟩ := hQ (n ∘ Sum.inl, n ∘ Sum.inr)
    rw [finite_place_sum.ControlledFiberMap.period_map_eq_mul_vec] at e₁
    have := (hX.periods x).1 hx
    rw [Z.coordinate_pow_eq_sum, ← e₁, mulVec_mulVec] at this
    exact this

section

variable (differential_membership_iff : height_representation_and_dense_point_condition) (free : ideal_norm_condition_3) (rules : dedekind_integrality_condition_17) (theta_bound_sq : number_field_ideal_condition_15)
  (principal : exists_split_polarized_torus_embedding) (exists_supported_symplectic_reduction : coordinate_weight_condition) (lift : dedekind_prime_ideal_condition_2) (law : dedekind_arithmetic_condition_71) (geometric_compatibility : number_field_ideal_factorization_condition)
  (point : valuation_lift_with_prescribed_residue) {e C : ℕ → ℕ → ℕ} (height_bound_of_log_estimate : weighted_order_bound e C)
include differential_membership_iff free rules theta_bound_sq principal exists_supported_symplectic_reduction lift law geometric_compatibility point height_bound_of_log_estimate

private theorem prime_dedekind_condition : AbelianSetting_1.lang_silverman_height_bound (scaled_translated_frame_bound e C) := fun K _ A m c P q hq => by
  obtain ⟨ε, U, t, u, hu⟩ := exists_abelian_uniformization_2 A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, finset_spec, hν, h⟩ :=
    exists_period_cover_and_split_embedding differential_membership_iff free rules theta_bound_sq principal exists_supported_symplectic_reduction lift law geometric_compatibility point height_bound_of_log_estimate hq hu
  have B := (weight_products_le_number_field_bound e C A.relative_dimension_eq_one (finrank ℚ K)).1
  refine h.imp (fun o => ⟨ν, finset_spec, by omega, ?_⟩) fun ⟨_, _, _, _, Y, _, _, _, _, low⟩ => (ArithmeticComplexityBounds.one_le_log_norm_discr_sum low).trans ?_
  · have := (ha ν).2.1 (natCast_zsmul a ν ▸ complex_structure_criterion hχ o)
    rwa [natCast_zsmul] at this
  · gcongr
    omega

variable (eventually_transfer_to_alg_closed_fields : IntegralZeroSetBounds) (dense : is_fractional_ideal) (h_arg_1832 : endomorphism_embedding_condition)
include eventually_transfer_to_alg_closed_fields dense h_arg_1832

private theorem ideal_norm_bound_of_integral_specialization (integral_coordinate_specialization : uniform_prime_ideal_bound) (good : iterated_derivative_bound_away_from_primes) :
    AbelianSetting_1.binary_growth_condition (scaled_translated_frame_bound e C) := fun K _ A m c P q hq g₀ h => by
  obtain ⟨ε, U, t, u, hu⟩ := exists_abelian_uniformization_2 A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, finset_spec, -, hν⟩ :=
    exists_period_cover_and_split_embedding differential_membership_iff free rules theta_bound_sq principal exists_supported_symplectic_reduction lift law geometric_compatibility point height_bound_of_log_estimate hq hu
  obtain ⟨off, on⟩ := eventually_transfer_to_alg_closed_fields _ _ _ X a ν g₀ finset_spec.ne' (abelian_uniformization_descent dense h_arg_1832 hu hX (ha 1).1 h)
  obtain ⟨g', -, k', -, Y, φ, b, -, hb, low⟩ := hν.resolve_left fun o => off (complex_structure_criterion hχ o)
  obtain ⟨S, hS, sum⟩ := low.finite_place_sum_bound
  obtain ⟨T, hT, out⟩ := (integral_coordinate_specialization K).2.2 S
  replace hb := χ.real_map_mem_period_subgroup_1 hb
  rw [map_sub, map_nsmul, hχ] at hb
  refine ⟨T, fun w hw => AbelianSetting_1.period_cover_representation.2 (ArithmeticLattices.period_cover_representation.2 (good K _ ε m _ U t u hu k Z X S w hX
    (on _ _ Y (χ.comp φ) b hb S hS) (out w hw))), ?_⟩
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (weight_products_le_number_field_bound e C A.relative_dimension_eq_one (finrank ℚ K)).2) q₀
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left sum (zero_le_one.trans d₁)]

private theorem exists_upper_triangular_factor (inside : dedekind_ideal_inequality_condition) (classical : siegel_height_transfer) {c : A.AffineRatioCover m} {P : A.is_adapted_family} {q : ℝ}
    (hq : c.affine_ratio_height_bound P q) (g₀ : dim A.underlying_abelian_variety.to_abelian_variety_2 ≠ 0)
    (h : AbelianVariety_1.IsDense (AbelianVariety_1.local_differential_module P)) {ε : Alg_100 →+* ℂ} {U} {t : Fin (dim A.underlying_abelian_variety.to_abelian_variety_2) → _}
    {u : _ →+ WittCoordinateLift _ (ε.comp (algebraMap K Alg_100))} (hu : AbelianUniformizationCondition (X := A.underlying_abelian_variety.to_abelian_variety_2) (U := U) t u) :
    ∃ h ≤ 8 * A.relative_dimension_eq_one, ∃ (Ω : AbelianSetting_1.Siegel_1 h) (k : ℕ), 0 < k ∧
      k ≤ scaled_translated_frame_bound e C A.relative_dimension_eq_one (finrank ℚ K) ∧ AbelianSetting_1.siegel_lattice_condition u.ker Ω k ∧ theta_coordinate_height_bound Ω
        (scaled_translated_frame_bound e C A.relative_dimension_eq_one (finrank ℚ K)) (scaled_translated_frame_bound e C A.relative_dimension_eq_one (finrank ℚ K) * q) := by
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, hψ, hχ, q₀, ν, finset_spec, -, hν⟩ :=
    exists_period_cover_and_split_embedding differential_membership_iff free rules theta_bound_sq principal exists_supported_symplectic_reduction lift law geometric_compatibility point height_bound_of_log_estimate hq hu
  have off := (eventually_transfer_to_alg_closed_fields _ _ _ X a ν g₀ finset_spec.ne' (abelian_uniformization_descent dense h_arg_1832 hu hX (ha 1).1 fun O hO =>
    (h O hO).imp fun _ o => ⟨((differential_membership_iff.1 K A).2 P).1 o.1, o.2⟩)).1
  obtain ⟨g', hg', k', hk', Y, φ, b, hφ, hb, low⟩ := hν.resolve_left fun o => off (complex_structure_criterion hχ o)
  obtain ⟨N, Q, h_arg_12067, hN, hQ⟩ := inside _ _ _ X _ W ψ χ g' k' Y φ a b ν hψ hχ hφ finset_spec.ne'
    (dense K _ ε m _ U t u hu k Z X ℤ (fun j => j • adapted_coordinate_lift P) (fun j => j • a) hX (fun j => (ha j).1) fun O hO => by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h O hO
      exact ⟨j, by rw [← adapted_coordinate_lift_zpow]; exact hj⟩) hb
  obtain ⟨L, _, _, i, y, hy, deg, height⟩ := low.theta_coefficient
  have B := (weight_products_le_number_field_bound e C A.relative_dimension_eq_one (finrank ℚ K)).1
  refine ⟨g', hg', ⟨Y.Ω, Y.exi_130⟩, k', Y.ne_zero.bot_lt, by omega, relative_slope_measure_estimate hX h_arg_12067 hN hQ,
    matrix_height_bound_mono_1 (classical g' ⟨Y.Ω, Y.exi_130⟩ L i y hy) (by omega) ?_⟩
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 B) q₀
  push_cast at this
  linarith

private theorem prime_condition_of_dedekind_ideal (inside : dedekind_ideal_inequality_condition) (classical : siegel_height_transfer) :
    AbelianSetting_1.uniform_lang_silverman_bound (scaled_translated_frame_bound e C) := fun K _ A m c P q hq g₀ h σ Λ hΛ => by
  obtain ⟨ε, rfl⟩ := exists_absolute_value_extension σ
  obtain ⟨u, U, t, rfl, h₁, h₂, h₃, h₄⟩ := hΛ
  exact exists_upper_triangular_factor differential_membership_iff free rules theta_bound_sq principal exists_supported_symplectic_reduction lift law geometric_compatibility point height_bound_of_log_estimate eventually_transfer_to_alg_closed_fields dense h_arg_1832
    inside classical hq g₀ h (t := t) (u := u) ⟨h₁, h₂, h₃, h₄⟩

end

theorem uniform_bound_of_galois_measure : height_representation_and_dense_point_condition → ideal_norm_condition_3 → dedekind_integrality_condition_17 → number_field_ideal_condition_15 → exists_split_polarized_torus_embedding → uniform_prime_ideal_bound → coordinate_weight_condition →
    IntegralZeroSetBounds → dedekind_ideal_inequality_condition → dedekind_prime_ideal_condition_2 → dedekind_arithmetic_condition_71 → number_field_ideal_factorization_condition → valuation_lift_with_prescribed_residue → is_fractional_ideal → endomorphism_embedding_condition → iterated_derivative_bound_away_from_primes →
    siegel_height_transfer → ExplicitInequalities_1 :=
  fun differential_membership_iff free rules theta_bound_sq principal integral_coordinate_specialization exists_supported_symplectic_reduction eventually_transfer_to_alg_closed_fields inside lift law geometric_compatibility point dense h_arg_1832 good
    classical _ _ height_bound_of_log_estimate =>
  have reduction_of_canonical_height_hypotheses := ideal_norm_bound_of_integral_specialization differential_membership_iff free rules theta_bound_sq principal exists_supported_symplectic_reduction lift law geometric_compatibility point height_bound_of_log_estimate eventually_transfer_to_alg_closed_fields dense
    h_arg_1832 integral_coordinate_specialization good
  ⟨prime_dedekind_condition differential_membership_iff free rules theta_bound_sq principal exists_supported_symplectic_reduction lift law geometric_compatibility point height_bound_of_log_estimate, reduction_of_canonical_height_hypotheses,
    prime_condition_of_dedekind_ideal differential_membership_iff free rules theta_bound_sq principal exists_supported_symplectic_reduction lift law geometric_compatibility point height_bound_of_log_estimate eventually_transfer_to_alg_closed_fields dense h_arg_1832
      inside classical, fun _ => abelian_log_bound_of_arithmetic_estimate reduction_of_canonical_height_hypotheses⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
