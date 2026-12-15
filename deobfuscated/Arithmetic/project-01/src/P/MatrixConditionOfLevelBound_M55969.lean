import P.ValuationCoverOfFiniteData_M29228

namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

section
open ComplexArithmetic.K Matrix Module Height

theorem log_height_le_of_orbit_approximation : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AlgebraicPeriodData g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 → finrank ℚ L ≤ n → Adj_101 W →
      period_matrix_height_condition n W → period_matrix_relation_1 z.Ω W k → logHeight z.y ≤ height_error_term n := by
  unfold height_error_term
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.exists_finite_order_relation_expansion k₀ hM z.exi_130 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.torsion_subgroup_reduction
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => theta_coefficient_ne_zero hW (M := 8) (by decide) (by decide) (funext fun b => by
    rw [theta_coefficient_eq_phase_mul_constant hW, e, q, Pi.zero_apply, mul_zero])
  have infinite_place_bounds_1 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := embedding_power_comparison (δ := FiniteRelationWitnesses (Fin h) 2) (ε := FiniteRelationWitnesses (Fin g) (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • theta_coefficient (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinite_place_bounds_1) (theta_coefficient_ne_zero hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h) (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := theta_fourth_power_expansion hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) : Fintype.card (FiniteRelationWitnesses (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by omega, card _ _ _ (by omega) le_rfl two_pos]

theorem period_matrix_polynomial_height_bound : ∀ (g h k n : ℕ) (L : Eff_100.Equ_100) [NumberField L]
    (z : AlgebraicPeriodData g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n → Adj_101 W →
    period_matrix_height_condition n W → period_matrix_relation_1 z.Ω W k → period_matrix_height_condition (polynomial_size_bound_of_two_parameters n) z.Ω := by
  have bound := log_height_le_of_orbit_approximation
  unfold polynomial_size_bound_of_two_parameters
  generalize height_error_term = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.period_height_le_of_log_height (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add, hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def frame_index_condition (β n S : ℕ) : Prop := subgroup_bound_condition β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  period_subgroup_matrix_condition Λ Ω ∧ period_matrix_height_condition S Ω ∧ FlatGradedFrame (period_matrix_1 Ω) j ∧ integral_matrix_compatibility_1 j (-J _ ℤ) S

section
open Matrix NumberField Module IdealMatrices int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

theorem matrix_condition_of_level_bound {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : polynomial_growth_bounds_compatible M C) (level : ∀ g, differential_dimension_bound g ∣ M g) {E : ℕ}
    (p : composite_degree_bound M C β ≤ E) : frame_index_condition β n (field_complexity_bound β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [composite_degree_bound, field_complexity_bound] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : number_field_degree_bound (matrix_size_bound_4 β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : towerConst_1 D ≤ towerConst_1 E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold towerConst_1
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : towerConst_1 E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * Eff_100.dim A ≤ 32 * β := by omega
  have g₄ : 8 * Eff_100.dim A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := exists_arithmetic_period_data β n K A σ U t u hb hA hK good x
  obtain ⟨j, eve_101, pr⟩ := exists_flat_frame_of_orbit_approximation factor.1
  refine ⟨Ω, j, factor, ?_, eve_101, ?_⟩
  · obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * Eff_100.dim A)
    obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ := own _ (matrix_size_bound_4 β + m) M₀ h_loc_9582
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg scaled_ball_mean_le_integral
    have le : n ≤ counting_tower_bound β n := le_add_right le_add_self
    exact (z.period_height_le_of_log_height M₀ h_loc_9582 (le_add_left (deg.trans hE)) (θ.num_100 z (hc _ g₁ _ deg)
      (scaled_ball_mean_le_integral.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * Eff_100.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (period_locus_iff_mem_lattice (b := matrix_size_bound_4 β + m) M₀ h_loc_9582 le_self_add
    (le_add_left (hm _ g₄)))
  refine (witt_level_evaluation _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (eve_101.exists_joint_modular_model.exists_bounded_degree_period_data (H := 3 ^ (E * (1 + Y) + E)) M₀ h_loc_9582 (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, exists_kernel_vector_or_bounded_multiplier⟩ => ?_)).mono le_self_add
  · rw [number_field_matrix_bound, ← tuple_height_weight]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [exists_kernel_vector_or_bounded_multiplier, ← mem_period_locus_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg scaled_ball_mean_le_integral
  exact ⟨L, ‹_›, z, rfl, (le_add_left (deg.trans hE)).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_of_log_height_le_1 (θ.num_100 z (hc _ g₄ _ deg)
      (scaled_ball_mean_le_integral.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))⟩

theorem frame_index_condition.period_height_of_matrix_condition (s : frame_index_condition β n S) (k : ℕ) :
    subgroup_bound_condition β n fun Λ => ∀ Ω, lattice_matrix_condition Λ Ω k.factorial → period_matrix_height_condition (field_size_bound_1 β S k) Ω := by
  obtain ⟨f, q⟩ := And.intro matrix_condition_of_factorial_bound period_matrix_polynomial_height_bound
  unfold field_size_bound_1
  generalize extension_degree_bound_2 = F, polynomial_size_bound_of_two_parameters = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨h_mem_2487, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, eve_101, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor eve_101 (span.mono (by omega))
    ⟨h_mem_2487, N, hN, ker, fun v wed_100 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v wed_100) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := approximate_translation_weight_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := frobenius_lift_bound (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.bounded_doubled_coordinates k₀ r)
    (by omega) k₀ le_add_self fun _ => B.affine_lie_morphism_of_torsion_fixed k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open Matrix Eff_100
open private IsInvariantCoveringOn.graded_frame_lattice_transfer period_subgroup_matrix_condition.graded_frame_lattice_transfer lattice_rank_condition.integral_period_pairing from P.TorusApproximationOfLinearMaps_M29564

theorem frame_index_condition.exists_factorial_polarization (s : frame_index_condition β n S) {t : ℕ} (ht : S + 16 * β ≤ t) : uniformization_principle β n fun F =>
    complex_structure_condition F.complex (field_degree_bound_4 t).factorial ∧
      ∃ E, IsPolarizationOfExponent F.complex E (field_degree_bound_4 t).factorial := by
  unfold field_degree_bound_4
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, eve_101, span⟩ := s K A _ _ _ _ hb hd hK good F.exp_parameter_spec
  obtain ⟨j', exists_pow_fix_of_is_algebraic, pr⟩ := exists_flat_frame_of_orbit_approximation fac.1
  obtain rfl : j = j' := eve_101.presentation_support_restriction (eve_101.1.trans exists_pow_fix_of_is_algebraic.1.symm)
  have card : Fintype.card (Fin (8 * Eff_100.dim A) ⊕ Fin (8 * Eff_100.dim A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : integral_matrix_compatibility_1 j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by omega)))) h.2⟩
  exact ⟨(period_subgroup_matrix_condition.graded_frame_lattice_transfer fac F.flat_graded_frame F.kernel eve_101 (IsInvariantCoveringOn.graded_frame_lattice_transfer pr card span)).integral_condition_of_dvd
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (lattice_rank_condition.integral_period_pairing
      (fac.lattice_representation_of_kernel_condition eve_101 (Nat.factorial_ne_zero _) (valuation_cover_of_finite_data _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.flat_graded_frame F.kernel).imp
      fun E h => h.integral_condition_of_dvd (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem frame_index_condition.polarization_single_add_sub (s : frame_index_condition β n S) : uniformization_principle β n fun F => ∀ χ, equivariant_character_condition χ →
    ∃ P, IsPolarizationOfExponent F.complex P (field_degree_bound_1 β S).factorial ∧ ∀ s, integral_matrix_pair_condition (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.exists_factorial_polarization le_rfl K A e g F hb hg hK good
  unfold field_degree_bound_1
  generalize field_degree_bound_4 _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact polarization_factorial_exponent _ _ F.complex F.law χ E _ (by simp; omega) (hd.integral_condition_of_dvd hdvd) (hE.integral_condition_of_dvd hdvd)
    (arithmetic_scheme_condition_holds_3 K A e g F χ hχ E _ hE) fun s a ha => (number_field_matrix_spec K A A e g F F a ha).1 s

end

open IdealMatrices int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap NumberField Height

theorem frame_index_condition.exists_uniform_level_constants (s : frame_index_condition β n S) (t : ℕ) : uniformization_principle β n fun {_ _ _ g} F =>
    ∀ k M (X : SeparatingFormFamily g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.Isc_100 X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.finite_lattice_configuration M (uniformization_size_bound β n S t) ω ∧ ∀ b, X.AlgebraicTorsionValues M (uniformization_size_bound β n S t) (c • X.base_estimate_of_norm_transform b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x := by
  obtain ⟨h, q⟩ := And.intro (s.period_height_of_matrix_condition t) log_height_le_of_orbit_approximation
  simp only [uniformization_size_bound]
  generalize field_size_bound_1 β S t = H, height_error_term = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ transform_compatible d c
  obtain ⟨L', _, total_degree_le_twice, h_arg_1860, fix⟩ := F.uniformization_chart_degree_bound c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans transform_compatible
  have h_loc_9582 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have exists_pow_fix_of_is_algebraic (m : polynomial_map_family_condition (Eff_100.dim A) → ℤ) :
      eve_101 X.Ω (exists_kernel_vector_or_bounded_multiplier (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ComplexArithmetic.K.eve_101]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : polynomial_map_family_condition (Eff_100.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (exists_pow_fix_of_is_algebraic (Sum.elim l.1 l.2))⟩
  have exp (m : polynomial_map_family_condition (Eff_100.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← exists_pow_fix_of_is_algebraic, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.exp_parameter_spec X.Ω ⟨X.exi_130, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := approximate_translation_weight_bound K n
  obtain ⟨e', ε, _, _, Y, ρ, definable_vector_combination, eq', -, r⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := F.exp) rfl
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩ X.exi_130 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, scaled_ball_mean_le_integral⟩ := frobenius_lift_bound (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left transform_compatible) h_loc_9582 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (definable_vector_combination.bounded_doubled_coordinates X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => definable_vector_combination.affine_lie_morphism_of_torsion_fixed X.ne_zero r
  replace scaled_ball_mean_le_integral := nat_abs_le_pow_of_log_bound hK size scaled_ball_mean_le_integral
  replace eq := eq.trans eq'
  have dyadic_quadratic_valuation_bound := eq' ▸ Y.dyadic_quadratic_valuation_bound
  generalize 3 ^ (towerConst_1 D * _) = x₁, 3 ^ (towerConst_1 _ * _) = x₂, number_field_degree_bound _ = x₃ at b deg scaled_ball_mean_le_integral h_arg_1860
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.exi_130 (eq ▸ low.mono (by omega)) (theta_matrix_relation_refl _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := exists_bounded_orbit_generator z.i hL (scaled_ball_mean_le_integral.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := exists_bounded_orbit_generator (B := B) (e.comp (algebraMap L' Alg_100)) (total_degree_le_twice.trans (by omega))
    (h_arg_1860.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := encard_automorphism_orbit_add_smul_le o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (theta_coefficient_ne_zero X.exi_130 (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) M₀)
  have val := fun a x => X.exists_theta_preimage_of_torsion M₀ d z eq b₀ a (x := x)
  refine ⟨(theta_coefficient M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((arithmetic_complexity_bounds_refl s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.is_algebraic_of_torsion M₀ d dyadic_quadratic_valuation_bound n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition
