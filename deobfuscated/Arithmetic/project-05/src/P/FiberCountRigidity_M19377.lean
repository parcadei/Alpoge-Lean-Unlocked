import P.NumberFieldCountingEstimate_M33326
import P.ExistsCommonHomogeneousDenominator_M95444
import P.SubmoduleGroupProperty_M64476
import P.ExistsJointModularModel_M44130
import P.ThetaValueEqPhaseMul_M53557
import P.Bounded_M98510

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

section
open Matrix Module Height

theorem log_height_le_of_orbit_approximation : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AlgebraicPeriodData g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → is_period_matrix W →
      period_matrix_height_condition n W → period_matrix_relation_1 z.Ω W k → logHeight z.y ≤ height_error_term n := by
  unfold height_error_term
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.exists_finite_order_relation_expansion k₀ hM z.exi_130 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.torsion_subgroup_reduction
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => theta_coefficient_ne_zero hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [theta_coefficient_eq_phase_mul_constant hW, e, q, Pi.zero_apply, mul_zero])
  have infinite_place_bounds_1 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := embedding_power_comparison (δ := paired_residue_indices (Fin h) 2) (ε := paired_residue_indices (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • theta_coefficient (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinite_place_bounds_1) (theta_coefficient_ne_zero hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := theta_fourth_power_expansion hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (paired_residue_indices (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

theorem period_matrix_polynomial_height_bound : ∀ (g h k n : ℕ) (L : faltings_data) [NumberField L]
    (z : AlgebraicPeriodData g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n →
      is_period_matrix W →
    period_matrix_height_condition n W → period_matrix_relation_1 z.Ω W k → period_matrix_height_condition (three_pow_height_error_add_index n) z.Ω := by
  have bound := log_height_le_of_orbit_approximation
  unfold three_pow_height_error_add_index
  generalize height_error_term = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.period_height_le_of_log_height (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by
    omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add,
      hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def frame_index_condition (β n S : ℕ) : Prop :=
  subgroup_bound_condition β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  period_subgroup_matrix_condition Λ Ω ∧ period_matrix_height_condition S Ω ∧ FlatGradedFrame (period_matrix_1 Ω) j ∧ integral_matrix_compatibility_1 j (-J _ ℤ) S

section
open Matrix NumberField Module

theorem matrix_condition_of_level_bound {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : polynomial_growth_bounds_compatible M C) (level : ∀ g,
    differential_dimension_bound g ∣ M g) {E : ℕ}
    (p : composite_degree_bound M C β ≤ E) : frame_index_condition β n (field_complexity_bound β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [composite_degree_bound, field_complexity_bound] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : IdealMatrices.number_field_degree_bound (matrix_size_bound_4 β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : IdealMatrices.towerConst_1 D ≤ IdealMatrices.towerConst_1 E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold IdealMatrices.towerConst_1
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : IdealMatrices.towerConst_1 E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * faltings_bound A ≤ 32 * β := by omega
  have g₄ : 8 * faltings_bound A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := exists_arithmetic_period_data β n K A σ U t u hb hA hK good x
  obtain ⟨j, eve_101, pr⟩ := exists_flat_frame_of_orbit_approximation factor.1
  refine ⟨Ω, j, factor, ?_, eve_101, ?_⟩
  · obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * faltings_bound A)
    obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ := own _ (matrix_size_bound_4 β + m) M₀ h_loc_9582
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg scaled_ball_mean_le_integral
    have le : n ≤ counting_tower_bound β n := le_add_right le_add_self
    exact (z.period_height_le_of_log_height M₀ h_loc_9582 (le_add_left (deg.trans hE)) (θ.num_100 z (hc _ g₁ _ deg)
      (scaled_ball_mean_le_integral.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * faltings_bound A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (period_locus_iff_mem_lattice (b := matrix_size_bound_4 β + m) M₀ h_loc_9582 le_self_add
    (le_add_left (hm _ g₄)))
  refine (witt_level_evaluation _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (eve_101.exists_joint_modular_model.exists_bounded_degree_period_data (H := 3 ^ (E * (1 + Y) + E)) M₀ h_loc_9582 (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, exists_kernel_vector_or_bounded_multiplier⟩ => ?_)).mono le_self_add
  · rw [number_field_matrix_bound, ← tuple_height_weight]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ :=
    p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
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
  generalize extension_degree_bound_2 = F, three_pow_height_error_add_index = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨h_mem_2487, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, eve_101, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor eve_101 (span.mono (by omega))
    ⟨h_mem_2487, N, hN, ker, fun v wed_100 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v wed_100) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := approximate_translation_weight_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    dedekind_domain_field_condition_2.abelian_exponential_periods (A := dedekind_domain_field_condition_2.proper_model A) (g := faltings_bound A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    faltings_bound_of_good_reduction (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by
      omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.period_compatibility_of_lattice k₀ r)
    (by omega) k₀ le_add_self fun _ => B.compatibility_of_fixes_torsion k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self))
      (eq.symm ▸ inside)

end

section
open Matrix

theorem frame_index_condition.exists_factorial_polarization (s : frame_index_condition β n S) {t : ℕ} (ht : S + 16 * β ≤ t) :
    uniformization_principle β n fun F =>
    complex_structure_condition F.complex (field_degree_bound_4 t).factorial ∧
      ∃ E, IsPolarizationOfExponent F.complex E (field_degree_bound_4 t).factorial := by
  unfold field_degree_bound_4
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, eve_101, span⟩ := s K A _ _ _ _ hb hd hK good F.exp_parameter_spec
  obtain ⟨j', exists_pow_fix_of_is_algebraic, pr⟩ := exists_flat_frame_of_orbit_approximation fac.1
  obtain rfl : j = j' := eve_101.presentation_support_restriction (eve_101.1.trans exists_pow_fix_of_is_algebraic.1.symm)
  have card : Fintype.card (Fin (8 * faltings_bound A) ⊕ Fin (8 * faltings_bound A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : integral_matrix_compatibility_1 j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by
      omega)))) h.2⟩
  exact ⟨(period_subgroup_matrix_condition.graded_frame_lattice_transfer fac F.flat_graded_frame F.kernel eve_101
    (IsInvariantCoveringOn.graded_frame_lattice_transfer pr card span)).integral_condition_of_dvd
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (lattice_rank_condition.integral_period_pairing
      (fac.lattice_representation_of_kernel_condition eve_101 (Nat.factorial_ne_zero _) (valuation_cover_of_finite_data _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.flat_graded_frame F.kernel).imp
      fun E h => h.integral_condition_of_dvd (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem frame_index_condition.polarization_single_add_sub (s : frame_index_condition β n S) : uniformization_principle β n fun F => ∀ χ, equivariant_character_condition χ →
    ∃ P, IsPolarizationOfExponent F.complex P (field_degree_bound_1 β S).factorial ∧ ∀ s,
      integral_matrix_pair_condition (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.exists_factorial_polarization le_rfl K A e g F hb hg hK good
  unfold field_degree_bound_1
  generalize field_degree_bound_4 _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact polarization_factorial_exponent _ _ F.complex F.law χ E _ (by simp; omega) (hd.integral_condition_of_dvd hdvd) (hE.integral_condition_of_dvd hdvd)
    (arithmetic_scheme_condition_holds_3 K A e g F χ hχ E _ hE) fun s a ha => (number_field_matrix_spec K A A e g F F a ha).1 s

end

open Matrix Module NumberField Height

theorem frame_index_condition.exists_uniform_level_constants (s : frame_index_condition β n S) (t : ℕ) : uniformization_principle β n fun {_ _ _ g} F =>
    ∀ k M (X : SeparatingFormFamily g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.Isc_100 X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.finite_lattice_configuration M (uniformization_size_bound β n S t) ω ∧ ∀ b,
        X.AlgebraicTorsionValues M (uniformization_size_bound β n S t) (c • X.base_estimate_of_norm_transform b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
          σ (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x := by
  obtain ⟨h, q⟩ := And.intro (s.period_height_of_matrix_condition t) log_height_le_of_orbit_approximation
  simp only [uniformization_size_bound]
  generalize field_size_bound_1 β S t = H, height_error_term = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ transform_compatible d c
  obtain ⟨L', _, total_degree_le_twice, h_arg_1860, fix⟩ := F.uniformization_chart_degree_bound c (N := (16 * M) ^ 2) (D := D) (by
    positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans transform_compatible
  have h_loc_9582 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have exists_pow_fix_of_is_algebraic (m : polynomial_map_family_condition (faltings_bound A) → ℤ) :
      period_vector X.Ω (period_lattice_vector (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, period_vector]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : polynomial_map_family_condition (faltings_bound A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (exists_pow_fix_of_is_algebraic (Sum.elim l.1 l.2))⟩
  have exp (m : polynomial_map_family_condition (faltings_bound A) → ℤ) :
    k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← exists_pow_fix_of_is_algebraic, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.exp_parameter_spec X.Ω ⟨X.exi_130, N, hN, fun z o =>
    (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := approximate_translation_weight_bound K n
  obtain ⟨e', ε, _, _, Y, ρ, definable_vector_combination, eq', -, r⟩ :=
    dedekind_domain_field_condition_2.abelian_exponential_periods (A := dedekind_domain_field_condition_2.proper_model A) (g := faltings_bound A)
    (u := F.exp) rfl
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩ X.exi_130 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, scaled_ball_mean_le_integral⟩ :=
    faltings_bound_of_good_reduction (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left transform_compatible) h_loc_9582 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (definable_vector_combination.period_compatibility_of_lattice X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => definable_vector_combination.compatibility_of_fixes_torsion X.ne_zero r
  replace scaled_ball_mean_le_integral := nat_abs_le_pow_of_log_bound hK size scaled_ball_mean_le_integral
  replace eq := eq.trans eq'
  have dyadic_quadratic_valuation_bound := eq' ▸ Y.dyadic_quadratic_valuation_bound
  generalize 3 ^ (IdealMatrices.towerConst_1 D * _) = x₁, 3 ^ (IdealMatrices.towerConst_1 _ * _) = x₂,
    IdealMatrices.number_field_degree_bound _ = x₃ at b deg scaled_ball_mean_le_integral h_arg_1860
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.exi_130 (eq ▸ low.mono (by
    omega)) (theta_matrix_relation_refl _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := exists_bounded_orbit_generator z.i hL (scaled_ball_mean_le_integral.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ :=
    exists_bounded_orbit_generator (B := B) (e.comp (algebraMap L' rational_alg_closure)) (total_degree_le_twice.trans (by omega))
    (h_arg_1860.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := encard_automorphism_orbit_add_smul_le o₁ o₂
  obtain ⟨b₀, n₀⟩ :=
    Function.ne_iff.1 (theta_coefficient_ne_zero X.exi_130 (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) M₀)
  have val := fun a x => X.exists_theta_preimage_of_torsion M₀ d z eq b₀ a (x := x)
  refine ⟨(theta_coefficient M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀,
    ⟨(l₁.add ((arithmetic_complexity_bounds_refl s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by
      omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩,
      fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.is_algebraic_of_torsion M₀ d dyadic_quadratic_valuation_bound n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

end

section

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open NumberField Module Height in
theorem exists_bounded_hom_family : ∀ (n : ℕ) (K : faltings_data) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (faltings_field_data K →* G), S.card ≤ field_size_bound_3 n ∧ ∀ ρ : faltings_field_data K →* G,
      (∃ Z : Finset base_field, ∀ s : faltings_field_data K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w) (s : faltings_field_data K), n < E.p →
        padic_galois_compatibility E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold field_size_bound_3
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((hom_family_extension_degree_bound n * hom_family_extension_degree_bound n) ^ hom_family_extension_degree_bound n *
    2 ^ hom_family_extension_degree_bound n * hom_family_extension_degree_bound n ^ hom_family_extension_degree_bound n) (hom_family_extension_degree_bound n + 1))
  rw [← tuple_height_weight] at c
  let ι : base_field →+* ℂ := (IsAlgClosed.lift : base_field →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : faltings_field_data K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : faltings_field_data K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right
      (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := eventual_tagged_matrix_preservation hK hG h u
  have mem (s : faltings_field_data K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ :=
      exists_bounded_integer_relation_1 (ι.comp (s.1.toRingHom.comp (algebraMap L base_field))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : faltings_field_data K,
    ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : faltings_field_data K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_le_817⟩ := q' s
  rw [z₂, h_le_817, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι
    (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem frame_index_condition.exists_finite_polarization_matrices (s : frame_index_condition β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ × Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ),
      (∀ g, (R g).card ≤ extension_degree_sum_bound β S k) ∧ uniformization_principle β n fun {_ _ _ g} F =>
        ∀ E, IsPolarizationOfExponent F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧
          matrix_correspondence F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.period_height_of_matrix_condition k) log_height_le_of_orbit_approximation
  obtain ⟨M, e, M₀, h_loc_9582, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * differential_dimension_bound g = M g) ∧ (∀ g, M g ≠ 0) ∧
    (∀ g, 8 ∣ M g) ∧
      ∀ g, differential_dimension_bound g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold differential_dimension_bound; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    number_field_degree_bound_5 (β + M g + k.factorial) + field_size_bound_1 β S k + (g + g + 1 + M g) = Y g :=
      ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, number_field_matrix_bound g (M g) (3 ^ (height_error_term (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g)
    ≤
      extension_degree_sum_bound β S k := fun g o => by
    simp only [extension_degree_sum_bound, e, y]
    exact Finset.single_le_sum (f := fun g => number_field_matrix_bound g (M g) (3 ^ (height_error_term (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize extension_degree_sum_bound β S k = B, field_size_bound_1 β S k = G, height_error_term = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    uniform_algebraic_period_height_bound (M₀ g) (h_loc_9582 g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => exists_bounded_cover_list (R g ×ˢ Finset.univ)
    fun x y t => period_residue_condition.plane_interpolation_bound (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, eve_101, f⟩ := exists_nonsingular_period_approximation F.flat_graded_frame hE.alternating hE.positive
  obtain ⟨E', hle_121⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, hle_121]
  have cast (m : polynomial_map_family_condition _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ period_matrix_1 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← eve_101, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : lattice_matrix_condition F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩,
        ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, matrix_mul_scalar_comm k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((period_matrix_1 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.exp_parameter_spec Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ :=
    cover.exists_common_field_of_definition k₀ (M₀ (faltings_bound A)) (h_loc_9582 _) hb hg good F.exp_parameter_spec
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_le_of_log_height_le_1 ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero
      (M₀ _) deg z.exi_130
      (small.mono (y _ ▸ le_add_right le_add_self)) (theta_matrix_relation_refl _)).trans
        (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (period_matrix_compatibility_2 d (eve_101 ▸ F.flat_graded_frame) f i t u)

theorem frame_index_condition.fiber_count_rigidity (s : frame_index_condition β n S) :
    ∀ g ≤ β, uniform_field_bound g (min β n) n (field_size_bound β n S) := by
  classical
  unfold field_size_bound
  intro g hg K _ A hd hD hA good
  obtain ⟨h_loc_17078, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := residue_matrix_bound_1 K
  let e : base_field →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := base_field) (M := ℂ)).toRingHom
  have F : ∀ i, Com_100 (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.exists_finite_polarization_matrices (field_degree_bound_1 β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ :=
    exists_bounded_hom_family (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by
        omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.polarization_single_add_sub K (A i) e g (F i) h_loc_17078 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha coefficient_linear_map_3 h_le_267 using fun i => p K (A i) e g (F i) h_loc_17078 hg ⟨hd,
    hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, exists_bounded_power_expansion (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z int_109 s hs => power_expansion_eq_one (hb i) (int_109 s hs))
    fun w E s hp hs => power_expansion_eq_one (hb i) (Com_100.padic_action_reduction (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3)
        ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, eva_108, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, exists_bounded_power_expansion (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul
      (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, h_loc_16547⟩ := Prod.mk.inj heq
  have lin : matrix_correspondence (F i).complex (F i').complex (b i' * a i) :=
    matrix_correspondence.mul (matrix_correspondence.exi_104 (coefficient_linear_map_3 i') (hb i')) (hxx ▸ coefficient_linear_map_3 i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← h_le_267 i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, h_le_267 i]
  obtain ⟨conj, iso⟩ := number_field_matrix_spec K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', h_loc_24047, cf'⟩ := conj s
    rwa [integral_matrix_pair_comp (hE i) (Nat.factorial_ne_zero _) inv lin h_loc_24047 keep ((Group.isUnit s).map
      (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (reduction_intertwines_product (hb i) (hb i') h_loc_16547 s)] at cf'
  exact ⟨i, i', eva_108, u, φ, hφ⟩

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

end

section

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open NumberField Module

theorem frame_index_condition.exists_uniform_eval_bound {β n S : ℕ} (s : frame_index_condition β n S) : Bounded_1 β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : base_field →+* ℂ := (IsAlgClosed.lift : base_field →ₐ[ℚ] ℂ)
  have key (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (hd : finrank ℚ K ≤ min β n)
    (scaled_ball_mean_le_integral : (discr K).natAbs ≤ n)
      (good : abelian_variety_bound β n A) (F : Com_100 A e (faltings_bound A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (residue_matrix_bound_1 K).1
    have ⟨_, hE, inv⟩ := s.polarization_single_add_sub K A e _ F d₁ good.1 ⟨d₃, scaled_ball_mean_le_integral⟩ good.2 χ hχ
    show ∃ X, F.Isc_100 X ∧
      _ from (F.uniform_bound_on_compact_flats hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.exists_uniform_level_constants (field_count_bound β (field_degree_bound_1 β S).factorial) K A e _ F d₁ good.1 ⟨d₃,
        scaled_ball_mean_le_integral⟩ good.2 _
        (field_count_bound (faltings_bound A) (field_degree_bound_1 β S).factorial) X (by
          unfold field_count_bound polynomial_level_bound; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (by
          positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.polarization_single_add_sub, fun K _ A hd scaled_ball_mean_le_integral good => ?_, fun K _ A hn hd scaled_ball_mean_le_integral good => ?_, s.fiber_count_rigidity⟩
  all_goals
    obtain ⟨F⟩ := ((residue_matrix_bound_1 K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd scaled_ball_mean_le_integral good F
  · unfold field_degree_bound_2
    exact cover.period_bound_of_frames residue_matrix_bound_1 number_field_matrix_spec good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ :=
      exists_bounded_abelian_variety_data residue_matrix_bound_1 number_field_matrix_spec number_field_extension_condition_holds_15 submodule_group_property cover good.1 hn
      (le_min_iff.1 hd).2 ((number_field_prime_condition_holds_1 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans scaled_ball_mean_le_integral)) ⟨le_rfl,
          good.2⟩ c₀ h low rfl rfl
    simp only [field_degree_bound_3]
    exact ⟨m, C, p, q, u⟩

theorem nine_dvd_degree_bound_factorial (b S : ℕ) : 9 ∣ (field_degree_bound_1 b S).factorial := by
  unfold field_degree_bound_1 field_degree_bound factorial_field_degree_bound
  generalize field_degree_bound_4 _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem bounded_field_complexity_of_integrality_bound : number_field_integrality_condition_11 := fun e _ h _ _ _ p =>
  (matrix_condition_of_level_bound (polynomial_growth_of_scale h) (dimension_dvd_scale e) p).exists_uniform_eval_bound

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

end
