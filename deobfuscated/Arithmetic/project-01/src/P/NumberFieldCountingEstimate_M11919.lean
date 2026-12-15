import P.PeriodMatrixRelation_M51755
import P.BaseChangeDegreeDiscriminantBound_M29779
import P.MemPeriodLocusIff_M69945
import P.ExistsJointModularModel_M42683
import P.ComputableOfSmallIntegerFactorization_M85304
import P.WittLevelEvaluation_M98207

namespace NumberFieldEmbeddings_1

theorem period_matrix_height_condition.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : period_matrix_height_condition H Ω) (le : H ≤ H') : period_matrix_height_condition H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open IdealMatrices int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap NumberField

theorem bounded_extension_estimate {K L : Equ_100} [NumberField K] [NumberField L] {e ε g D n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : compatible_group_actions L, group_condition_of_coprime Y.Φ (int_106.exists_residue_specialization le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (derivation_of_leibniz_1 : ∀ (w : Pad_200 L) (E : TaggedMatrixPreservation w) (γ : compatible_group_actions L), n < E.p → padic_automorphism_condition E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      group_condition_of_coprime Y.Φ (int_106.exists_residue_specialization le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : subgroup_bound_condition D n P) :
    ∃ Λ, P Λ ∧ lattice_relation Λ (period_subgroup_locus Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := MatrixParameterBounds.exists_equivariant_frame_lift (Φ := Y.Φ.comp (int_106.exists_residue_specialization le)) Y.dyadic_quadratic_valuation_bound fun γ a _ o => by
    obtain ⟨c, q⟩ := ControlledFiberMap.embedding_substitution_identity Y (fix γ) o
    obtain ⟨s, -, hs⟩ := MatrixParameterBounds.weierstrass_root_parameters_eq_ex_mul_theta_value Y.dyadic_quadratic_valuation_bound a
    refine ⟨c, fun c0 => (MatrixParameterBounds.tor Y.dyadic_quadratic_valuation_bound).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : PairedCoreHypotheses.dim B = g := (b₁.dim (MatrixParameterBounds.tor Y.dyadic_quadratic_valuation_bound)).trans (by simp)
  obtain ⟨a⟩ := dedekind_field_geometry L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L Alg_100))
  obtain ⟨T, hT⟩ := b₁.exp (MatrixParameterBounds.tor Y.dyadic_quadratic_valuation_bound) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : TaggedMatrixPreservation w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.sub_is_relative_derivation_iff _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.sub_is_relative_derivation_iff _).1 ((TaggedMatrixPreservation.sub_is_relative_derivation_iff ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (derivation_of_leibniz_1 w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, ComplexArithmetic.K.eve_101]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, ComplexArithmetic.K.eve_101]; rfl) o⟩⟩

def counting_tower_bound (b n : ℕ) : ℕ := matrix_size_bound_4 b + n + 3 ^ (towerConst_1 (matrix_size_bound_4 b) * (n * n.factorial + n + 1))

theorem exists_arithmetic_period_data (b n : ℕ) : subgroup_bound_condition b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, period_subgroup_matrix_condition Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c → ∃ (L : Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ number_field_degree_bound c ∧
        Real.log |(discr L : ℝ)| ≤ (towerConst_1 (number_field_degree_bound c) * (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, subgroup_bound_condition (matrix_size_bound_4 b) (counting_tower_bound b n) P →
      ∃ Λ', P Λ' ∧ lattice_relation Λ' (period_subgroup_locus (fourfold_period_matrix Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : Alg_100 →+* ℂ, e.comp (algebraMap K Alg_100) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K Alg_100 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : Alg_100 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨_, _, X, π, k⟩ := torsion_uniformization (g := Eff_100.dim A) (commuting_span_involution_bound A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_817, h_le_1374, h_le_1766⟩ := exists_upper_triangular_factor (n := Fin (8 * Eff_100.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := torsion_orbit_compatibility k z.sg z₂ z₃ h_le_1374 h_le_817 h_le_1766 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (submodule_topology_property K (commuting_span_involution_bound A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have lie_102 : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have exists_representatives_preserving_relations : Q * N = 1 := mul_eq_one_mod_lattice (Λ := u.ker) lie_102 fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, exists_representatives_preserving_relations, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ h_loc_9582 hc hM => ?_, fun P hP => ?_⟩
  · obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
    obtain ⟨L, _, y, e, deg, scaled_ball_mean_le_integral⟩ := frobenius_lift_bound (hb.trans hc) (hA.trans hc) M₀ hM h_loc_9582
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, scaled_ball_mean_le_integral.trans (discriminant_factorial_bounds hK size).2⟩
  obtain ⟨φ', z', affine_lie_morphism_of_torsion_fixed⟩ := exists_period_isogeny_map z
  have bounded_field_representation_one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, log_106, h_loc_20612⟩ := exi_133 (K := K) (by norm_num) bounded_field_representation_one
  have h_loc_9582 : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector (commuting_span_involution_bound A) h_loc_9582
  obtain ⟨K₂, _, le₂, logarithmic_constant_1, h_loc_16716⟩ := torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A))).comp (int_106.exists_residue_specialization le₁)) fin
    ((is_dependent_over_set.encard_ge_of_short_vector _ (commuting_span_involution_bound A) _ h_loc_9582).2.le.trans (Nat.pow_le_pow_right h_loc_9582.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((indexed_polynomial_row.exists_finite_fixing_set_of_finite fin).imp fun S k γ => k (int_106.exists_residue_specialization le₁ γ))
  obtain ⟨Y, h_mem_2487, hY⟩ := exists_local_uniform_crt z' (le₁.trans le₂) fun γ =>
    affine_lie_morphism_of_torsion_fixed _ (z₁ _ ⟨(h_loc_16716 (int_106.exists_residue_specialization le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, h_loc_13081, h_arg_14606, h_le_2282⟩ := torsion_action_of_finite_stabilizer Y.Φ (torsion_ncard_le h32).1 ((torsion_ncard_le h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.measure_estimate_of_continuous_graph.cont _ h32)
  have deg : finrank ℚ L ≤ matrix_size_bound_4 b := (h_arg_14606.trans (Nat.mul_le_mul_left _ (logarithmic_constant_1.trans
    (Nat.mul_le_mul_left _ (log_106.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have exi_138 : 32 * b + 2 ≤ matrix_size_bound_4 b := le_add_self
  have exists_intertwining_endomorphism {w : Pad_200 K} (E : TaggedMatrixPreservation w) (lt : n < E.p) {γ : compatible_group_actions K} (h : padic_automorphism_condition E.e 1 γ.1) (a : ℕ) (R : PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.sub_is_relative_derivation_iff _).1 d))
  obtain ⟨S, s₁, s₂⟩ := approximate_translation_weight_bound K n
  have scaled_ball_mean_le_integral := log_discriminant_tower_le deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : TaggedMatrixPreservation w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.sub_is_relative_derivation_iff _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := h_loc_20612 γ (double_block_equiv.fixes_root_of_unity E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.sub_is_relative_derivation_iff _).1 d))) h bounded_field_representation_one)
    have h₂ := (h_loc_16716 ⟨γ.1, h₁⟩).2 fun R => exists_intertwining_endomorphism E (s₁ w hw F) h _ R (odd 3)
    exact (h_le_2282 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (exists_intertwining_endomorphism E (s₁ w hw F) h) _ (odd 5))
  exact h_mem_2487 ▸ bounded_extension_estimate Y h_loc_13081 (fun γ => (h_le_2282 (int_106.exists_residue_specialization h_loc_13081 γ)).1 γ.2) ⟨le_add_right (le_add_right deg),
    le_add_left (nat_abs_le_pow_of_log_bound hK s₂ scaled_ball_mean_le_integral)⟩ (le_trans (by omega) exi_138) deg (fun w E γ lt h =>
      hY (int_106.exists_residue_specialization h_loc_13081 γ) _ E.prime.out (exists_intertwining_endomorphism (w := Int_102.pol_102 (E.e.comp (algebraMap K Alg_100))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module IdealMatrices int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

theorem period_locus_iff_mem_lattice {a n b M : ℕ} (hM : M ≠ 0) (h_loc_9582 : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    subgroup_bound_condition a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      ComplexArithmetic.K.Adj_101 W → (∀ z, z ∈ period_subgroup_locus W ↔ T z ∈ Λ) → ∃ (L : Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData g M L), z.Ω = W ∧
        finrank ℚ L ≤ number_field_degree_bound b ∧
          Real.log |(discr L : ℝ)| ≤ (towerConst_1 (number_field_degree_bound b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW exists_kernel_vector_or_bounded_multiplier
  obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((exists_kernel_vector_or_bounded_multiplier z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (exists_kernel_vector_or_bounded_multiplier _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, scaled_ball_mean_le_integral⟩ := frobenius_lift_bound (ha.trans hn) (hA.trans hn) hM hb h_loc_9582
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.bounded_doubled_coordinates one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.affine_lie_morphism_of_torsion_fixed one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, scaled_ball_mean_le_integral.trans (discriminant_factorial_bounds hK size).2⟩

theorem period_log_height_discriminant_bound.num_100 {g M c D Y : ℕ} {C : ℕ → ℕ} (h : period_log_height_discriminant_bound g M C) {L : Equ_100} [NumberField L]
    (z : AlgebraicPeriodData g M L) (hc : C (finrank ℚ L) ≤ c) (scaled_ball_mean_le_integral : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

theorem exists_period_matrix_height_bound {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : polynomial_growth_bounds_compatible M C) (level : ∀ g, differential_dimension_bound g ∣ M g) (b : ℕ) :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, subgroup_bound_condition b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
      period_subgroup_matrix_condition Λ Ω ∧ period_matrix_height_condition (H n) Ω ∧ FlatGradedFrame (period_matrix_1 Ω) j ∧ integral_matrix_compatibility_1 j (-J _ ℤ) (H n) := by
  obtain ⟨S, hS, s⟩ := witt_level_evaluation
  obtain ⟨m, hm⟩ := ((Set.finite_Iic (32 * b)).image M).bddAbove
  generalize hD : number_field_degree_bound (matrix_size_bound_4 b + m) = D
  obtain ⟨c, hc⟩ := (((Set.finite_Iic (32 * b)).prod (Set.finite_Iic D)).image fun x => C x.1 x.2).bddAbove
  obtain ⟨e, he⟩ := ((Set.finite_Iic (32 * b)).image fun g => M g ^ g * M g ^ g * (M g ^ g * M g ^ g)).bddAbove
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, int_106.val_166.computable_list_sum_3 (int_106.val_166.map computable_integer_tuple_list (int_106.val_166.tuple_height .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      towerConst_1 D * (counting_tower_bound b n * (counting_tower_bound b n).factorial + counting_tower_bound b n + 1) := by
    have : Computable (counting_tower_bound b) := by
      unfold counting_tower_bound
      generalize towerConst_1 _ = τ
      generalize matrix_size_bound_4 b = d
      fun_prop
    generalize towerConst_1 D = τ, counting_tower_bound b = P at this ⊢
    exact ⟨fun n => τ * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c * (1 + Y n) + D)) + 1) ^ e + 16 * b) + 3 ^ (c * (1 + Y n) + D), by fun_prop,
    fun n K _ A σ U t u hb hA hK good x => ?_⟩
  have g₁ : 8 * Eff_100.dim A ≤ 32 * b := by omega
  have g₄ : 8 * Eff_100.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := exists_arithmetic_period_data b n K A σ U t u hb hA hK good x
  obtain ⟨j, eve_101, pr⟩ := exists_flat_frame_of_orbit_approximation factor.1
  refine ⟨Ω, j, factor, ?_, eve_101, ?_⟩
  · obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * Eff_100.dim A)
    obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ := own _ (matrix_size_bound_4 b + m) M₀ h_loc_9582
      (le_add_right (le_add_left (by omega))) (le_add_left (hm ⟨_, g₁, rfl⟩))
    rw [hD] at deg scaled_ball_mean_le_integral
    have le : n ≤ counting_tower_bound b n := le_add_right le_add_self
    exact (z.period_height_le_of_log_height M₀ h_loc_9582 (le_add_left deg) (θ.num_100 z (hc ⟨(_, _), ⟨g₁, deg⟩, rfl⟩)
      (scaled_ball_mean_le_integral.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * Eff_100.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (period_locus_iff_mem_lattice (b := matrix_size_bound_4 b + m) M₀ h_loc_9582 le_self_add
    (le_add_left (hm ⟨_, g₄, rfl⟩)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (eve_101.exists_joint_modular_model.exists_bounded_degree_period_data
    (H := 3 ^ (c * (1 + Y n) + D)) M₀ h_loc_9582 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, exists_kernel_vector_or_bounded_multiplier⟩ => ?_)).mono le_self_add
  · rw [number_field_matrix_bound, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he ⟨_, g₄, rfl⟩))
  obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [exists_kernel_vector_or_bounded_multiplier, ← mem_period_locus_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg scaled_ball_mean_le_integral
  rw [← y] at scaled_ball_mean_le_integral
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_of_log_height_le_1 (θ.num_100 z (hc ⟨(_, _), ⟨g₄, deg⟩, rfl⟩) scaled_ball_mean_le_integral)⟩

theorem computable_list_bound_of_level (f : number_field_matrix_condition_53) (q : period_matrix_arithmetic_condition) {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : polynomial_growth_bounds_compatible M C)
    (level : ∀ g, differential_dimension_bound g ∣ M g) : finite_height_condition_1 := fun b => by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := exists_period_matrix_height_bound h level b
  have := computable_number_field_degree_bound
  obtain ⟨k, hk, e⟩ : ∃ k : ℕ → ℕ, Computable k ∧ ∀ n, F (S n + 16 * b) = k n := ⟨_, by fun_prop, fun _ => rfl⟩
  have hH : Computable fun n => Q (number_field_degree_bound_5 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) + k n := by
    fun_prop
  refine ⟨_, _, hH, computable_integer_tuple_list.comp hH, fun n K _ A σ U t u hb hA hK good x => ?_⟩
  obtain ⟨W, j, factor, low, eve_101, span⟩ := s n K A σ U t u hb hA hK good x
  obtain ⟨Ω, N, h_mem_2487, hN, ker, exp, inside⟩ := f _ _ (S n + 16 * b) _ W j (by omega) factor eve_101 (span.mono le_self_add)
  rw [e] at exp inside
  have k₀ := (k n).factorial_ne_zero
  obtain ⟨T, out, -⟩ := approximate_translation_weight_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := frobenius_lift_bound (n := b + 8 + (k n).factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.bounded_doubled_coordinates k₀ r)
    (by omega) k₀ le_add_self fun _ => B.affine_lie_morphism_of_torsion_fixed k₀ r
  have low := (eq ▸ q _ _ _ (number_field_degree_bound_5 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) L z W
    (le_add_left (by omega)) k₀ (le_add_right (le_add_right (le_add_right deg))) factor.1
    (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside) : period_matrix_height_condition _ X.Ω).mono (le_self_add (b := k n))
  refine ⟨_, N, h_mem_2487, hN, ker, fun v wed_100 => ?_, low, low.presentation_polynomials⟩
  obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (k n)
    (Q (number_field_degree_bound_5 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial))))
  rw [ha, mul_nsmul]
  exact nsmul_mem (exp v wed_100) a

end NumberFieldEmbeddings_1
