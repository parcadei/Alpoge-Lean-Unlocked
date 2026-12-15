import P.MemMatrixLatticeIff_M96372
import P.ThetaCoefficientNeZero_M18722
import P.SubgroupBoundCondition_M03834
import P.PresentationSupportRestriction_M14432
import P.ApproximateTranslationWeightBound_M74813
import P.ThetaBoundSq_M22267

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open Matrix NumberField Module

theorem theta_matrix_relation_refl {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : period_matrix_relation_1 Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
    ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

theorem period_matrix_height_condition.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : period_matrix_height_condition H Ω) (le : H ≤ H') :
    period_matrix_height_condition H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open Matrix Module NumberField

theorem bounded_extension_estimate {K L : padic_galois_group} [NumberField K] [NumberField L] {e ε g D n}
    (Y : AlgebraicThetaData K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : number_field_extension_data_1 L, quotient_action_bound Y.Φ (exists_algebraically_closed_lift le γ) 32) (hL : finrank ℚ L ≤ n ∧
      (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (derivation_of_leibniz_1 : ∀ (w : Place_1 L) (E : PadicClosureEmbedding w) (γ : number_field_extension_data_1 L), n < E.p →
      is_frobenius_lift_1 E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      quotient_action_bound Y.Φ (exists_algebraically_closed_lift le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) →
        Prop} (hP : subgroup_bound_condition D n P) :
    ∃ Λ, P Λ ∧ lattice_relation Λ (period_subgroup_locus Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ :=
    dedekind_domain_field_condition_2.exists_theta_parametrization (Φ := Y.Φ.comp (exists_algebraically_closed_lift le)) Y.dyadic_quadratic_valuation_bound fun γ a _ o => by
    obtain ⟨c, q⟩ := operator_compatibility.exists_scalar_galois_residue_weight Y (fix γ) o
    obtain ⟨s, -, hs⟩ := dedekind_domain_field_condition_2.theta_term_eq_smul_residue_vector Y.dyadic_quadratic_valuation_bound a
    refine ⟨c, fun c0 =>
      (dedekind_domain_field_condition_2.nonvanishing_lift_of_theta_realization Y.dyadic_quadratic_valuation_bound).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b =>
        ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : variety_complexity B = g :=
    (b₁.variety_complexity_eq_finrank (dedekind_domain_field_condition_2.nonvanishing_lift_of_theta_realization Y.dyadic_quadratic_valuation_bound)).trans (by simp)
  obtain ⟨a⟩ := nonempty_local_expansion_coordinates L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L rational_alg_closure))
  obtain ⟨T, hT⟩ := b₁.exists_linear_equiv_of_abelian_exp (dedekind_domain_field_condition_2.nonvanishing_lift_of_theta_realization Y.dyadic_quadratic_valuation_bound) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F,
    h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : PadicClosureEmbedding w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.prime_condition_iff_dvd _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p :=
      (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.prime_condition_iff_dvd _).1 ((PadicClosureEmbedding.prime_condition_iff_dvd ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ :=
      b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _),
      y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (derivation_of_leibniz_1 w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by
    simp [fromCols_mulVec, period_vector]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, period_vector]; rfl) o⟩⟩

theorem exists_arithmetic_period_data (b n : ℕ) : subgroup_bound_condition b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ,
    period_subgroup_matrix_condition Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c →
      ∃ (L : padic_galois_group) (_ : NumberField L) (z : AlgebraicPeriodData (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ IdealMatrices.number_field_degree_bound c ∧
        Real.log |(discr L : ℝ)| ≤ (IdealMatrices.towerConst_1 (IdealMatrices.number_field_degree_bound c) *
          (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, subgroup_bound_condition (matrix_size_bound_4 b) (counting_tower_bound b n) P →
      ∃ Λ', P Λ' ∧ lattice_relation Λ' (period_subgroup_locus (fourfold_period_matrix Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : rational_alg_closure →+* ℂ, e.comp (algebraMap K rational_alg_closure) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K rational_alg_closure := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : rational_alg_closure →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨_, _, X, π, k⟩ :=
    dedekind_domain_field_condition_2.exists_torsion_uniformization (g := faltings_bound A) (dedekind_domain_field_condition_2.proper_model A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_817, h_le_1374, h_le_1766⟩ :=
    dedekind_domain_field_condition_2.exists_compatible_period_matrix (n := Fin (8 * faltings_bound A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ :=
    dedekind_domain_field_condition_2.inverse_parameter_map_lattice_compatibility k z.sg z₂ z₃ h_le_1374 h_le_817 h_le_1766 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker :=
    (topological_submodule_condition K (dedekind_domain_field_condition_2.proper_model A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have lie_102 : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have exists_representatives_preserving_relations : Q * N = 1 := mul_eq_one_mod_lattice (Λ := u.ker) lie_102 fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, exists_representatives_preserving_relations, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ h_loc_9582 hc hM => ?_, fun P hP =>
      ?_⟩
  · obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
    obtain ⟨L, _, y, e, deg, scaled_ball_mean_le_integral⟩ :=
      faltings_bound_of_good_reduction (hb.trans hc) (hA.trans hc) M₀ hM h_loc_9582
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by
        omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, scaled_ball_mean_le_integral.trans (discriminant_factorial_bounds hK size).2⟩
  obtain ⟨φ', z', affine_lie_morphism_of_torsion_fixed⟩ := exists_period_isogeny_map z
  have bounded_field_representation_one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, complex_phase, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, log_106, h_loc_20612⟩ := IdealMatrices.exi_133 (K := K) (by norm_num) bounded_field_representation_one
  have h_loc_9582 : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := finite_nsmul_kernel arithmetic_geometry_principle_1
    (dedekind_domain_field_condition_2.proper_model A) h_loc_9582
  obtain ⟨K₂, _, le₂, logarithmic_constant_1, h_loc_16716⟩ := IdealMatrices.torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (number_field_extension_data_1 K) (weierstrass_representation_space (dedekind_domain_field_condition_2.proper_model A))).comp
      (exists_algebraically_closed_lift le₁)) fin
    ((arithmetic_geometry_principle_1 _ (dedekind_domain_field_condition_2.proper_model A) _ h_loc_9582).2.le.trans
      (Nat.pow_le_pow_right h_loc_9582.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((exists_finite_fixing_set fin).imp fun S k γ => k (exists_algebraically_closed_lift le₁ γ))
  obtain ⟨Y, h_mem_2487, hY⟩ := exists_prime_of_period_matrix_compatibility z' (le₁.trans le₂) fun γ =>
    affine_lie_morphism_of_torsion_fixed _ (z₁ _ ⟨(h_loc_16716 (exists_algebraically_closed_lift le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, h_loc_13081, h_arg_14606, h_le_2282⟩ :=
    IdealMatrices.torsion_action_of_finite_stabilizer Y.Φ (lattice_torsion_card_le h32).1
    ((lattice_torsion_card_le h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.measure_estimate_of_continuous_graph.cont _ h32)
  have deg : finrank ℚ L ≤ matrix_size_bound_4 b := (h_arg_14606.trans (Nat.mul_le_mul_left _ (logarithmic_constant_1.trans
    (Nat.mul_le_mul_left _ (log_106.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have exi_138 : 32 * b + 2 ≤ matrix_size_bound_4 b := le_add_self
  have exists_intertwining_endomorphism {w : Place_1 K} (E : PadicClosureEmbedding w) (lt : n < E.p) {γ : number_field_extension_data_1 K}
    (h : is_frobenius_lift_1 E.e 1 γ.1) (a : ℕ) (R : weierstrass_representation_space (dedekind_domain_field_condition_2.proper_model A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R :=
        good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.prime_condition_iff_dvd _).1 d))
  obtain ⟨S, s₁, s₂⟩ := approximate_translation_weight_bound K n
  have scaled_ball_mean_le_integral := log_discriminant_tower_bound deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : PadicClosureEmbedding w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j :=
      fun c => hf ((E.prime_condition_iff_dvd _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := h_loc_20612 γ (galois_fixes_root_of_unity E (fun d =>
      odd 4 (Int.natCast_dvd_natCast.1 ((E.prime_condition_iff_dvd _).1 d))) h bounded_field_representation_one)
    have h₂ := (h_loc_16716 ⟨γ.1, h₁⟩).2 fun R => exists_intertwining_endomorphism E (s₁ w hw F) h _ R (odd 3)
    exact (h_le_2282 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (exists_intertwining_endomorphism E (s₁ w hw F) h) _ (odd 5))
  exact h_mem_2487 ▸ bounded_extension_estimate Y h_loc_13081 (fun γ => (h_le_2282 (exists_algebraically_closed_lift h_loc_13081 γ)).1 γ.2)
    ⟨le_add_right (le_add_right deg),
    le_add_left (nat_abs_le_pow_of_log_bound hK s₂ scaled_ball_mean_le_integral)⟩ (le_trans (by omega) exi_138) deg (fun w E γ lt h =>
      hY (exists_algebraically_closed_lift h_loc_13081 γ) _ E.prime.out
        (exists_intertwining_endomorphism (w := Place_1.height_one_prime (E.e.comp (algebraMap K rational_alg_closure))) ⟨E.p, E.e, fun _ =>
        Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module

theorem period_locus_iff_mem_lattice {a n b M : ℕ} (hM : M ≠ 0) (h_loc_9582 : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    subgroup_bound_condition a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g →
      ℂ)),
      is_period_matrix W → (∀ z, z ∈ period_subgroup_locus W ↔ T z ∈ Λ) →
        ∃ (L : padic_galois_group) (_ : NumberField L) (z : AlgebraicPeriodData g M L), z.Ω = W ∧
        finrank ℚ L ≤ IdealMatrices.number_field_degree_bound b ∧
          Real.log |(discr L : ℝ)| ≤ (IdealMatrices.towerConst_1 (IdealMatrices.number_field_degree_bound b) *
            (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW exists_kernel_vector_or_bounded_multiplier
  obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ :=
    dedekind_domain_field_condition_2.abelian_exponential_periods (A := dedekind_domain_field_condition_2.proper_model A) (g := faltings_bound A)
    (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((exists_kernel_vector_or_bounded_multiplier z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (exists_kernel_vector_or_bounded_multiplier _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, scaled_ball_mean_le_integral⟩ :=
    faltings_bound_of_good_reduction (ha.trans hn) (hA.trans hn) hM hb h_loc_9582
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (k.period_compatibility_of_lattice one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.compatibility_of_fixes_torsion one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, scaled_ball_mean_le_integral.trans (discriminant_factorial_bounds hK size).2⟩

theorem period_log_height_discriminant_bound.num_100 {g M c D Y : ℕ} {C : ℕ → ℕ} (h : period_log_height_discriminant_bound g M C) {L : padic_galois_group}
    [NumberField L]
    (z : AlgebraicPeriodData g M L) (hc : C (finrank ℚ L) ≤ c) (scaled_ball_mean_le_integral : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

end NumberFieldEmbeddings_1

end
