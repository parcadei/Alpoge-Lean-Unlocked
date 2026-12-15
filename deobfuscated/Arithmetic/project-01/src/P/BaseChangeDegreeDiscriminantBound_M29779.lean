import P.FourfoldPeriodMatrix_M02511
import P.PresentationSupportRestriction_M27224
import P.ApproximateTranslationWeightBound_M48846
import P.ExistsUpperTriangularFactor_M27885
import P.FrobeniusLiftBound_M01129
import P.EmbeddingSubstitutionIdentity_M01202

namespace NumberFieldEmbeddings_1

open IdealMatrices int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap NumberField

theorem exists_period_isogeny_map {K M : Equ_100} [NumberField K] [NumberField M] {A : Abe_100 K} {e ε g l h}
    {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : PeriodIsogenyData X π W φ l) : ∃ ψ : Fin 4 × Fin 8 → _, PeriodIsogenyData X π (fourfold_period_matrix W) ψ l ∧ ∀ γ, AffineLieMorphism ε π φ γ → AffineLieMorphism ε π ψ γ := by
  let q := four_block_equiv_1 h
  have rr : ∀ a, aeval_eq_zero_iff_of_prime_relation q.symm (aeval_eq_zero_iff_of_prime_relation q a) = a := index_equiv_apply_symm q.symm
  have l₁ : period_matrix_compatibility (fourfold_period_matrix W) (blockDiagonal' fun _ : Fin 4 => W) (aeval_eq_zero_iff_of_prime_relation q.symm) := by
    simpa [fourfold_period_matrix, q] using period_compatibility_reindex q.symm (fourfold_period_matrix W)
  have mem : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, ∀ k, proj_comp_smul_add k (aeval_eq_zero_iff_of_prime_relation q.symm a) ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := fun a o => nondegenerate_projection.1 (map_mem_integral_lattice q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ proj_comp_smul_add x.1 ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm, ⟨z.definable_vector_combination, orbit_approximation_submatrix q (adjoint_approximation_block_diagonal fun _ => z.sg), ⟨fun x => matrix_compatibility_comp
    (matrix_compatibility_comp l₁ (block_diagonal_projection_compatible x.1)) (z.iso.lin x.2), fun a b => ?_, z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ => ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← auxiliary_substitution_eq q.symm a b, pairing_eq_sum_projections]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.exists_theta_mem_mul_with_smul_identity fun i => x (k, i)
    exact ⟨aeval_eq_zero_iff_of_prime_relation q (flat_bound_of_surjective_tests a), fun y => (congrArg (fun b => φ y.2 (proj_comp_smul_add y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [index_equiv_apply_symm] using map_mem_integral_lattice q (nondegenerate_projection.2 fun k => z.low (proj_comp_smul_add k (aeval_eq_zero_iff_of_prime_relation q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, finite_index_system_data⟩ := k N U d u
  refine ⟨aeval_eq_zero_iff_of_prime_relation q ∘ₗ sigma_linear_map (fun _ => U') ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm, fun x a => ?_, fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, projection_sigma_linear_map, u₁]
  · have := map_mem_integral_lattice q ((nondegenerate_projection (a := sigma_linear_map (fun _ => U') (aeval_eq_zero_iff_of_prime_relation q.symm a) - aeval_eq_zero_iff_of_prime_relation q.symm a)).2 fun k => by
      rw [map_sub, projection_sigma_linear_map]
      exact finite_index_system_data _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, index_equiv_apply_symm] at this

theorem nat_abs_le_pow_of_log_bound {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧ a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) : b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

theorem base_change_degree_discriminant_bound {K L : Equ_100} [NumberField K] [NumberField L] {e ε g n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : compatible_group_actions L, group_condition_of_coprime Y.Φ (int_106.exists_residue_specialization le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ n)
    (derivation_of_leibniz_1 : ∀ (w : Pad_200 L) (E : TaggedMatrixPreservation w) (γ : compatible_group_actions L), n < E.p → padic_automorphism_condition E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      group_condition_of_coprime Y.Φ (int_106.exists_residue_specialization le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : abelian_model_condition n P) :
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
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hL hg (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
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

def matrix_size_bound_4 (n : ℕ) : ℕ := (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

theorem matrix_computability_condition_1 : computable_matrix_condition_1 := by
  have hc : Computable matrix_size_bound_4 := by
    unfold matrix_size_bound_4
    fun_prop
  have ht := computable_tower_constant
  refine ⟨fun n => matrix_size_bound_4 n + 3 ^ (towerConst_1 (matrix_size_bound_4 n) * (n * n.factorial + n + 1)), by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  beta_reduce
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
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun P hP => ?_⟩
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
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * n) by omega))) (Y.measure_estimate_of_continuous_graph.cont _ h32)
  have deg : finrank ℚ L ≤ matrix_size_bound_4 n := (h_arg_14606.trans (Nat.mul_le_mul_left _ (logarithmic_constant_1.trans
    (Nat.mul_le_mul_left _ (log_106.trans (Nat.mul_le_mul_right _ hK.1)))))).trans le_self_add
  have exi_138 : 32 * n + 2 ≤ matrix_size_bound_4 n := le_add_self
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
  exact h_mem_2487 ▸ base_change_degree_discriminant_bound Y h_loc_13081 (fun γ => (h_le_2282 (int_106.exists_residue_specialization h_loc_13081 γ)).1 γ.2) ⟨deg.trans le_self_add,
    le_add_left (nat_abs_le_pow_of_log_bound hK s₂ scaled_ball_mean_le_integral)⟩ (le_add_right (le_trans (by omega) exi_138)) (fun w E γ lt h =>
      hY (int_106.exists_residue_specialization h_loc_13081 γ) _ E.prime.out (exists_intertwining_endomorphism (w := Int_102.pol_102 (E.e.comp (algebraMap K Alg_100))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right (le_trans (by omega) exi_138)) lt) h)) hP

end NumberFieldEmbeddings_1
