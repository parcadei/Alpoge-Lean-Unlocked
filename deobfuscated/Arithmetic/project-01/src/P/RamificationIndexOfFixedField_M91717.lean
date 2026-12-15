import P.Core_M92470
import P.TorsionActionOfFixedPoints_M99828
import P.ValuationAevalLe_M52781

namespace NumberFieldEmbeddings_1

open NumberField Eff_100 in
theorem ramification_index_of_fixed_field {K L : Equ_100} [NumberField K] [NumberField L] [Algebra K L]
    (hKL : ∀ x : K, (algebraMap K L x : Alg_100) = x) (v : Pad_200 L)
    (h : ∀ g, preserves_valuation_subring (v.under (𝓞 K)) g → ∀ z ∈ L, g.1 z = z) : v.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨E⟩ := PairedCoreHypotheses.nonempty_tagged_preservation v
  obtain ⟨t, ht⟩ := v.valuation_exists_uniformizer L
  obtain ⟨y, hy⟩ := int_106.Int_102.base_intermediate_field K E.p E.e t fun g hg =>
    h g ⟨⟨E.p, E.e, fun z => (E.above (algebraMap _ _ z)).trans (by rw [← hKL]; rfl)⟩, hg⟩ t t.2
  rw [← hKL] at hy
  have h0 : t ≠ 0 := fun e => WithZero.exp_ne_zero (by rw [← ht, e, map_zero])
  have le {a b : L} (hb : b ≠ 0) (e : ‖E.e a‖ = ‖E.e b‖) : v.valuation L a ≤ v.valuation L b := by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb)), ← map_div₀, PairedCoreHypotheses.integral_polynomial_hypothesis.valuation_aeval_le E,
      IntermediateField.coe_div, map_div₀, norm_div, e]
    exact div_self_le_one _
  have e := le_antisymm (le h0 hy.symm) (le (fun e => h0 (by simpa [e] using hy)) hy)
  have : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [ht, ← (v.under (𝓞 K)).valuation_liesOver L v y] at e
  replace e := congrArg WithZero.log e
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.under (𝓞 K)).ne_bot] at e
  simpa using Int.eq_one_or_neg_one_of_mul_eq_neg_one e

open ComplexArithmetic.K int_106 PairedCoreHypotheses DualLieFrames.T is_dependent_over_set finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module NumberField w_arith.AbelianHeights_1 IdealMatrices

theorem exists_bounded_cyclotomic_extension {K : Equ_100} [NumberField K] (B : Abe_100 K) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ (L : Equ_100) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ (N ^ (2 * PairedCoreHypotheses.dim B)).factorial * (finrank ℚ K * N) ∧
      (∀ z, z ^ N = 1 → z ∈ L) ∧ ∀ γ : compatible_group_actions K, (∀ z ∈ L, γ.1 z = z) ↔
        (∀ z, z ^ N = 1 → γ.1 z = z) ∧ ∀ P : PairedCoreHypotheses.TranslatedThresholdFamily B, N • P = 0 → γ • P = P := by
  have := NeZero.mk N₀
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Alg_100 N
  obtain ⟨K₁, _, le₁, mem, log_106, h_loc_20612⟩ := exi_133 (K := K) N₀ hζ.1
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector B N₀
  obtain ⟨L, _, le₂, logarithmic_constant_1, h_loc_16716⟩ := torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily B)).comp (int_106.exists_residue_specialization le₁)) fin (is_dependent_over_set.encard_ge_of_short_vector _ B _ N₀).2.le
    ((indexed_polynomial_row.exists_finite_fixing_set_of_finite fin).imp fun S k γ => k (int_106.exists_residue_specialization le₁ γ))
  have root (z) (h : z ^ N = 1) : z ∈ L := (hζ.eq_pow_of_pow_eq_one h).elim fun i q => q.2 ▸ le₂ (pow_mem mem i)
  exact ⟨L, ‹_›, le₁.trans le₂, logarithmic_constant_1.trans (Nat.mul_le_mul_left _ log_106), root, fun γ =>
    ⟨fun h => ⟨fun z q => h z (root z q), (h_loc_16716 ⟨γ.1, fun z m => h z (le₂ m)⟩).1 h⟩,
      fun h => (h_loc_16716 ⟨γ.1, h_loc_20612 γ (h.1 ζ hζ.1)⟩).2 h.2⟩⟩

theorem number_field_height_one_theorem : dedekind_field_condition_94 := by
  intro M hM h_loc_9582 g d
  have N₀ : 4 * M ^ 2 ≠ 0 := by positivity
  refine ⟨((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2, by positivity, ?_⟩
  rintro K _ A σ Ω S rfl rfl s ⟨U, t, u, N, x, hN, ker⟩ good
  obtain ⟨e, rfl⟩ : ∃ e : Alg_100 →+* ℂ, e.comp (algebraMap K Alg_100) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K Alg_100 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : Alg_100 →ₐ[K] ℂ).comp_algebraMap⟩
  let B : Abe_100 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : AbelianUniformizationCondition (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : Adj_101 Ω := s
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  let j : V (Fin A.dim) →+ BoundedCoefficientFamily B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ eve_101 Ω a) := by rw [← hP]; rfl
  have principal (l) : j (exists_kernel_vector_or_bounded_multiplier l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, period_map_eq_mul_vec Ω (Sum.elim l.1 l.2)⟩)
  have tr : PeriodUniformization B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← period_map_eq_mul_vec, ← hP] at q
    exact mem_lattice_iff_exists_embedding.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_exists_embedding.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  obtain ⟨L, _, le, deg, root, fix⟩ := exists_bounded_cyclotomic_extension B N₀
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  let ι : L →ₐ[K] Alg_100 := ⟨algebraMap L Alg_100, fun _ => rfl⟩
  have emb := exists_projective_torus_embedding s (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) hM.ne'
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (emb.2 (eve_101 Ω 0))
  choose y hy using fun c => ComplexArithmetic.K.mem_range_of_fixed_by_aut_1 1 (e.comp (algebraMap L Alg_100)).fieldRange
    (x := complex_relation_coefficient c * (weierstrass_root_parameters M Ω (eve_101 Ω 0) c / weierstrass_root_parameters M Ω (eve_101 Ω 0) c₀)) fun τ hτ => by
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ _ ⟨⟨z, le m⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := exists_compatible_action_of_fixes e hσ
      obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
      obtain ⟨phase, k⟩ := torsion_action_of_fixed_points (hσ := hσ) tr principal hM.ne' h_loc_9582 (hτ _ ⟨⟨ε (1 / 8), root _ (e.injective (by
        obtain ⟨k, rfl⟩ := h_loc_9582
        rw [map_pow, hε, map_one, ← zpow_natCast, ← ex_int_mul,
          AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) (16 * k ^ 2) (by push_cast; ring), AdjointGeneratingTriple.ex_zero_2]))⟩, (hε _).trans (by simp)⟩) fun Q o => by
        obtain ⟨Q, rfl⟩ := exists_lift_of_torsion (field_condition_of_nat_condition is_dependent_over_set.encard_ge_of_short_vector) rfl N₀ o
        exact ((ThetaLevelHypotheses.ring_hom_comp_compatible rfl _ _ (embedding_comp_fixed hσ) Q).trans (ThetaLevelHypotheses.ring_hom_comp_compatible (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (((fix γ).1 fun z m => e.injective ((hγ z).symm.trans (hτ _ ⟨⟨z, m⟩, rfl⟩))).2 Q
            (point_map_injective B e rfl (((WittCoordinateLift.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨a, ha⟩ := k 0 0 (by rw [map_zero, map_zero])
      have a₀ : a ≠ 0 := fun o => n₀ (by simpa [o] using congrFun ha c₀)
      rw [map_mul, map_div₀, phase, congrFun ha, congrFun ha]
      exact congrArg _ (mul_div_mul_left _ _ a₀)
  simp only [one_pow, pow_one] at hy
  clear y
  choose y hy using hy
  have := card_common_zeros_le_of_not_dvd.exists_galois_extension_of_solution K
  have : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Normal K ι.fieldRange := IntermediateField.normal_iff_forall_map_le'.2 fun δ => by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    let δ' : compatible_group_actions K := ⟨δ.toRingEquiv, fun z m => δ.commutes ⟨z, m⟩⟩
    refine ⟨⟨δ z, PairedCoreHypotheses.mem_range_of_fixed_by_aut_1 fun γ => δ.symm_apply_eq.1 ((fix (δ'⁻¹ * int_106.exists_residue_specialization le γ * δ')).2
      ⟨fun r q => δ.symm_apply_eq.2 (γ.2 _ (root (δ r) (by rw [← map_pow, q, map_one]))), fun Q q => ?_⟩ z z.2)⟩, rfl⟩
    rw [mul_smul, mul_smul, ((fix (int_106.exists_residue_specialization le γ)).1 γ.2).2 _ (by rw [smul_comm, q, smul_zero]), inv_smul_smul]
  have : Normal K L := .of_algEquiv (show L ≃ₐ[K] ι.fieldRange from .ofInjectiveField ι).symm
  have := NeZero.mk (pow_ne_zero 2 hM.ne')
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Alg_100 (M ^ 2)
  refine ⟨L, _, ‹_›, _, ι, e.comp (algebraMap L Alg_100), y, ⟨⟩, le_add_right (((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq
    (finrank_mul_finrank ℚ K L)).trans deg), rfl, ⟨weierstrass_root_parameters M Ω (eve_101 Ω 0) c₀, funext fun c => ?_⟩,
    ⟨⟨ζ, root _ (by rw [mul_comm, pow_mul, hζ.1, one_pow])⟩, .of_map_of_injective (f := algebraMap L Alg_100) hζ
      Subtype.val_injective⟩, fun γ k q => ((fix ⟨γ.toRingEquiv, fun z m => k ⟨z, m⟩⟩).1 fun z m => q ⟨z, m⟩).2,
    fun w hw hf p _ marked_fiber_closed_point => Ideal.ramificationIdx_eq_one_iff.1 ?_⟩
  · have v := congrFun (s.four_tuple_congr M 0) c
    simp only [ComplexArithmetic.K.exi_110, ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials, smul_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero,
      show complex_of_rooted_direction_system (0 : Fin A.dim → ℝ) = 0 from rfl] at v
    rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul, mul_left_comm, mul_div_cancel₀ _ n₀,
      theta_value_factorization s.1]
    simpa [AdjointGeneratingTriple.ex_zero_2] using Or.inl v
  let v : Eff_100.Pad_200 L := ⟨p, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot p⟩
  rw [show w = v.under (𝓞 K) from IsDedekindDomain.HeightOneSpectrum.ext marked_fiber_closed_point.1] at hw hf
  have nd : ((4 * M ^ 2 : ℕ) : 𝓞 K) ∉ (v.under (𝓞 K)).asIdeal := fun c => hf
    (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Nat.dvd_factorial N₀.bot_lt le_add_self)) c)
  refine ramification_index_of_fixed_field (fun _ => rfl) v fun γ ⟨F, h⟩ => (fix γ).2
    ⟨fun z => double_block_equiv.fixes_root_of_unity ⟨F.p, F.e, F.above⟩ (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) h, fun Q => ?_⟩
  exact good _ hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
    ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ _ Q nd

end NumberFieldEmbeddings_1
