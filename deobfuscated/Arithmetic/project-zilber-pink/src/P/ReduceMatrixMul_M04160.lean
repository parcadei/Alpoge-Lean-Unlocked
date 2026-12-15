import P.TendstoOfFlatValuationTransfer_M98760
import P.PolynomialSumRangeBound_M29911

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
open NumberField
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m₀ : ℕ}

theorem different_bound_eq_of_conjugate {n l : ℕ} {A B : transform_compatible n ℤ} (h : ConjugatePeriodLattice l A B) : pow_100 l A = pow_100 l B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Int.cast_sub _ _).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i j)))
theorem reduce_matrix_mul_1 {n l : ℕ} (A B : transform_compatible n ℤ) : pow_100 l (A * B) = pow_100 l A * pow_100 l B := Matrix.map_mul (f := Int.castRingHom _)
theorem exists_uniform_etale_bound (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (fr : continuous_measure_condition) (z : complex_valuation_condition C ζ) (operator_relations_of_anticommutation : graded_family_valuation_condition C) : ∃ c : ℕ, ∀ (I : PairedCoordinateIndices C m) x S X U N v σ₁ u₁, EtaleSolution I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → root_coordinate_condition D U (x false) → D.HomogeneousMetricData U N v → C.GaloisLevelCompatibility σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : iterated_ratio_closure C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → preserves_tagged_data O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      intertwining_condition I Λ (pow_100 l v) v' X x S O true := by
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  refine ⟨c, fun I x S X U N v σ₁ u₁ hat his t alg eventually_det_norm_controls_sum hpr m1 l Y Λ analytic_at_of_local_condition DedekindArithmetic_10 => ?_⟩
  obtain ⟨M, M0, FreeGradedGenerators, fr⟩ := fr l Y Λ DedekindArithmetic_10
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, pow_100 l (u₁ l) * pow_100 l v * pow_100 l (u' l), M0, FreeGradedGenerators, fun O σ h_loc_22997 hO successor_submodule_condition e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨evr_100, blm_100, def_100⟩ := hat.2 true
  obtain ⟨u, mk⟩ := uniform_points_of_local_bounds_2 D C ζ z σ I.c₀ _ a1 _ evr_100 a2 e fun c => by rw [← a3, ← def_100, f]
  obtain ⟨g', r, h⟩ := Λ.exists_independent_descent σ _ _ u e mk
  obtain ⟨T, q, A, -, exists_preimage_of_mem_degree_zero, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr _ evr_100 _ O blm_100 h_loc_22997 (fun c => def_100 c ▸ hO _) ⟨T, q, by
      simp only [← def_100]
      exact SiegelGeometry.CompatibleRealComplexCoordinates.valuation_eq_one_of_mul_eq_one_1 _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, exists_preimage_of_mem_degree_zero t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := solution_coordinate_mem_valuation_subring (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (successor_submodule_condition _ (is_algebraic_of_mem_generated_ring alg b) (mem_valuation_intersection_iff.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have ist_101 := different_bound_eq_of_conjugate (i l analytic_at_of_local_condition)
  have ite_101 := different_bound_eq_of_conjugate (operator_relations_of_anticommutation _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') eventually_det_norm_controls_sum hpr l analytic_at_of_local_condition)
  simp only [reduce_matrix_mul_1] at ist_101 ite_101
  rw [r, mul_assoc, mul_assoc, ← ite_101, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (ist_101.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem log_height_cons_one_le (hH : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) {k : Type} [Field k] [NumberField k] {y : Fin m → k} {H : ℝ} (h : ∀ i, Height.logHeight₁ (y i) ≤ H) :
    (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) ≤ m * H := by
  simpa using (hH k k _ y).2.2.trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i)
theorem log_height_prod_le_1 {k : Type} [Field k] [NumberField k] {r : ℕ} {u : Fin r → k} {H : ℝ} (h : ∀ c, Height.logHeight₁ (u c) ≤ H)
    (H0 : 0 ≤ H) (T : Finset (Fin r)) : Height.logHeight₁ (∏ c ∈ T, u c) ≤ r * H := by
  have := (Height.logHeight₁_prod_le T u).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => h c)
  rw [nsmul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simpa using T.card_le_univ)) H0)
theorem sum_log_prime_divisors_le {c : ℕ} (c0 : 0 < c) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p ∣ c) : ∑ p ∈ s, Real.log p ≤ c :=
  (sum_log_block_bounds_le s c0 h).trans (log_le_of_le_two_pow c0 Nat.lt_two_pow_self.le)

def has_maximal_galois_displacement (ζ : ℂ) {r : ℕ} (u : Fin r → ℂ) (T : Finset (Fin r)) {k : Equ_100} (φ : k →+* ℂ) (c₁ : Fin r) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), O.valuation (p : ℂ) < 1 ∧ preserves_tagged_data O σ ∧ σ ζ = ζ ∧ (∀ a : k, σ a = φ a) ∧
    σ (u c₁) ≠ u c₁ ∧ O.valuation (∏ c ∈ T, u c) = 1 ∧ (∀ c, u c ∈ O) ∧ ∀ c, O.valuation (u c - σ (u c)) ≤ O.valuation (u c₁ - σ (u c₁))
theorem exists_uniform_arithmetic_bound_1 (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (fr : continuous_measure_condition) (blo_104 : SiegelGeometry.weighted_degree_sequence_condition.polynomial_arithmetic_valuation_condition) (hH : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) (z : complex_valuation_condition C ζ) (operator_relations_of_anticommutation : graded_family_valuation_condition C) (e : ExtendedLieSubalgebraData (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : analytic_image_condition a ζ) : ∃ c : ℕ, ∀ y (k k₁ : Equ_100) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.GeneratedFunctionAlgebra k y →
    C.arithmetic_point_condition k y η → k ≤ k₁ → ζ ∈ k₁ → root_coordinate_condition D U y → D.HomogeneousMetricData U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, has_maximal_galois_displacement ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) T φ c₁ p) → SubspaceDivisorData C ζ m₀ m c B η y v s := by
  obtain ⟨c, exists_uniform_etale_bound⟩ := exists_uniform_etale_bound (m := m) (m₀ := m₀) uniform_points_of_local_bounds_2 fr z operator_relations_of_anticommutation
  refine ⟨c, fun y k k₁ _ η U N v c₀ T φ c₁ s B combine_arithmetic_bounds hs le rational_box_approximation_of_definable_1 eventually_det_norm_controls_sum hpr n0 hT hB ⟨p₁, hp₁⟩ hQ => ?_⟩
  obtain ⟨-, O₁, τ, -, -, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (lift_intertwining_and_commutation z f1)).1 y combine_arithmetic_bounds.1
  obtain ⟨n1, r1⟩ := PolynomialSubfields.frame_representative_congr z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := exists_common_field_embeddings_1 k₁ φ
  have h_loc_5042 : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have h_loc_23591 : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have h_loc_6929 : ∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ k₁ := fun c => le (combine_arithmetic_bounds.2.2.2 c c₀)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, h_loc_23591 _ (h_loc_6929 c)⟩ ⟨_, h_loc_5042 _ (h_loc_6929 c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_arg_13198, h_arg_12210, pair_condition_1, h_arg_9879, -, -, szp_100⟩ := exists_embedding_tensor_retraction e c₀ true (u false c₁ - u true c₁) ⟨ζ, h_loc_5042 _ rational_box_approximation_of_definable_1⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => map_ring_bifiltration_exp_mul_exp (by rw [← mem_subfield_of_algebraic_sequence, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) := by simp [mem_subfield_of_algebraic_sequence]
  have p0 : ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at lie_bracket_matrix_intertwine
  have hat : EtaleSolution (combined_coordinate e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_arg_13198], Bool.forall_bool.2
    ⟨⟨combine_arithmetic_bounds.1, n0, fun c => by simp only [pair_condition_1, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [pair_condition_1, mem_subfield_of_algebraic_sequence, r1]; rfl⟩⟩
  have his : ∀ X, Is (combined_coordinate e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [h_arg_12210, pair_condition_1, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, pair_condition_1, pair_condition_1]⟩, fun c => by rw [yz, pair_condition_1, pair_condition_1, h_arg_9879, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have eta_pos := hs.1
  obtain ⟨t, integer_matrix_certificate_spec, t0, t1, t2⟩ := submodule_polynomial_base_change hs n0
  obtain ⟨H, hle_101, hle_122⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg eta_pos])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 eta_pos
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (log_height_le_finrank_mul_2 _ (h_loc_5042 _ (le integer_matrix_certificate_spec)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (log_height_le_finrank_mul_2 _ (h_loc_23591 _ (le integer_matrix_certificate_spec))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [mem_subfield_of_algebraic_sequence, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp successor_submodule_condition g1 g2 _ un mem homogeneous_relation_matrix using hQ
  have lift_compatibility_of_intertwining : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← lift_compatibility_of_intertwining p h b c]; exact successor_submodule_condition p h b (SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 _ c) d
  have coordinate_exponent_2 : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have mollify_support_and_fderiv := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (h_loc_6929 c) (mem p h c)).le
    refine szp_100 (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, mem_subfield_of_algebraic_sequence] using mollify_support_and_fderiv c₁) (SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [mem_subfield_of_algebraic_sequence] using sub_mem (mem p h c) (mollify_support_and_fderiv c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => h_loc_6929 c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, mem_subfield_of_algebraic_sequence, lift_compatibility_of_intertwining p h _ (h_loc_6929 _)] using div_le_one_of_le₀ (homogeneous_relation_matrix p h c) zero_le
  have wp := fun p h => (valuation_comap_lt_one_iff_map_lt_one (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨combined_coordinate e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (log_height_cons_one_le hH (szp_100 (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((log_height_le_finrank_mul_2 _ (one_mem _) one_ne_zero (analytic_image_zero_one.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [log_height_prod_le_1 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, log_height_div_le_1 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans hle_122, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, coordinate_exponent_2 p h,
      (valuation_comap_lt_one_iff_map_lt_one _ _ _).2 (by simpa [yz, u1, mem_subfield_of_algebraic_sequence] using lt p h _ (h_loc_6929 c₁) (mem p h c₁))⟩, fun l Y Λ lp _ DedekindArithmetic_10 => ?_⟩⟩
  obtain ⟨M, v', M0, FreeGradedGenerators, hM⟩ := exists_uniform_etale_bound _ _ _ P U N v τ u₁ hat (map_of_bound_le (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 _ (y' i).2) eventually_det_norm_controls_sum hpr m1 l Y Λ lp.pos DedekindArithmetic_10
  refine ⟨M, v', M0, FreeGradedGenerators.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', h_arg_10276, hσ'⟩ := blo_104 k' (O p) O' (σ p) e'.symm (successor_submodule_condition p h)
  have level_subgroup_of_matrix_and_polynomial : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (h_loc_5042 b c) (lift_compatibility_of_intertwining p h b c ▸ h_loc_23591 b c)).trans (lift_compatibility_of_intertwining p h b c)
  exact hM O' σ' (valuation_nat_cast_eq_one_of_not_dvd O' (by rw [← map_natCast (algebraMap k' ℂ), ← valuation_comap_lt_one_iff_map_lt_one, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (coordinate_exponent_2 p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_arg_10276 ((level_subgroup_of_matrix_and_polynomial _ rational_box_approximation_of_definable_1).trans f1) fun c => by
      simp only [pair_condition_1, u1, mem_subfield_of_algebraic_sequence, level_subgroup_of_matrix_and_polynomial _ (h_loc_6929 c)]

end finite_scale_index.H.U
