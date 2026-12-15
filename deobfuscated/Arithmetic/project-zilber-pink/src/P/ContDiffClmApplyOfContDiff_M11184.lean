import P.ExistsBoundedAnnihilatorOfAeval_M35161
import P.ExistsBoundedAnnihilatorOfAeval_M96244
import P.RealEmbeddingParameterBound_M41764
import P.ExistsIndependentDescent_M29557

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.mv_polynomial_derivative_bound
open finite_scale_index Matrix Finset AckermannBounds_1 K K.P finite_scale_index.L finite_scale_index.LT.A
open finite_scale_index.Lie (ComplexVectorPairData complex_matrix_function_condition complex_parameter_condition_1)
open finite_scale_index.Top (BoundedLieFiltration)

theorem exists_separating_rational_kernel {N M : ℝ} (t₀ : ℝ) (h : 2 ≤ N) (e : M = 2 * N ^ 3) : ∃ a : ℤ, |(a : ℝ)| ≤ M * |t₀| + 1 ∧
    (∀ κ, 1 ≤ N * κ → 1 < κ * (N / (M * t₀ - a)) ^ 2) ∧ ∀ t κ, |κ| ≤ N → 1 ≤ N * |t - t₀| → |κ * (N / (M * t - a)) ^ 2| < 1 := by
  obtain ⟨a, a1, a2⟩ : ∃ a : ℤ, -1 ≤ M * t₀ - a ∧ M * t₀ - a < 0 := ⟨⌊M * t₀⌋ + 1, by
    push_cast; linarith [Int.floor_le (M * t₀)], by push_cast; linarith [Int.lt_floor_add_one (M * t₀)]⟩
  have is_compatible_lie_extension : 0 < N := by linarith
  have p : 0 < M := by rw [e]; positivity
  refine ⟨a, ?_, fun κ k => ?_, fun t κ k d => ?_⟩
  · have u := abs_mul M t₀
    rw [abs_of_pos p] at u
    exact abs_le.2 ⟨by linarith [neg_abs_le (M * t₀)], by linarith [le_abs_self (M * t₀)]⟩
  · rw [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero a2.ne)]
    generalize M * t₀ - a = u at a1 a2
    nlinarith [mul_le_mul_of_nonneg_right k is_compatible_lie_extension.le]
  · have u := abs_sub_abs_le_abs_sub (M * (t - t₀)) (-(M * t₀ - a))
    rw [abs_mul, abs_of_pos p, abs_of_pos (neg_pos.2 a2), show M * (t - t₀) - -(M * t₀ - a) = M * t - a by ring] at u
    have v : 2 * N ^ 2 ≤ M * |t - t₀| := by rw [e]; nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg N)]
    have f := pow_le_pow_left₀ (sq_nonneg N) (by nlinarith : N ^ 2 ≤ |M * t - a|) 2
    rw [sq_abs] at f
    have g : |κ| * N ^ 2 < (M * t - a) ^ 2 :=
      ((mul_lt_mul_of_pos_right (k.trans_lt (by nlinarith : N < N ^ 2)) (by positivity)).trans_eq (sq _).symm).trans_le f
    rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) g)).2 g
theorem trace_span_of_paired_scalars {α : Type} {S : ℕ → Set α} (B : Finset α) (m : ∀ k, S k ⊆ S (k + 1)) (h : ∀ k, S k ⊆ B) : ∃ k ≤ #B, S (k + 1) ⊆ S k := by
  by_contra! a
  have : ∀ k ≤ #B + 1, k ≤ (S k).ncard := fun k => k.rec (fun _ => Nat.zero_le _) fun k u l =>
    (u (by omega)).trans_lt (Set.ncard_lt_ncard ⟨m k, a k (by omega)⟩ (B.finite_toSet.subset (h _)))
  have := (this _ le_rfl).trans ((Set.ncard_le_ncard (h _) B.finite_toSet).trans_eq (Set.ncard_coe_finset B))
  omega

variable {s : K.Sc} {j n r : ℕ} {L : IntegralLieBracket n} {E : BoundedLieFiltration} {A : FiniteReductionBounds r} {J : complex_coordinate_condition n ℝ} {θ : ℂ} {F G : Sc}
theorem product_mem_shifted_level (c : projective_point_field_condition L (s.arithmetic_function_family_of_intertwining 0)) {w v : complex_coordinate_condition n ℂ} (a : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining j) w) (b : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining j) v) : valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining (j + 10)) (X L w v) := fun k =>
  exi_101 (up (exi_101 (up (b k)) (IntermediateFieldMatrix_1.bilinear_mem_shifted_stage c a b k))) (exists_bounded_conjugate_cocharacter (dependent_inv (o153732 (c := 2) (exists_rescaled_parameter_bounds (s.definable_vector_combination _)))) (IntermediateFieldMatrix_1.bilinear_mem_shifted_stage c (fun i => up (a i)) (IntermediateFieldMatrix_1.bilinear_mem_shifted_stage c a b) k))
section
variable (cm : complex_matrix_function_condition E) (h_le_4518 : θ ∈ E) (h_loc_18791 : star θ = θ) (exists_theta_ne_zero : is_dependent_over_set (s.arithmetic_function_family_of_intertwining 0) θ)
include cm h_le_4518 h_loc_18791 exists_theta_ne_zero
theorem exists_real_separating_element (σ : InvariantTensorStabilizer) {c : ℂ} (block_matrix_complexity_bound : c ∈ E) (cr : star c = c) (c0 : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) c) : ∃ x ∈ E, star x = x ∧ is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 7)) x ∧
    (0 < (σ c).re → 1 < (σ c).re * (σ x).re ^ 2) ∧ ∀ ρ : InvariantTensorStabilizer, ρ θ ≠ σ θ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
  obtain ⟨N, hN⟩ : ∃ N, N = s.arithmetic_function_family_of_intertwining (j + 2) + 1 := ⟨_, rfl⟩
  have galois_valuation_estimate : ∀ (z : ℂ) (t : ℝ), t = z → is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 2)) z → |t| ≤ N ∧ (z ≠ 0 → 1 ≤ N * |t|) := by
    rintro _ t rfl u
    have := ValuedSubfields_1.arithmetic_valuation_condition_holds _ _ u
    rw [Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_succ, Nat.succ_eq_add_one, ← hN] at this
    exact ⟨this.1, this.2.1⟩
  have N2 : 4 ≤ s.arithmetic_function_family_of_intertwining (j + 2) := exists_rescaled_parameter_bounds (s.definable_vector_combination _)
  have q : 2 * N ^ 3 * N + 1 ≤ s.arithmetic_function_family_of_intertwining (j + 3) := le_trans (by
    nlinarith [N.zero_le, (N ^ 2).zero_le, (N ^ 3).zero_le, (N ^ 4).zero_le, (N ^ 5).zero_le])
    ((pow_le_span_bounded_monomials (a := N + 1) (b := 5) (by omega) (by omega)).trans (s.optional_place_transition (j + 2) 1))
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * N ^ 3 := ⟨_, rfl⟩
  have h_loc_15021 := fun ρ => of_real_re_apply_eq_of_star_eq cm ρ h_le_4518 h_loc_18791
  have rc := fun ρ : InvariantTensorStabilizer => galois_valuation_estimate _ _ (of_real_re_apply_eq_of_star_eq cm ρ block_matrix_complexity_bound cr) (up (dependent_map ρ.toRingHom c0))
  obtain ⟨a, a1, a2, a3⟩ := exists_separating_rational_kernel (N := N) (M := M) (σ θ).re (by exact_mod_cast (by omega : 2 ≤ N)) (by exact_mod_cast hM)
  have M0 : 0 < M := hM ▸ Nat.mul_pos two_pos (Nat.pow_pos (by omega))
  rw [← hM] at q
  have k : ∀ ρ : InvariantTensorStabilizer, (ρ (N / (M * θ - a))).re = N / (M * (ρ θ).re - a) := fun ρ => by
    rw [map_div₀, map_sub, map_mul, map_natCast, map_natCast, map_intCast, ← h_loc_15021]; norm_cast
  refine ⟨N / (M * θ - a), div_mem (natCast_mem E N) (sub_mem (mul_mem (natCast_mem E M) h_le_4518) (intCast_mem E a)), by simp [h_loc_18791],
    exists_bounded_conjugate_cocharacter (up (o153732 (j := j + 3) (by nlinarith))) (dependent_inv (exists_subst_hom_preserving_constant (exists_bounded_conjugate_cocharacter (o153732 (j := j + 3) (by nlinarith)) (up exists_theta_ne_zero)) (up (adjoint_conjugate_bracket_coordinates (j := j + 3) ?_)))),
    fun p => ?_, fun ρ d => ?_⟩
  · have := a1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (galois_valuation_estimate _ _ (h_loc_15021 σ) (up (dependent_map σ.toRingHom exists_theta_ne_zero))).1 M.cast_nonneg) 1)
    exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 q)
  · rw [k]; exact a2 _ (abs_of_pos p ▸ (rc σ).2 fun z => p.ne' (congrArg Complex.re z))
  · rw [k]
    exact a3 _ _ (rc ρ).1 ((galois_valuation_estimate (ρ θ - σ θ) _ (by rw [Complex.ofReal_sub, h_loc_15021, h_loc_15021]) (exists_subst_hom_preserving_constant (up (dependent_map ρ.toRingHom exists_theta_ne_zero))
      (up (dependent_map σ.toRingHom exists_theta_ne_zero)))).2 (sub_ne_zero.2 d))
theorem con_101 (h_loc_8123 : ∀ σ ρ : InvariantTensorStabilizer, σ θ = ρ θ → LT.A.PadicComplexValuation E σ ρ) (c : projective_point_field_condition L (s.arithmetic_function_family_of_intertwining 0)) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (P : ComplexVectorPairData L J E A ⊤) (f : P.Full_1)
    (h : ∀ i, valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining j) (P.e i) ∧ valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining j) (P.f i)) (σ₀ : InvariantTensorStabilizer) (i : Fin r) : ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ P' : ComplexVectorPairData L J' E A ⊤, P'.Full_1 ∧
      (∀ k, valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining (j + 34)) (P'.e k) ∧ valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining (j + 34)) (P'.f k)) ∧ (∀ k, P'.μ σ₀ k = P.μ σ₀ k - A k i * P.μ σ₀ i) ∧
      ∀ σ, ¬ LT.A.PadicComplexValuation E σ σ₀ → P'.μ σ = P.μ σ := by
  have t := exi_200 P
  obtain ⟨k, o⟩ := Function.ne_iff.1 (t.pair_eq_code_of_equality i)
  have c0 : is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 1)) (P.c i) := by
    rw [(eq_mul_inv_iff_mul_eq₀ o).2 (congrFun (P.mem i).2.2 k).symm]
    exact exists_bounded_conjugate_cocharacter (optional_place_transition ((h i).1 k)) (dependent_inv ((h i).2 k))
  obtain ⟨x, x1, deformed_anticommutator, x0, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := exists_real_separating_element cm h_le_4518 h_loc_18791 exists_theta_ne_zero σ₀ (t.block_matrix_complexity_bound i cm) (t.siegel_lattice_integrality i) c0
  exact real_embedding_parameter_bound cm blo_104 P f σ₀ i x1 deformed_anticommutator cubic_parameter_bound (fun ρ p => delta_le_initial_mul_pow_two ρ (mt (h_loc_8123 _ _) p)) h fun v u => ⟨fun k => up (u k),
    product_mem_shifted_level c (fun k => up (exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter (up c0) x0) (up ((h i).2 k)))) (product_mem_shifted_level c (fun k => exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter (up x0) (dependent_inv (exists_subst_hom_preserving_constant def_101 (exists_bounded_conjugate_cocharacter (up c0)
      (uniform_points_of_polynomial_relations x0 (exists_rescaled_parameter_bounds (s.definable_vector_combination _))))))) (up ((h i).1 k))) fun k => up (u k))⟩
end

theorem move (h : domain_vector_condition F G) (exists_map_of_projective_relations : prime_power_window_extension_condition F) (pj : is_admissible_sequence F) : valuation_subring_extension_condition G := fun D E r A P R ⟨b, c, _⟩ cm sp transform_polynomial_pair μ w hμ => by
  classical
  obtain ⟨θ, h_le_4518, exists_theta_ne_zero, -, h_loc_18791, h_loc_8123, T, adjoint_relation_of_local_coordinates, T1, adjoint_translation_formula⟩ := ((exists_map_of_projective_relations R E b sp.1).2.2.2.2 cm).2.2
  let g := product_coordinate_model_of_automorphic_norm h.1 b
  let s := is_term_fintype_sum 0 (g.definable_vector_combination 1)
  have sl : ∀ j, EvenHeightInequalities (g.arithmetic_function_family_of_intertwining j) D.L := fun j => ⟨g.definable_vector_combination j, c.1.trans (g.up j.zero_le), fun p q t =>
    (c.2 p q t).trans (Int.ofNat_le.2 (g.up j.zero_le))⟩
  let Q := fun k ν => ∃ y ∈ prime_quotient_substitution_relations D.L D.y₀, ∃ P' : ComplexVectorPairData D.L y E A ⊤, P'.Full_1 ∧
    (∀ i, valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining (34 * k)) (P'.e i) ∧ valuation_tuple_equivalent (s.arithmetic_function_family_of_intertwining (34 * k)) (P'.f i)) ∧ P'.μ = ν
  have ex : ∀ {y} (P' : ComplexVectorPairData D.L y E A ⊤) (ν : InvariantTensorStabilizer → Fin r → ℤ), (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → ν σ' = -ν σ) →
      (∀ σ ∈ T, P'.μ σ = ν σ) → P'.μ = ν := fun P' ν u v => funext fun ρ => by
    obtain ⟨σ, m, p⟩ := T1 ρ
    rcases (h_loc_8123 _ _ p).exists_rescaled_parameter_bounds cm with k | k
    · rw [theta_ratio_product_eq P' k, v σ m]
      exact neg_injective ((u σ (σ.trans exists_alg_equiv_of_fixed_values) fun _ _ => rfl).symm.trans (u ρ _ fun u v => congrArg star (k u v).symm))
    · rw [mu_conjugate_eq_neg P' k, v σ m, u σ ρ k]
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := trace_span_of_paired_scalars (S := fun k => (fun ν (p : T × Fin r) => ν p.1 p.2) '' {ν | Q k ν})
    (Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (fun k => Set.image_mono fun ν ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, u, e⟩ =>
      ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, fun i => ⟨fun l => up ((u i).1 l), fun l => up ((u i).2 l)⟩, e⟩) fun k => by
    rintro _ ⟨_, ⟨y, mixed_anticommutator_eq_scaled_delta, P', -, -, rfl⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun p => have := Top.U.box P' (connectedComponentIn_subset _ _ mixed_anticommutator_eq_scaled_delta) p.1
      mem_Icc.2 ⟨this.1 p.2, this.2 p.2⟩
  have word : ∀ ν, Q k ν → ∀ σ₀ ξ, complex_parameter_condition_1 A (ν σ₀) ξ → ∃ ν', Q k ν' ∧ ν' σ₀ = ξ ∧ ∀ σ, ¬ LT.A.PadicComplexValuation E σ σ₀ → ν' σ = ν σ := by
    rintro ν q σ₀ _ ⟨m, o, rfl⟩
    induction o with
    | z => exact ⟨ν, q, by simp, fun _ _ => rfl⟩
    | s m i _ ih =>
      obtain ⟨_, ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, u, rfl⟩, e, d⟩ := ih
      obtain ⟨z, map_zeta_ratio_inv_action, P'', a', u', b', c'⟩ := con_101 (s := s) cm h_le_4518 h_loc_18791 exists_theta_ne_zero h_loc_8123 (sl 1).2 (connectedComponentIn_subset _ _ mixed_anticommutator_eq_scaled_delta) P' a u σ₀ i
      obtain ⟨_, ⟨y', y2, P₃, a₃, u₃, rfl⟩, v⟩ := mul_106 ⟨_, ⟨z, mem_quotient_relations_trans mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action, P'', a', u', rfl⟩, rfl⟩
      refine ⟨_, ⟨y', y2, P₃, a₃, u₃, ex P₃ P''.μ (fun _ _ => mu_conjugate_eq_neg P'') fun σ m => funext fun l => congrFun v (⟨σ, m⟩, l)⟩,
        funext fun j => ?_, fun σ p => (c' σ p).trans (d σ p)⟩
      rw [b', e, vecMul_transpose, mulVec_add, ← sub_sub]
      exact congrArg _ (dotProduct_single (A j) _ i).symm
  have analytic_at_of_local_condition : R ≤ s.arithmetic_function_family_of_intertwining (34 * k) := (g.up (i := 0) (j := 1)).trans (s.up (i := 0))
  have ind : ∀ T' ⊆ T, ∃ ν, Q k ν ∧ ∀ σ ∈ T, ν σ = if σ ∈ T' then μ σ else P.μ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨_, ⟨_, mem_connectedComponentIn D.mem, P, transform_polynomial_pair, fun i => ⟨fun l => is_dependent_over_set_mono_1 ((sp.2 i).1 l) analytic_at_of_local_condition,
        fun l => is_dependent_over_set_mono_1 ((sp.2 i).2 l) analytic_at_of_local_condition⟩, rfl⟩, by simp⟩
    | insert σ T' d ih =>
      intro o
      obtain ⟨m, o⟩ := insert_subset_iff.1 o
      obtain ⟨ν, q, e⟩ := ih o
      obtain ⟨ν', q', b', c'⟩ := word ν q σ (μ σ) (by rw [e σ m, if_neg d]; exact w σ)
      refine ⟨ν', q', fun ρ k => ?_⟩
      obtain rfl | v := eq_or_ne ρ σ
      · rw [b', if_pos (mem_insert_self _ _)]
      · simp only [c' ρ fun p => v (adjoint_translation_formula ρ k σ m (p θ h_le_4518 h_loc_18791)), e ρ k, mem_insert, v, false_or]
  obtain ⟨_, ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, u, rfl⟩, e⟩ := ind T subset_rfl
  have l : s.arithmetic_function_family_of_intertwining (34 * k) ≤ g.arithmetic_function_family_of_intertwining 3 := by
    have r1 : r ≤ g.arithmetic_function_family_of_intertwining 1 := (pj D R _ E r A ⊤ P ⟨b, c⟩ (mem_connectedComponentIn D.mem) cm sp).1.trans (sl 1).2.1
    have evr_100 : 65536 ≤ exists_uniform_valuation_bound_of_is_algebraic (g.arithmetic_function_family_of_intertwining 1) := (g.definable_vector_combination 1).trans (translated_subobject_le _)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : k ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (g.arithmetic_function_family_of_intertwining 1)) := shifted_commutator_sandwich_eq_zero.trans (le_trans (by simp) (pow_le_span_bounded_monomials (a := 3) (by omega)
      ((mat_101 (x := g.arithmetic_function_family_of_intertwining 1) adjoint_relation_of_local_coordinates r1).trans (Nat.le_add_right _ _))))
    have map_zeta_ratio_inv_action := (translated_subobject_le (g.arithmetic_function_family_of_intertwining 1)).trans (translated_subobject_le _)
    have determinant_product_equations_of_fintype := mat_101 (a := 35) (le_trans (by omega) (translated_subobject_le (exists_uniform_valuation_bound_of_is_algebraic (g.arithmetic_function_family_of_intertwining 1)))) le_rfl
    exact (iterate_ack_le_1 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : g.arithmetic_function_family_of_intertwining 1 + 34 * k ≤ _) (determinant_product_equations_of_fintype.trans (g.optional_place_transition 1 3)))).trans
      ((determinant_equations_of_local_bounds h.1 (g.arithmetic_function_family_of_intertwining 2)).trans (g.resolution_step_of_smooth 2).ge))
  have p : ∀ X, g.arithmetic_function_family_of_intertwining 3 ≤ X → GermExpressionBound X P' := fun X o => ⟨lowering_eq_inv_smul_raising.up sp.1 (analytic_at_of_local_condition.trans (l.trans o)), fun i =>
    ⟨fun t => is_dependent_over_set_mono_1 ((u i).1 t) (l.trans o), fun t => is_dependent_over_set_mono_1 ((u i).2 t) (l.trans o)⟩⟩
  exact ⟨y, mixed_anticommutator_eq_scaled_delta, P', a, ex P' μ hμ fun σ m => (e σ m).trans (if_pos m), p _ (fin h b 3), fun t => is_dependent_over_set_mono_1
    ((pj D _ y E r A ⊤ P' (sl 3) mixed_anticommutator_eq_scaled_delta cm (p _ le_rfl)).2.2.2 mem_derivation_residue_set_top t) ((g.resolution_step_of_smooth 3).ge.trans (fin h b 4))⟩
end PolynomialMethods.prime_finset_condition_6.mv_polynomial_derivative_bound
