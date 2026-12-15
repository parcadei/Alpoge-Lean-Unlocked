import P.DropNonposOfZeroDirection_M64389
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.R
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates lift_paired_indices)
open SiegelGeometry.scalar_extension_condition_1 (IC mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding)
variable {g M m n : ℕ}

theorem analytic_at_invariant_form_block (j : Bool) (v : invariant_forms_submodule (g + g)) : AnalyticAt ℂ (invariant_form_block j) v := by
  refine analyticAt_pi_iff.2 fun p => ?_
  simp only [invariant_form_block, scalar_tower_polynomial_comparison, sym, submatrix_apply, of_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) _).analyticAt v
theorem cone_point_evaluation_estimate (H : valuative_matrix_condition_2) (analytic_of_finite_condition : valuative_descent_condition) (hM : 0 < M) (h4 : 4 ∣ M) {r : ℝ} {y : Fin n → ℂ} {β : ℂ → invariant_forms_submodule g} {c₀ : FiniteRelationWitnesses g M}
    (hβ : AnalyticOnNhd ℂ β matrix_point_compatibility) (h : ∀ u ∈ matrix_point_compatibility, sym (β u) ∈ exi_130 g ∧ number_field_evaluation_estimate M (sym (β u)) c₀ ≠ 0 ∧
      ∀ c, tangent_minor_cross_identity M c₀ (sym (β u)) c ∈ divisor_section_space_1 (difference_eq_sum_self_pairings r y u)) {l : ℕ} (hl : 0 < l) (a : IntegralLieBracketBasis g) :
    complex_neighborhood_condition r y fun u => bounded_doubled_coordinates l c₀ (sym (β u)) a := by
  refine algebraic_independent_iff_monomials_1.2 ⟨fun u hu => ((analytic_of_finite_condition g _ _ (h u hu).1).comp (hβ u hu)).div ((analytic_of_finite_condition g _ _ (h u hu).1).comp (hβ u hu))
    (h u hu).2.1, fun u hu => ?_⟩
  have h1 := (quarter_characteristic_relation hM h4 (by omega) (doubled_coordinates_vanish H hl c₀ (h u hu).1) _ fun b c hc => by
    rw [doubled_coordinates_eq_tangent_minor hM hl hc]; exact (h u hu).2.2 c).2 a
  have h2 := mul_mem (scalar_extension_condition_1.rat_cast_mem (difference_eq_sum_self_pairings r y u) ((2 : ℚ) ^ g)⁻¹) h1
  push_cast at h2
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h2
theorem field_bound_of_polynomial_condition (H : valuative_matrix_condition_2) (analytic_of_finite_condition : valuative_descent_condition) : valuation_extension_neighborhood_principle := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, h4, -⟩, -⟩, -⟩ L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ r y β - hξ C B
  have h1 : ∀ u ∈ matrix_point_compatibility, ∀ i, (β u).2 i ∈ divisor_section_space_1 (difference_eq_sum_self_pairings r y u) := fun u hu i => by
    obtain ⟨-, φ, a, b⟩ := C.homogeneous_system_of_integral_extension _ (B.2 u hu)
    have a' : difference_eq_sum_self_pairings r y u = _ := a
    rw [a', show (β u).2 i = _ from b i]
    exact scalar_extension_condition_1.mem_iff_forall_valuation_subrings.2 fun O h h' => scalar_extension_condition_1.mem_iff_forall_valuation_subrings.1 (map_mem_divisor_section φ (hξ i)) O (fun k => by simpa only [reindex_fin_succ_apply] using h (finSuccEquiv n k)) h'
  have h2 : ∀ j, AnalyticOnNhd ℂ (fun u => invariant_form_block j (β u).1) matrix_point_compatibility := fun j u hu =>
    (analytic_at_invariant_form_block j _).comp (analyticAt_fst.comp (B.1 u hu))
  refine ⟨fun i => algebraic_independent_iff_monomials_1.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => h1 u hu i⟩,
    fun l hl a => ⟨cone_point_evaluation_estimate H analytic_of_finite_condition hM h4 (h2 false) (fun u hu => ?_) hl a, cone_point_evaluation_estimate H analytic_of_finite_condition hM h4 (h2 true) (fun u hu => ?_) hl a⟩⟩
  · obtain ⟨a1, -, a2, -, -, a3⟩ := (C.homogeneous_system_of_integral_extension _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).1 ▸ h1 u hu _⟩
  · obtain ⟨-, a1, -, a2, -, a3⟩ := (C.homogeneous_system_of_integral_extension _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).2 ▸ h1 u hu _⟩

section
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {l : ℕ} {ζ : ℤ → L} {U : IntegralLieBracketBasis g → L}
theorem doubled_coordinate_criterion (H : valuative_matrix_condition_2) (hM : 0 < M) (hl : 0 < l) (j : L →+* ℂ) {c₀ : FiniteRelationWitnesses g M} {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g)
    (h1 : ∀ k, j (ζ k) = not_mem_of_residue_relations (2 * l) k) (h2 : ∀ a, j (U a) = bounded_doubled_coordinates l c₀ τ a) {x : FiniteRelationWitnesses g M → L}
    (h3 : ∀ c, j (x c) = tangent_minor_cross_identity M c₀ τ c) : DerivationEmbeddingInvariance (2 * (l : ℤ)) ζ U ∧
      ∀ (b : IntegralLieBracketBasis g) (c : FiniteRelationWitnesses g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → U ((l : ℤ) • b) = x c :=
  ⟨ArithmeticMatrixTheory.even_theta_relations_of_injective_map j j.injective (by simp only [h1, h2]; exact doubled_coordinates_vanish H hl c₀ hτ),
    fun b c hc => j.injective (by rw [h2, h3, doubled_coordinates_eq_tangent_minor hM hl hc])⟩
theorem finite_place_sum_extend (hM : 0 < M) (h4 : 4 ∣ M) (hl : 0 < l) (S : DerivationEmbeddingInvariance (2 * (l : ℤ)) ζ U) {D : ℕ} {B : ℝ}
    (h : ∀ (b : IntegralLieBracketBasis g) (c : FiniteRelationWitnesses g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → finite_place_sum T (U ((l : ℤ) • b)) D B) :
    (∀ k, finite_place_sum T (ζ k) 0 1) ∧ ∀ a, finite_place_sum T (2 ^ g * U a) D (2 ^ g * 2 ^ g * B) := by
  obtain ⟨a1, a2⟩ := quarter_characteristic_relation hM h4 (by omega) S _ fun b c hc => (h b c hc).1
  have a3 : ∀ a, U a ∈ divisor_section_space_1 T := fun a => mem_of_nat_mul_mem (N := 2 ^ g) (by positivity) (by exact_mod_cast a2 a)
  have h0 : 2 * (l : ℤ) ≠ 0 := by omega
  have S' : ∀ φ : divisor_section_space_1 T →+* ℂ, DerivationEmbeddingInvariance (2 * (l : ℤ)) (fun k => val φ (ζ k)) fun a => val φ (U a) := fun φ => by
    simp only [scalar_extension_condition_1.val_of_cross_mul φ (a3 _), scalar_extension_condition_1.val_of_cross_mul φ (scalar_extension_condition_1.mem_field_of_mem_valuation_set (a1 _))]
    exact ArithmeticMatrixTheory.map_even_theta_relations (ArithmeticMatrixTheory.even_theta_relations_of_injective_map (divisor_section_space_1 T).subtype Subtype.val_injective S) φ
  have z : ∀ (φ : divisor_section_space_1 T →+* ℂ) k, ‖val φ (ζ k)‖ = 1 := fun φ k =>
    norm_eq_one_of_pow_eq_one (ArithmeticMatrixTheory.theta_phase_pow_eq_one (S' φ) k) (by have := Int.natAbs_pos.2 h0; positivity)
  refine ⟨fun k => ⟨a1 k, fun φ ρ _ _ => by simp [z]⟩, fun a => ⟨a2 a, fun φ ρ h1 h2 => ?_⟩⟩
  have b := ArithmeticMatrixTheory.embedding_norm_bound_of_galois_bounds (S' φ) h0 (B := B * ρ ^ D) (fun x => by
    obtain ⟨c, b, k, e, hc⟩ := exists_representative_mod_four hM h4 ((2 : ℤ) • x)
    obtain ⟨j, hj⟩ := theta_shift_by_four (S' φ) b k
    rw [mul_comm 2, mul_smul, e]
    refine (congrArg norm hj).trans_le ?_
    rw [norm_mul, z, one_mul]; exact (h b c hc).2 φ ρ h1 h2) a
  have e : (2 : L) ^ g = ((2 ^ g : ℕ) : L) := by push_cast; rfl
  rw [e, scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ _) (a3 a), scalar_extension_condition_1.val_nat_cast, norm_mul, mul_assoc, mul_assoc]
  simpa using b
theorem mem_of_fundamental_box {K : Type} [Field K] [Algebra K L] (hl : 0 < l) (S : DerivationEmbeddingInvariance (2 * (l : ℤ)) ζ U) (E : IntermediateField K L)
    (h1 : ζ 1 ∈ E) (h2 : ∀ a : power_series_order_ideal g → Fin (4 * l), U (fun i => (a i : ℕ)) ∈ E) : (∀ k, ζ k ∈ E) ∧ ∀ a, U a ∈ E := by
  have a1 : ∀ k : ℕ, ζ k ∈ E := fun k => by rw [← mul_one (k : ℤ), ArithmeticMatrixTheory.theta_nat_mul S]; exact pow_mem h1 k
  have a2 : ∀ k, ζ k ∈ E := fun k => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact a1 k
    · rw [eq_inv_of_mul_eq_one_right (ArithmeticMatrixTheory.normalized_inverse_neg_1 S k)]; exact inv_mem (a1 k)
  refine ⟨a2, fun a => ?_⟩
  have h0 : (0 : ℤ) < 4 * l := by omega
  have : ∀ i, ∃ (b : Fin (4 * l)) (k : ℤ), a i = (b : ℕ) + 2 * (2 * l) * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    refine ⟨⟨(a i % (4 * l)).toNat, by omega⟩, a i / (4 * l), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (a i) (4 * l)
  choose b k e using this
  rw [show a = (fun i => ((b i : ℕ) : ℤ)) + (2 * (2 * (l : ℤ))) • k from funext e, S.eve_101]
  exact mul_mem (a2 _) (h2 b)
end
theorem exists_common_polynomial_growth_exponent (g m : ℕ) : ∃ c : ℕ, ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := number_field_prime_condition_16.transform_pow (by positivity) (number_field_prime_condition_16.mul_le_pow_add hW (Nat.cast_nonneg l) (number_field_prime_condition_16.translated_subobject_le hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast number_field_prime_condition_16.transform_le_transform_iff hW (number_field_prime_condition_16.matrix_pow_prod_add_single hW (number_field_prime_condition_16.translated_subobject_le hW (m + 1)) (number_field_prime_condition_16.matrix_pow_prod_add_single hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast number_field_prime_condition_16.transform_le_transform_iff hW (number_field_prime_condition_16.matrix_pow_prod_add_single hW (number_field_prime_condition_16.translated_subobject_le hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem finite_family_of_valuation_bound (H : valuative_matrix_condition_2) : bounded_intermediate_field_generators := by
  intro g M m n h_lt_382 hM
  obtain ⟨c, hc⟩ := exists_common_polynomial_growth_exponent g m
  refine ⟨c, fun L _ _ _ I c₀ S X Z T ξ ev N l G MonomialPhaseOperator hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ h_lt_382
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := doubled_coordinate_criterion H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := doubled_coordinate_criterion H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := finite_place_sum_extend hM h4 hl (ArithmeticMatrixTheory.rational_witness_smul s1 N) fun b c hc => by rw [s2 b c hc]; exact MonomialPhaseOperator.hs _
  obtain ⟨-, p'⟩ := finite_place_sum_extend hM h4 hl (ArithmeticMatrixTheory.rational_witness_smul t1 N) fun b c hc => by rw [t2 b c hc]; exact MonomialPhaseOperator.hs _
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hc X l hX
  have polynomial_bound_by_sixth_power : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two power_growth_estimate_of_le_pow
  let x : (Fin m ⊕ Unit) ⊕ ((power_series_order_ideal g → Fin (4 * l)) ⊕ (power_series_order_ideal g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (matrix_submodule T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (matrix_submodule T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a MonomialPhaseOperator.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨evr_100, blm_100⟩ := mem_of_fundamental_box hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, def_100⟩ := mem_of_fundamental_box hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ MonomialPhaseOperator.pos (hx (.inl (.inl i))), evr_100 k, blm_100 a, def_100 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (MonomialPhaseOperator.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) polynomial_bound_by_sixth_power
    · exact (p' _).mono (by omega) polynomial_bound_by_sixth_power

end SiegelGeometry.weighted_degree_sequence_condition.R
