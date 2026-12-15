import P.DvdMulVecOfDvdEntries_M42284
import P.PolynomialExpressionBoundMapOfMonomial_M56439

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry SiegelGeometry.ArithmeticMatrixTheory is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound DerivationEmbeddingInvariance not_mem_of_residue_relations satisfies_hypersurface_equations Isr_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma fix_root_of_unity {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : preserves_tagged_data O σ) {ω : ℂ} {n : ℕ} (valuation_nat_cast_eq_one_of_ne_zero : O.valuation (n : ℂ) = 1)
    (e : ω ^ n = 1) : σ ω = ω := MatrixSpecialization.fixes_root_of_unity_of_unit_order h valuation_nat_cast_eq_one_of_ne_zero e
lemma double_pair_locus_pow_eq_one {M : ℕ} (M0 : M ≠ 0) : galois_equivariant_correspondence_growth.dou_100 M ^ (8 * M ^ 2) = 1 := by
  have := (ex_one_div_is_primitive_root (n := 8 * M ^ 2) (by positivity)).pow_eq_one
  rw [← this, galois_equivariant_correspondence_growth.dou_100]; push_cast; rfl
lemma norm_kronecker_eq_mul {M L : ℕ} (hM : 64 ∣ M) {O : ValuationSubring ℂ} (v1 : O.valuation (M * L : ℂ) = 1) : ∃ k, k ≠ 0 ∧ M = 4 * k ∧
    O.valuation 2 = 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation (L : ℂ) = 1 := by
  obtain ⟨h_loc_22997, matrix_entries_linear⟩ := valuation_eq_one_of_mul O.valuation (valuation_nat_cast_eq_one_of_base_mem _ M) (valuation_nat_cast_eq_one_of_base_mem _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  exact ⟨k, by rintro rfl; simp [hk] at h_loc_22997, hk, (valuation_eq_one_of_mul O.valuation (by simpa using valuation_nat_cast_eq_one_of_base_mem O.valuation 2)
    (valuation_nat_cast_eq_one_of_base_mem _ (2 * k)) (by rw [← h_loc_22997, hk]; congr 1; push_cast; ring)).1, h_loc_22997, matrix_entries_linear⟩
lemma double_pair_locus_fixed {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : preserves_tagged_data O σ) {L : ℕ} (v2 : O.valuation 2 = 1)
    (matrix_entries_linear : O.valuation (L : ℂ) = 1) : σ (galois_equivariant_correspondence_growth.dou_100 L) = galois_equivariant_correspondence_growth.dou_100 L ∧ σ (not_mem_of_residue_relations (2 * L) 1) = not_mem_of_residue_relations (2 * L) 1 := by
  have k : ∀ L : ℕ, O.valuation (L : ℂ) = 1 → σ (galois_equivariant_correspondence_growth.dou_100 L) = galois_equivariant_correspondence_growth.dou_100 L := fun L matrix_entries_linear =>
    fix_root_of_unity h (by push_cast; rw [show (8 : ℂ) = 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, v2, matrix_entries_linear]; simp)
      (double_pair_locus_pow_eq_one (by rintro rfl; simp at matrix_entries_linear))
  refine ⟨k L matrix_entries_linear, ?_⟩
  have := k (2 * L) (by push_cast; rw [map_mul, v2, matrix_entries_linear, one_mul])
  simpa only [galois_equivariant_correspondence_growth.dou_100, not_mem_of_residue_relations, Int.cast_one] using this
lemma anticommutation_transport {G L : ℕ} {𝔥 h_arg_9587 : Lie G} {u u' : upper_half_plane_relation G ℤ} (c : congruent_at_prime L u u') (h : PairedAnticommutationRelations L 𝔥 h_arg_9587 u) : PairedAnticommutationRelations L 𝔥 h_arg_9587 u' := by
  simp only [PairedAnticommutationRelations, congruent_iff_map_zmod_eq, map_mul] at *
  rwa [← c]
lemma paired_anticommutation_pow {G L : ℕ} {𝔥 : Lie G} {u : upper_half_plane_relation G ℤ} (h : PairedAnticommutationRelations L 𝔥 𝔥 u) (n : ℕ) : PairedAnticommutationRelations L 𝔥 𝔥 (u ^ n) := by
  induction n with
  | zero => exact fun A hA => ⟨A, hA, by simp [congruent_iff_map_zmod_eq]⟩
  | succ n ih =>
    intro A hA
    obtain ⟨B, hB, e⟩ := h A hA
    obtain ⟨C, hC, e'⟩ := ih B hB
    refine ⟨C, hC, ?_⟩
    simp only [congruent_iff_map_zmod_eq, map_mul, pow_succ] at *
    rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]
lemma product_unit_factor_mem {M : ℕ} {c₀ : FiniteRelationWitnesses g M} {T : WittCoordinateLift (g + r)} {O : ValuationSubring ℂ} {U : Finset (is_admissible_complex_matrix g r M)} (hU : admissible_matrix_set_condition U)
    {x : is_admissible_complex_matrix g r M → ℂ} {χ : ℂ} (e : χ * ∏ c ∈ U, x c = 1) (hχ : χ ∈ O) (hx : ∀ c, x c ∈ O)
    (ex : ∀ c, x c = witt_relation_value_2 c₀ T c) : PairedRepresentationBounds c₀ T O := by
  classical
  refine ⟨fun c => by have := hx c; rwa [ex] at this, U, hU, fun c hc => ?_⟩
  rw [← Finset.mul_prod_erase U x hc, mul_left_comm] at e
  have := (valuation_eq_one_of_mul O.valuation ((O.valuation_le_one_iff _).2 (hx c)) ((O.valuation_le_one_iff _).2
    (mul_mem hχ (prod_mem fun c _ => hx c))) (by rw [e, map_one])).1
  rwa [ex] at this

theorem valuation_algebra_of_anticommutation (sys : valuation_condition_on_number_field) (uniform_points_of_local_bounds_2 : local_valuation_hypothesis_4) (act : coefficient_transformation_condition) (operator_relations_of_anticommutation : differential_height_or_witt_bound) : period_intertwining_of_etale_solution := by
  rintro g r M m lw I c₀ ⟨U, c₁⟩ T T' S C X 𝔲 L O σ ⟨hT, hT', n0, -, h_loc_2791, rat⟩ ⟨exists_polynomial_inverse_family, h_cont_100, h_mem_1217, -⟩ alg auxiliary_polynomial_substitution_1 hL v1 hS successor_submodule_condition hσ
    γ st ⟨k', hk'⟩
  obtain ⟨k, com_109, hk, v2, h_loc_22997, matrix_entries_linear⟩ := norm_kronecker_eq_mul lw.1 v1
  have h_loc_19327 := hL.pos
  have G := product_unit_factor_mem exists_polynomial_inverse_family h_cont_100 (hS _) (fun c => hS _) fun c => (rat c).1
  have G' := product_unit_factor_mem exists_polynomial_inverse_family h_mem_1217 (hS _) (fun c => hS _) fun c => (rat c).2
  obtain ⟨u, mk, e, he⟩ := uniform_points_of_local_bounds_2 g r M lw σ c₀ T hT T' hT' n0 (double_pair_locus_fixed successor_submodule_condition v2 h_loc_22997).1 fun c => by
    rw [← (rat c).1, ← (rat c).2, hσ]
  have local_property_of_uniform_presentations : 0 < 32 * L ^ 2 := by positivity
  obtain ⟨pm, hu⟩ := he L _ local_property_of_uniform_presentations dvd_rfl
  have mem_zero_locus_iff : O.valuation (galois_equivariant_correspondence_growth.dou_100 M) = 1 := valuation_root_of_unity_2 _ (by rw [hk]; positivity) (double_pair_locus_pow_eq_one (by omega))
  have z0 : galois_equivariant_correspondence_growth.dou_100 M ≠ 0 := fun c => by simp [c] at mem_zero_locus_iff
  have := (valuation_of_number_field_condition sys g r M L c₀ lw.1 hL T' hT' (galois_equivariant_correspondence_growth.dou_100 M ^ e / galois_equivariant_correspondence_growth.dou_100 M ^ k') O γ.1 _ v1 (by simp [mem_zero_locus_iff]) G'
    ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) (pm (double_pair_locus_fixed successor_submodule_condition v2 matrix_entries_linear).2)
    fun x hx => by
      have h1 := hk' x hx
      have h2 := successor_submodule_condition _ (idempotent_coordinate_algebraic sys hT n0 hk com_109 (fun c => by have := alg (I.u c); rwa [(rat c).1] at this) h_loc_19327.ne' x)
        ((O.valuation_le_one_iff _).1 (idempotent_coordinate_valuation sys hT hk com_109 v2 G h_loc_19327.ne' x).1)
      have h3 := O.valuation.map_add_lt h2 h1
      rw [hu, h_loc_2791, sub_add_sub_cancel] at h3
      rwa [Valuation.map_sub_swap, show galois_equivariant_correspondence_growth.dou_100 M ^ e / galois_equivariant_correspondence_growth.dou_100 M ^ k' * lattice_span_locus_mono L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
        lattice_span_locus_mono L c₀ T' (γ.1 *ᵥ x) = (galois_equivariant_correspondence_growth.dou_100 M ^ e * lattice_span_locus_mono L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
          galois_equivariant_correspondence_growth.dou_100 M ^ k' * lattice_span_locus_mono L c₀ T' (γ.1 *ᵥ x)) / galois_equivariant_correspondence_growth.dou_100 M ^ k' by field_simp, map_div₀, map_pow, mem_zero_locus_iff, one_pow, div_one]).1
  exact anticommutation_transport (congruent_iff_map_zmod_eq.2 ((congruent_iff_map_zmod_eq.1 (mk.cyclotomic_exponents_compatible L _ local_property_of_uniform_presentations ⟨32 * L, by ring⟩)).trans (congruent_iff_map_zmod_eq.1 this).symm))
    ((operator_relations_of_anticommutation g r σ T T' u 𝔲 mk auxiliary_polynomial_substitution_1).2 L h_loc_19327)

lemma algebraic_valuation_of_tag_preservation {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : preserves_tagged_data O σ) {l : ℕ} (lp : l.Prime)
    (eigenvalue_valuation_eq_of_integral_left_mul : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D f : ℕ} {q c : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (MatrixDifferentiation_3 : IsAlgebraic ℚ U) (hω : ω ^ l ^ (f + 1) = 1) (hi : (ω ^ i) ^ l ^ f ≠ 1) (ht : σ t = ω ^ i * t)
    (hU : σ^[n] U = ω ^ q * U) (padic_field_derivation : 0 < D) (wed_100 : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l ^ (f + 1) * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd padic_field_derivation.ne' l lp.ne_one
  have valuation_bound_polynomial_eval : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t valuation_bound_polynomial_eval
  have tendsto_inv_pow_at_top_zero : ρ ≠ 0 := by rintro rfl; exact t0 (zero_pow valuation_bound_polynomial_eval.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ ρ = μ * ρ := ⟨σ ρ / ρ, (div_mul_cancel₀ _ tendsto_inv_pow_at_top_zero).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have dot_product_singleton_words : μ ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul, m1, pow_right_comm, hω, one_pow]
  have ad_cube_apply_eq_ad_apply : ω ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul', hω, one_pow]
  have mu_ne_zero : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at dot_product_singleton_words
  have definable_eq : O.valuation ((l ^ (e + f + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, eigenvalue_valuation_eq_of_integral_left_mul, one_pow]
  have v1 : O.valuation (U ^ s / ρ ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (zpow_ne_zero _ tendsto_inv_pow_at_top_zero)),
      ← pow_left_inj₀ zero_le' zero_le' valuation_bound_polynomial_eval.ne', map_pow, map_zpow₀, ← pow_mul, mul_comm, wed_100, map_pow,
      ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have al : IsAlgebraic ℚ (U ^ s / ρ ^ c) := mem_algebraicClosure_iff.1 (div_mem
    (mem_algebraicClosure_iff.2 (MatrixDifferentiation_3.pow s)) (zpow_mem (mem_algebraicClosure_iff.2 (ta.of_pow valuation_bound_polynomial_eval)) c))
  have ist_101 := (MatrixSpecialization.iterate_algebraic_and_congruent h al ((O.valuation_le_one_iff _).1 v1.le) n).2
  have hm : σ^[n] (U ^ s / ρ ^ c) = σ^[n] U ^ s / σ^[n] ρ ^ c := by
    clear hU ist_101
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_div₀, map_zpow₀, map_pow]
  rw [hm, hU, MatrixSpecialization.iterate_eigenvector (fix_root_of_unity h definable_eq dot_product_singleton_words) hμ, mul_pow, mul_zpow, mul_div_mul_comm, ← sub_one_mul, map_mul, v1,
    mul_one] at ist_101
  have zp : ∀ (x : ℂ) (N : ℕ) (a : ℤ), x ^ N = 1 → (x ^ a) ^ N = 1 := fun x N a e => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
  have ite_101 := root_of_unity_eq_one O.valuation definable_eq (by
    rw [div_pow, pow_right_comm, zp _ _ q ad_cube_apply_eq_ad_apply, zp _ _ c (by rw [pow_right_comm, dot_product_singleton_words, one_pow]), one_pow, div_one]) ist_101
  rw [div_eq_one_iff_eq (zpow_ne_zero _ (pow_ne_zero _ mu_ne_zero))] at ite_101
  have pr : IsPrimitiveRoot μ (l ^ (e + f + 1)) :=
    orderOf_eq_prime_pow (by rwa [pow_add, pow_mul, m1]) dot_product_singleton_words ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ mu_ne_zero, div_eq_one_iff_eq (zpow_ne_zero _ mu_ne_zero)]
    calc _ = ((μ ^ n) ^ c) ^ i := by simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = (ω ^ i) ^ (s * q) := by rw [← ite_101]; simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = _ := by rw [← m1, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

lemma congruent_one_prime_power {G l m : ℕ} {h : upper_half_plane_relation G ℤ} (c : congruent_at_prime l (h ^ (m * l)) 1) (n : ℕ) : congruent_at_prime (l ^ n) (h ^ (m * l ^ n)) 1 := by
  have log_deriv_sum_eq_zero_of_prod_eq_one : ∀ (q : ℤ) (X : upper_half_plane_relation G ℤ) (k : ℕ), ∃ Y : upper_half_plane_relation G ℤ, (1 + q • X) ^ k = 1 + (k * q) • X + (q * q) • Y :=
    fun q X k => by
      induction k with
      | zero => exact ⟨0, by rw [pow_zero]; module⟩
      | succ k ih =>
        obtain ⟨Y, hY⟩ := ih
        refine ⟨Y + (k : ℤ) • (X * X) + q • (Y * X), ?_⟩
        simp only [pow_succ, hY, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
  rcases n with _ | n
  · exact fun i j => by simp
  induction n with
  | zero => simpa using c
  | succ n ih =>
    obtain ⟨X, hX⟩ := congruent_iff_eq_add_smul.1 ih
    obtain ⟨Y, hY⟩ := log_deriv_sum_eq_zero_of_prod_eq_one ((l ^ (n + 1) : ℕ) : ℤ) X l
    refine congruent_iff_eq_add_smul.2 ⟨X + ((l : ℤ) ^ n) • Y, ?_⟩
    rw [pow_succ l (n + 1), ← mul_assoc, pow_mul, hX, hY]
    module
lemma power_mul_vec_low_sub {L : ℕ} {a : upper_half_plane_relation (g + r) ℤ} (h : lie_coordinate_transform L a) (n : ℕ) : (∀ x, wt (a ^ n *ᵥ x) = wt x) ∧
    (∀ x i, (16 : ℤ) ∣ pp (a ^ n *ᵥ x - x) i) ∧
    ∀ j, ∃ z : IntegralLieBracketBasis (g + r), a ^ n *ᵥ low ℤ g j - low ℤ g j = ((32 * L ^ 2 : ℕ) : ℤ) • z := by
  induction n with
  | zero => exact ⟨by simp, by simp, fun j => ⟨0, by simp⟩⟩
  | succ n ih =>
    simp only [pow_succ' a, ← mulVec_mulVec]
    refine ⟨fun x => by rw [wt_mul_vec_eq h, ih.1], fun x i => ?_, fun j => ?_⟩
    · have := dvd_add (complex_adjoint_formula h (a ^ n *ᵥ x) i) (ih.2.1 x i)
      rwa [← Pi.add_apply, ← map_add, sub_add_sub_cancel] at this
    · obtain ⟨z, hz⟩ := ih.2.2 j
      obtain ⟨z', hz'⟩ := dvd_mul_vec_of_dvd_entries_1 (dvd_low_coordinate_sub h j)
      exact ⟨a *ᵥ z + z', by rw [eq_add_of_sub_eq hz, mulVec_add, mulVec_smul, add_sub_assoc, hz', smul_add]⟩
lemma rational_matrix_int_smul {G : ℕ} (k : ℤ) (A : upper_half_plane_relation G ℤ) : exists_derivation_over_algebraic_extension (k • A) = (k : ℚ) • exists_derivation_over_algebraic_extension A := by
  ext i j; simp only [exists_derivation_over_algebraic_extension, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
lemma derivation_extension_subadditive {G : ℕ} (A B : upper_half_plane_relation G ℤ) : exists_derivation_over_algebraic_extension (A + B) = exists_derivation_over_algebraic_extension A + exists_derivation_over_algebraic_extension B := by
  ext i j; simp only [exists_derivation_over_algebraic_extension, map_apply, Matrix.add_apply, Int.cast_add]
lemma det_semi_invariant_zsmul {G L : ℕ} (h_loc_19327 : L ≠ 0) {𝔥 : Lie G} {N : upper_half_plane_relation G ℤ} (h : PairedAnticommutationRelations (L ^ 2) 𝔥 𝔥 (1 + (L : ℤ) • N)) (k : ℤ) :
    DeterminantSemiInvariant L 𝔥 (k • N) := fun A hA => by
  obtain ⟨B, hB, e⟩ := h A hA
  obtain ⟨Z, int_109⟩ := congruent_iff_eq_add_smul.1 e
  obtain ⟨C, hC⟩ : ∃ C, C = N * A - B * N - (L : ℤ) • Z := ⟨_, rfl⟩
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at int_109
  have eB : B = A + (L : ℤ) • C := by rw [hC]; linear_combination (norm := module) (-1 : ℤ) • int_109
  have polynomial_scale_index : exists_derivation_over_algebraic_extension C ∈ 𝔥 := by
    have := 𝔥.smul_mem (L : ℚ)⁻¹ (sub_mem hB hA)
    rwa [eB, derivation_extension_subadditive, rational_matrix_int_smul, add_sub_cancel_left, Int.cast_natCast, inv_smul_smul₀ (by exact_mod_cast h_loc_19327)] at this
  refine ⟨k • C, rational_matrix_int_smul k C ▸ 𝔥.smul_mem _ polynomial_scale_index, congruent_iff_eq_add_smul.2 ⟨k • (C * N + Z), ?_⟩⟩
  have : B * N = A * N + (L : ℤ) • (C * N) := by rw [← smul_mul_assoc, ← add_mul, ← eB]
  rw [this] at hC
  rw [smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) (-k) • hC

theorem number_field_valuation_of_height (sys : valuation_condition_on_number_field) (uniform_points_of_local_bounds_2 : local_valuation_hypothesis_4) (operator_relations_of_anticommutation : differential_height_or_witt_bound) (aut : F.zilber_pink_height_bound_13) : arithmetic_valuation_growth := by
  rintro g r M lw c₀ T k _ y 𝔲 l n a₁ O z π ⟨hT, h_arg_9783, hy⟩ n0 auxiliary_polynomial_substitution_1 lp lt v1 h_loc_8287 h_loc_21154 h_loc_16222 homogeneous_relation_matrix mem_zero_locus_iff la
  obtain ⟨κ, h_ne_zero_319, hκ, v2, h_loc_22997, eigenvalue_valuation_eq_of_integral_left_mul⟩ := norm_kronecker_eq_mul lw.1 v1
  have analytic_at_of_local_condition := lp.pos
  have rk : ∀ c, witt_relation_value_2 c₀ T c ∈ k := fun c => by have := (y (c, (none, c₀))).2; rwa [hy] at this
  have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
  have matrix_entries_linear : O.valuation ((l ^ n : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, eigenvalue_valuation_eq_of_integral_left_mul, one_pow]
  have eventually_distance_bound_of_rationality : ∀ s : ℤ, ¬ (l : ℤ) ∣ s → IsCoprime s ((l ^ n : ℕ) : ℤ) := fun s hs => by
    rw [Nat.cast_pow]; exact ((Nat.prime_iff_prime_int.1 lp).irreducible.coprime_iff_not_dvd.2 hs).symm.pow_right
  have p1 : 0 < l ^ (n + 1) := pow_pos analytic_at_of_local_condition _
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π p1
  have t0 : t ≠ 0 := by rintro rfl; exact h_loc_21154 (zero_pow p1.ne')
  have ta := (is_algebraic_of_mem_1 k h_loc_8287).of_pow p1
  obtain ⟨q, q0, exists_homogeneous_polynomial_over_algebra⟩ := exists_nat_valuation_lt_one O (is_algebraic_of_mem_1 k h_loc_8287) h_loc_21154 h_loc_16222
  obtain ⟨σ, fx, successor_submodule_condition, ne⟩ := derivation_of_leibniz_1 k (transformation_condition_of_mem aut) O q0 exists_homogeneous_polynomial_over_algebra (ta.pow (l ^ n)) fun b hb e => by
    rw [pow_succ, pow_mul, map_pow] at h_loc_16222 homogeneous_relation_matrix
    have filtered_prime_power_condition := (pow_lt_one_iff_of_nonneg zero_le' analytic_at_of_local_condition.ne').1 h_loc_16222
    exact (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ t0))) filtered_prime_power_condition
      lp.one_lt).not_ge (e.symm.le.trans (homogeneous_relation_matrix b hb (e.trans_lt filtered_prime_power_condition)))
  have pr := ex_one_div_is_primitive_root p1.ne'
  have : NeZero (l ^ (n + 1)) := ⟨p1.ne'⟩
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by rw [div_pow, ← map_pow, fx _ h_loc_8287, div_self h_loc_21154])
  have hi1 : (ex (1 / (l ^ (n + 1) : ℕ)) ^ i) ^ l ^ n ≠ 1 := fun e => ne (by
    rwa [hi, div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ t0)] at e)
  have li : ¬ l ∣ i := by
    rintro ⟨j, rfl⟩
    exact hi1 (by rw [← pow_mul, mul_right_comm, ← pow_succ', pow_mul, pr.pow_eq_one, one_pow])
  have om : ex (1 / (l ^ n : ℕ)) = ex (1 / (l ^ (n + 1) : ℕ)) ^ (l : ℤ) := by
    have : (l : ℂ) ≠ 0 := by exact_mod_cast analytic_at_of_local_condition.ne'
    rw [← quadratic_exp_invariant_int_shift]; congr 1; push_cast; field_simp; ring
  obtain ⟨u, mk, e, he⟩ := uniform_points_of_local_bounds_2 g r M lw σ c₀ T hT T hT n0 (fx _ h_arg_9783) fun c => fx _ (rk c)
  have definable_exists_bounded_degree : ∀ N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∃ m, ¬ l ∣ m ∧ congruent_at_prime (l ^ n) (u N ^ (m * l ^ n)) 1 := fun N is_compatible_lie_extension d => by
    obtain ⟨h', ite_101⟩ := exists_right_inverse_mod (N := l) fun i j => dvd_trans ⟨32 * l, by push_cast; ring⟩
      (((he l N is_compatible_lie_extension d).1 (double_pair_locus_fixed successor_submodule_condition v2 eigenvalue_valuation_eq_of_integral_left_mul).2).2.1 i j)
    rw [congruent_iff_map_zmod_eq, map_mul, map_one] at ite_101
    obtain ⟨m, lm, hm⟩ := MatrixSpecialization.exists_coprime_matrix_exponent lp (by simp; omega) (IsUnit.of_mul_eq_one _ ite_101)
    exact ⟨m, lm, congruent_one_prime_power (by rw [congruent_iff_map_zmod_eq, map_pow, hm, map_one]) n⟩
  have eL : (l : ℤ) ^ (n + 1) = (l ^ n : ℕ) * l := by push_cast; ring
  have ha := fun x => idempotent_coordinate_algebraic sys hT n0 hκ h_ne_zero_319 (fun c => is_algebraic_of_mem_1 k (rk c)) lo.pos.ne' x
  have tm := fun (U : ℂ) (ν D : ℕ) (q c : ℤ) MatrixDifferentiation_3 => algebraic_valuation_of_tag_preservation (U := U) (n := ν) (D := D) (q := q) (c := c) successor_submodule_condition lp eigenvalue_valuation_eq_of_integral_left_mul t0 ta MatrixDifferentiation_3
    pr.pow_eq_one hi1 (by rw [hi, div_mul_cancel₀ _ t0])
  rw [map_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_pow, eL] at mem_zero_locus_iff
  rw [eL] at tm
  generalize ex (1 / (l ^ (n + 1) : ℕ)) = ω at tm om
  generalize l ^ n = L at lo matrix_entries_linear eventually_distance_bound_of_rationality om definable_exists_bounded_degree ha tm mem_zero_locus_iff ⊢
  have h_loc_19327 := lo.pos
  have h_loc_18988 : (L : ℤ) ≠ 0 := by omega
  have local_property_of_uniform_presentations : 0 < 32 * L ^ 2 * l ^ 2 := by positivity
  obtain ⟨m, lm, hm⟩ := definable_exists_bounded_degree _ local_property_of_uniform_presentations ⟨L ^ 2, by ring⟩
  obtain ⟨pm, hu⟩ := he L _ local_property_of_uniform_presentations (Dvd.intro _ rfl)
  replace pm := pm (double_pair_locus_fixed successor_submodule_condition v2 matrix_entries_linear).2
  have cr := paired_anticommutation_pow (anticommutation_transport (mk.cyclotomic_exponents_compatible (L ^ 2) _ local_property_of_uniform_presentations ⟨32 * l ^ 2, by ring⟩)
    ((operator_relations_of_anticommutation g r σ T T u 𝔲 mk auxiliary_polynomial_substitution_1).2 _ (by positivity))) (m * L)
  generalize u (32 * L ^ 2 * l ^ 2) = h at hm pm hu cr
  obtain ⟨N, hN⟩ := congruent_iff_eq_add_smul.1 hm
  obtain ⟨tez_100, twm_100, analytic_tensor_entry⟩ := power_mul_vec_low_sub pm (m * L)
  obtain ⟨Z, int_109⟩ := congruent_iff_eq_add_smul.1 (MatrixSpecialization.orthogonal_splitting_pow pm.2.1 (m * L))
  have it : ∀ ν x, σ^[ν] (lattice_span_locus_mono L c₀ T x ^ (8 * M ^ 2)) = lattice_span_locus_mono L c₀ T (h ^ ν *ᵥ x) ^ (8 * M ^ 2) := fun ν x => by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hu, mul_pow, pow_right_comm, double_pair_locus_pow_eq_one (by omega), one_pow, one_mul,
        mulVec_mulVec, ← pow_succ']
  have e1 : ∀ x, h ^ (m * L) *ᵥ x = x + (L : ℤ) • N *ᵥ x := fun x => by rw [hN, add_mulVec, one_mulVec, smul_mulVec]
  simp only [e1, add_sub_cancel_left] at tez_100 twm_100 analytic_tensor_entry
  rw [hN] at cr int_109
  refine ⟨(64 * κ ^ 2 : ℤ) • N, (i * m * (8 * M ^ 2) * a₁ : ℕ), eventually_distance_bound_of_rationality _ fun c => ?_, ⟨fun a b => ?_, fun j a => ?_⟩,
    det_semi_invariant_zsmul h_loc_19327.ne' cr _, fun a η D j ⟨padic_field_derivation, wed_100⟩ => ?_⟩
  · have exists_uniform_length_of_degree_growth : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd (by omega) e; omega
    have h_loc_10482 : ¬ l ∣ 8 := fun e => exists_uniform_length_of_degree_growth (e.trans (Dvd.dvd.trans (by norm_num) lw.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (lp.not_dvd_mul li lm)
      (lp.not_dvd_mul h_loc_10482 fun e => exists_uniform_length_of_degree_growth (lp.dvd_of_dvd_pow e))) la (Int.natCast_dvd_natCast.1 c)
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm] at int_109
    have : Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N = (L : ℤ) • ((32 : ℤ) • Z - Nᵀ * J (Fin (g + r)) ℤ * N) :=
      smul_right_injective _ h_loc_18988 (by beta_reduce; linear_combination (norm := module) int_109)
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨w, hw⟩ := analytic_tensor_entry j
    have : N *ᵥ low ℤ g j = (L : ℤ) • (32 : ℤ) • w :=
      smul_right_injective _ h_loc_18988 (by beta_reduce; linear_combination (norm := module) hw)
    rw [smul_mulVec, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨x, hx⟩ : ∃ x, x = (4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η := ⟨_, rfl⟩
    rw [← hx] at wed_100
    have S := (lattice_polynomial_bounds sys h_loc_19327.ne' hT n0).1
    have h_loc_8892 : IsCoprime (16 : ℤ) L := by
      obtain ⟨k, hk⟩ := lo
      simpa using (show IsCoprime (2 : ℤ) L from ⟨-k, 1, by rw [hk]; push_cast; ring⟩).pow_left (m := 4)
    obtain ⟨w, hw⟩ : ∃ w, pp (N *ᵥ x) = (16 : ℤ) • w := dvd_mul_vec_of_dvd_entries_1 fun i => h_loc_8892.dvd_of_dvd_mul_left (by
      have := twm_100 x i
      rwa [map_smul] at this)
    obtain ⟨b, s, hs, e⟩ := tm (lattice_span_locus_mono L c₀ T x ^ (8 * M ^ 2)) (m * L) D (l * (4 * κ ^ 2 * map_aeval_eq_zero_of_ker_le (N *ᵥ x) x))
      (L * l * a₁ * j * (8 * M ^ 2 : ℕ)) ((ha x).pow _) (by
        rw [it, e1, S.addition_formula_derivatives x ((2 : ℤ) • w) (by rw [map_smul, hw]; module) (by simpa only [map_add, add_eq_left] using tez_100 x),
          mul_pow, _root_.zpow_mul, ← om, ← phase_eq_ex_pow h_loc_19327.ne', ← theta_nat_mul S.pure, linearized_chart_zsmul_left]
        congr 2; rw [hκ]; push_cast; ring) padic_field_derivation (by
        rw [map_pow, pow_right_comm, wed_100, mem_zero_locus_iff, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc _ j])
    refine ⟨b + s * (4 * κ ^ 2 * (8 * map_aeval_eq_zero_of_ker_le (N *ᵥ a) (det_rename_update_eq_update_row η) + 8 * map_aeval_eq_zero_of_ker_le (N *ᵥ det_rename_update_eq_update_row η) a + 4 * L * map_aeval_eq_zero_of_ker_le (N *ᵥ det_rename_update_eq_update_row η) (det_rename_update_eq_update_row η))), s,
      eventually_distance_bound_of_rationality s hs, mul_left_cancel₀ (by omega : (l : ℤ) ≠ 0) ?_⟩
    simp only [hx, mulVec_add, mulVec_smul, smul_mulVec, chart_pairing_add_left, linearized_chart_add_right, linearized_chart_zsmul_left, chart_pairing_zsmul_right] at e ⊢
    push_cast at e ⊢
    linear_combination e

end is_admissible_matrix.ArithmeticMatrixTheory
