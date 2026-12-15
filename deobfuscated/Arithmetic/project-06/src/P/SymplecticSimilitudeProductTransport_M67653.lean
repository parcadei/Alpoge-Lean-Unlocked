module
public import P.FieldRangeLeOfRatiosGenerate_M67741
public import P.ModularConditionsOfValuation_M39825
public import P.ModularValuationEstimates_M29293
public import P.ValuationConditionOfDedekind_M17096
public import P.DedekindFieldConditionHolds_M22354
public import P.ExistsShiftedFourierExpansion_M78273
public import P.ExistsExtensionPrimeComplexSubring_M93285

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace PrimeValuations.C
variable {σ : ℂ ≃+* ℂ} {P Q P' Q' : DifferentialGeneratingSystem} {X : matrix_degree_condition_1} {τ : ℍ}

theorem window_unit_ne_zero (P : DifferentialGeneratingSystem) : P.u ≠ 0 := fun h => upper_half_plane_value_ne_zero_1 P.τ (by rw [← P.scaled_ball_mean_le_integral, h]; simp)

theorem j_invariant_eq_lambda (P : DifferentialGeneratingSystem) : modular_discriminant P.τ = P.c₄ ^ 3 := by
  rw [← modular_valuation_estimates.2.2.2.1, modular_value_1, ← P.scaled_ball_mean_le_integral, DifferentialGeneratingSystem.c₄, div_pow, ← pow_mul]

theorem c_four_cube_sub_c_six_sq (P : DifferentialGeneratingSystem) : P.c₄ ^ 3 - P.c₆ ^ 2 = 1728 := by
  have := window_unit_ne_zero P
  have h := P.scaled_ball_mean_le_integral
  rw [upper_half_plane_value] at h
  rw [DifferentialGeneratingSystem.c₄, DifferentialGeneratingSystem.c₆]
  field_simp
  linear_combination -1728 * h

theorem exists_prescribed_fraction_prefix {a b : ℂ} (r : a ^ 3 - b ^ 2 = 1728) (h : modular_discriminant τ = a ^ 3) :
    ∃ P : DifferentialGeneratingSystem, P.τ = τ ∧ P.c₄ = a ∧ P.c₆ = b := by
  have D := upper_half_plane_value_ne_zero_1 τ
  rw [← modular_valuation_estimates.2.2.2.1, modular_value_1, div_eq_iff D] at h
  have h' : upper_half_plane_function_1 τ ^ 2 = b ^ 2 * upper_half_plane_value τ := by
    linear_combination h + upper_half_plane_value τ * r + 1728 * (show upper_half_plane_value τ = _ from rfl : upper_half_plane_value τ =
      (upper_half_plane_function τ ^ 3 - upper_half_plane_function_1 τ ^ 2) / 1728)
  suffices ∃ u, upper_half_plane_function τ = a * u ^ 2 ∧ upper_half_plane_function_1 τ = b * u ^ 3 by
    obtain ⟨u, e, e'⟩ := this
    have k : u ^ 6 = upper_half_plane_value τ := by rw [upper_half_plane_value, e, e']; linear_combination -u ^ 6 / 1728 * r
    have := window_unit_ne_zero ⟨τ, u, k⟩
    exact ⟨⟨τ, u, k⟩, rfl, (div_eq_iff (pow_ne_zero _ this)).2 e, (div_eq_iff (pow_ne_zero _ this)).2 e'⟩
  by_cases a0 : a = 0
  · have exi_122 : b ≠ 0 := fun exi_122 => by simp [a0, exi_122] at r
    obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (upper_half_plane_function_1 τ / b) three_pos
    exact ⟨u, by simpa [a0] using h,           by rw [e]; field_simp⟩
  obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (upper_half_plane_function τ / a) two_pos
  rw [eq_div_iff a0] at e
  have k : upper_half_plane_function_1 τ ^ 2 = (b * u ^ 3) ^ 2 := mul_left_cancel₀ (pow_ne_zero 3 a0) (by
    rw [← e] at h; linear_combination a ^ 3 * h' - b ^ 2 * h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 k with k | k
  · exact ⟨u, by linear_combination -e, k⟩
  · exact ⟨-u, by linear_combination -e, by linear_combination k⟩

theorem exists_conjugate_generating_system (h : σ (modular_discriminant P.τ) = modular_discriminant τ) : ∃ P' : DifferentialGeneratingSystem, P'.τ = τ ∧ σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ := by
  obtain ⟨P', a, b, c⟩ := exists_prescribed_fraction_prefix (a := σ P.c₄) (b := σ P.c₆) (τ := τ)
    (by rw [← map_pow, ← map_pow, ← map_sub, c_four_cube_sub_c_six_sq, map_ofNat]) (by rw [← h, j_invariant_eq_lambda, map_pow])
  exact ⟨P', a, b.symm, c.symm⟩

theorem period_multiplier_is_integer (c : WithoutComplexMultiplication_1 τ) {β : ℂ} (h_ne_zero_720 : β ≠ 0) (h₂ : β ^ 4 * (period_pair_of_tau τ).g₂ = (period_pair_of_tau τ).g₂)
    (h₃ : β ^ 6 * (period_pair_of_tau τ).g₃ = (period_pair_of_tau τ).g₃) : ∃ k : ℤ, β = k := by
  obtain ⟨L, m, a, b, -⟩ := exists_scaled_period_pair (period_pair_of_tau τ) h_ne_zero_720
  obtain ⟨X, h, e⟩ := exists_matrix_of_lattice_inclusion (τ := τ) h_ne_zero_720 fun ω k =>
    (m ω).1 (by rwa [lattice_eq_of_invariants_eq (a.trans h₂) (b.trans h₃)])
  obtain ⟨k, rfl⟩ := c X h
  exact ⟨k, by simpa [field_range_le_of_ratios_generate, smul_mulVec] using e ![1, 0]⟩

theorem map_c_four_cube_ne_c_six_sq (c : WithoutComplexMultiplication_1 P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have := window_unit_ne_zero P
  constructor <;> intro h
  · have g : (period_pair_of_tau P.τ).g₂ = 0 := by simpa [DifferentialGeneratingSystem.c₄, upper_half_plane_function, this] using h
    obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    have w : ((1 + s) / 2) ^ 6 = 1 := by
      linear_combination (s ^ 4 + 6 * s ^ 3 + 12 * s ^ 2 + 2 * s - 21) / 64 * e
    obtain ⟨k, r⟩ := period_multiplier_is_integer c (β := (1  + s) / 2) (fun z => by simp [z] at w) (by simp [g]) (by simp [w])
    have : ((2 * k - 1) ^ 2 : ℤ) = -3 := by
      have : ((2 * k - 1) ^ 2 : ℂ) = -3 := by rw [← r]; linear_combination e
      exact_mod_cast this
    nlinarith [sq_nonneg (2 * k - 1)]
  · have g : (period_pair_of_tau P.τ).g₃ = 0 := by simpa [DifferentialGeneratingSystem.c₆, upper_half_plane_function_1, this] using h
    obtain ⟨k, r⟩ := period_multiplier_is_integer c Complex.I_ne_zero (by simp) (by simp [g])
    simpa using congrArg Complex.im r

theorem ext_of_tau_and_invariants (n₄ : P.c₄ ≠ 0) (h_le_2583 : P.c₆ ≠ 0) (t : P.τ = Q.τ) (h₄ : P.c₄ = Q.c₄) (h₆ : P.c₆ = Q.c₆) : P = Q := by
  have a := window_unit_ne_zero P
  have b := window_unit_ne_zero Q
  obtain ⟨τ, u, d⟩ := P
  obtain ⟨τ', u', d'⟩ := Q
  subst t
  simp only [DifferentialGeneratingSystem.c₄, DifferentialGeneratingSystem.c₆, ne_eq, div_eq_zero_iff, not_or] at *
  obtain ⟨n₄, -⟩ := n₄
  obtain ⟨h_le_2583, -⟩ := h_le_2583
  field_simp at h₄ h₆
  obtain rfl : u = u' := mul_left_cancel₀ (pow_ne_zero 2 a) (by linear_combination u' * h₄ - h₆)
  rfl

theorem adjoint_compatibility_of_pos_def {R : Type} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (h : ∀ a, A *ᵥ a = B *ᵥ a ∨ A *ᵥ a = -(B *ᵥ a)) : A = B ∨ A = -B := by
  by_contra c
  simp only [not_or, Matrix.ext_iff_mulVec, not_forall, neg_mulVec] at c
  obtain ⟨⟨a, ha⟩, b, hb⟩ := c
  rcases h (a + b) with k | k <;> rw [mulVec_add, mulVec_add] at k
  · exact ha (by rwa [(h b).resolve_right hb, add_left_inj] at k)
  · exact hb (by rwa [(h a).resolve_left ha, neg_add, add_right_inj] at k)

theorem matrix_mul_vec_ne_zero {R : Type} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R} (h : IsUnit M.det) {a : Fin 2 → R}
    (a0 : a ≠ 0) : M *ᵥ a ≠ 0 := fun z =>
  a0 (by rw [← one_mulVec a, ← nonsing_inv_mul M h, ← mulVec_mulVec, z, mulVec_zero])

theorem exists_conjugate_period_lattice_1 (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) : ∃ (c : ℂ) (M : PeriodPair), c ≠ 0 ∧
    (∀ z, z ∈ M.lattice ↔ c * z ∈ (period_pair_of_tau P'.τ).lattice) ∧ M.g₂ = σ (period_pair_of_tau P.τ).g₂ ∧
    M.g₃ = σ (period_pair_of_tau P.τ).g₃ ∧ ∀ x w, M.weierstrassP w = σ x ↔
      σ (x / P.u) = (period_pair_of_tau P'.τ).weierstrassP (c * w) / P'.u := by
  have a := (map_ne_zero σ).2 (window_unit_ne_zero P)
  have b := window_unit_ne_zero P'
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (σ P.u / P'.u) two_pos
  have c0 : c ≠ 0 := fun z => div_ne_zero a b (by rw [← e, z]; simp)
  obtain ⟨M, m, g₂, g₃, w⟩ := exists_scaled_period_pair (period_pair_of_tau P'.τ) c0
  simp only [DifferentialGeneratingSystem.c₄, DifferentialGeneratingSystem.c₆, upper_half_plane_function, upper_half_plane_function_1, map_div₀, map_mul, map_pow, map_ofNat] at h₄ h₆
  refine ⟨c, M, c0, m, ?_, ?_, fun x z => ?_⟩
  · rw [g₂, pow_mul c 2 2, e]; field_simp at h₄ ⊢; linear_combination -h₄
  · rw [g₃, pow_mul c 2 3, e]; field_simp at h₆ ⊢; linear_combination -h₆
  · rw [(w z).1, e, map_div₀, div_eq_iff a, eq_comm]; ring_nf

theorem symplectic_similitude_product_transport (h : PrescribedLocalFactors X P.τ Q.τ) (p₄ : σ P.c₄ = P'.c₄) (p₆ : σ P.c₆ = P'.c₆) (h_loc_24714 : σ Q.c₄ = Q'.c₄)
    (h_arg_903 : σ Q.c₆ = Q'.c₆) : ∃ X', PrescribedLocalFactors X' P'.τ Q'.τ ∧ ∀ N M M', 1 < N → Bou_100 σ P P' N M → Bou_100 σ Q Q' N M' →
      dist_le_of_rare_residue_error N X' * M = M' * dist_le_of_rare_residue_error N X ∨ dist_le_of_rare_residue_error N X' * M = -(M' * dist_le_of_rare_residue_error N X) := by
  obtain ⟨c, M₁, c0, m₁, a₂, a₃, w₁⟩ := exists_conjugate_period_lattice_1 p₄ p₆
  obtain ⟨d, M₂, d0, m₂, b₂, b₃, w₂⟩ := exists_conjugate_period_lattice_1 h_loc_24714 h_arg_903
  obtain ⟨β, h_ne_zero_720, hβ⟩ := exists_nonzero_period_multiplier h
  obtain ⟨k₁, k₂⟩ := exists_kernel_vector_or_bounded_multiplier (σ : ℂ →+* ℂ) a₂ a₃ b₂ b₃ h_ne_zero_720 hβ.pow_mul_mem_of_span_mul_le
  simp only [RingHom.coe_coe] at k₁ k₂
  have e : ∀ z, d * (σ β * (z / c)) = d * σ β / c * z := fun z => by ring
  have e' : ∀ z, c * (z / c) = z := fun z => by field_simp
  obtain ⟨X', h', hβ'⟩ := exists_matrix_of_lattice_inclusion (τ := P'.τ) (τ' := Q'.τ) (β := d * σ β / c) (by simp [c0, d0, h_ne_zero_720])
    fun ω k => by rw [← e, ← m₂]; exact k₁ _ (by rwa [m₁, e'])
  refine ⟨X', h', fun N M M' exists_symplectic_action_with_shift r r' => adjoint_compatibility_of_pos_def fun a => ?_⟩
  have : Fact (1 < N) := ⟨exists_symplectic_action_with_shift⟩
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have k := k₂ (scaled_period_vector N a P.τ) (pair_mem_span_image.not.2 a0) (scaled_period_vector N (M *ᵥ a) P'.τ / c)
    (by rw [m₁, e']; exact pair_mem_span_image.not.2 (matrix_mul_vec_ne_zero r.2.2.1 a0)) (by rw [w₁, e']; exact r.2.2.2 a a0)
  rw [m₂, w₂, e, (hβ.sum_vanishes_iff_on_uniqueness_sets a).1, (hβ.sum_vanishes_iff_on_uniqueness_sets a).2, (hβ'.sum_vanishes_iff_on_uniqueness_sets _).1, (hβ'.sum_vanishes_iff_on_uniqueness_sets _).2] at k
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  by_cases z : dist_le_of_rare_residue_error N X *ᵥ a = 0
  · rw [k.1.1 z, z]; simp
  by_contra n
  rw [not_or] at n
  exact IterateUpperBound.torsion_value_ne_of_ne_sign N _ _ (k.1.not.1 z) (matrix_mul_vec_ne_zero r'.2.2.1 z) n.1 n.2 Q'.τ
    ((div_left_inj' (window_unit_ne_zero Q')).1 ((k.2 z).symm.trans (r'.2.2.2 _ z)))

theorem det_reduced_special_linear (N : ℕ) (g : SL(2, ℤ)) : (dist_le_of_rare_residue_error N g.1).det = 1 :=
  ((Int.castRingHom (ZMod N)).map_det g.1).symm.trans (by rw [g.2, map_one])

theorem reduce_prime_pow_mul (N : ℕ) (X Y : matrix_degree_condition_1) : dist_le_of_rare_residue_error N (X * Y) = dist_le_of_rare_residue_error N X * dist_le_of_rare_residue_error N Y := Matrix.map_mul (f := Int.castRingHom _)

theorem modular_torsion_coordinate_zero (P : DifferentialGeneratingSystem) (N : ℕ) (a : Fin 2 → ZMod N) : modular_torsion_coordinate 0 N a P.τ = P.c₄ * P.c₆ * P.x N a := by
  have := window_unit_ne_zero P
  simp only [modular_torsion_coordinate, DifferentialGeneratingSystem.c₄, DifferentialGeneratingSystem.c₆, DifferentialGeneratingSystem.x, ← P.scaled_ball_mean_le_integral]
  field_simp

theorem exists_primitive_residue_multiple (N : ℕ) [NeZero N] : IsPrimitiveRoot (prime_complex_parameter N) N := by
  have h := ZMod.stdAddChar_coe (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [prime_complex_parameter, h]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem rel (n₄ : P.c₄ ≠ 0) (h_le_2583 : P.c₆ ≠ 0) (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) (N : ℕ) [NeZero N]
    (exists_symplectic_action_with_shift : 1 < N) : ∃ M, Bou_100 σ P P' N M ∧ σ (prime_complex_parameter N) = prime_complex_parameter N ^ M.det.val := by
  have : Fact (1 < N) := ⟨exists_symplectic_action_with_shift⟩
  obtain ⟨i, iN, co, embed_doubled_index⟩ := ((exists_primitive_residue_multiple N).isPrimitiveRoot_iff).1 ((exists_primitive_residue_multiple N).map_of_injective σ.injective)
  obtain ⟨s, eval_sum_smul_basis⟩ := (ZMod.isUnit_iff_coprime i N).2 co
  have hs : σ (prime_complex_parameter N) = prime_complex_parameter N ^ (s : ZMod N).val := by rw [eval_sum_smul_basis, ZMod.val_cast_of_lt iN, embed_doubled_index]
  let ι := {a : Fin 2 → ZMod N // a ≠ 0}
  let : MulAction SL(2, ℤ) ι :=
    { smul g a := ⟨dist_le_of_rare_residue_error N g.1 *ᵥ a.1, matrix_mul_vec_ne_zero (by simp [det_reduced_special_linear]) a.2⟩
      one_smul a := Subtype.ext (show dist_le_of_rare_residue_error N (1 : SL(2, ℤ)).1 *ᵥ a.1 = a.1 by simp)
      mul_smul g h a := Subtype.ext (show dist_le_of_rare_residue_error N (g.1 * h.1) *ᵥ a.1 = dist_le_of_rare_residue_error N g.1 *ᵥ dist_le_of_rare_residue_error N h.1 *ᵥ a.1 by
        rw [reduce_prime_pow_mul, mulVec_mulVec]) }
  let D : (ZMod N)ˣ → ι → ι := fun t a => ⟨!![t.1, 0; 0, 1] *ᵥ a.1, matrix_mul_vec_ne_zero (by simp) a.2⟩
  have block_diagonal_sum : ∀ t a, D t⁻¹ (D t a) = a := fun t a => Subtype.ext (by
    simp only [D, mulVec_mulVec, mul_fin_two]; simp [← one_fin_two])
  let l : ι ≃ ι := ⟨D s, D s⁻¹, block_diagonal_sum s, fun a => block_diagonal_sum s⁻¹ a⟩
  choose β m ex using fun a : ι => IterateUpperBound.valuation_condition_holds_3 0 N a.1 a.2
  let f : (⊤ : Subfield ℂ) →+* ℂ := (σ : ℂ →+* ℂ).comp (Subfield.subtype _)
  obtain ⟨σ', e'⟩ := IterateUpperBound.exists_extension_prime_complex_subring (p := N) ⊤ (fun _ _ => trivial) f
  obtain ⟨g, hg⟩ := IterateUpperBound.fourier_expansion_of_invariance (valuation_condition_of_dedekind dedekind_field_condition_holds)
    modular_valuation_estimates.2.2.2.2.1
    (fun (a : ι) τ => valuation_exponent_1 0 N * modular_torsion_coordinate 0 N a.1 τ) (fun a k => ⟨β a k, m a k⟩) N ex
    (fun g a τ => congrArg _ (IterateUpperBound.modular_valuation_condition_holds_1 0 N g a.1 τ)) σ' l
    (fun a k => Subtype.ext ((e' _ _).symm.trans (IterateUpperBound.polynomial_valuation_condition_holds_1 0 N a.1 s σ _ _ a.2 s.isUnit hs (ex a)
      (by convert ex (l a); ext j; fin_cases j <;> simp [l, D, dotProduct]) k)))
    ⊤ (fun _ _ => trivial) f e' P.τ P'.τ (fun _ => trivial) trivial
    (show modular_discriminant P'.τ = σ (modular_discriminant P.τ) by rw [j_invariant_eq_lambda, j_invariant_eq_lambda, map_pow, h₄])
  have d : (!![s.1, 0; 0, 1] * dist_le_of_rare_residue_error N (g⁻¹).1).det = s := by rw [det_mul, det_reduced_special_linear]; simp
  refine ⟨!![s.1, 0; 0, 1] * dist_le_of_rare_residue_error N (g⁻¹).1, ⟨h₄, h₆, by rw [d]; exact s.isUnit, fun a a0 => ?_⟩, by rwa [d]⟩
  have k := hg (g⁻¹ • (⟨a, a0⟩ : ι))
  simp only [smul_inv_smul] at k
  change σ (_ * modular_torsion_coordinate 0 N a P.τ) = _ * modular_torsion_coordinate 0 N (_ *ᵥ dist_le_of_rare_residue_error N (g⁻¹).1 *ᵥ a) P'.τ at k
  rw [modular_torsion_coordinate_zero, modular_torsion_coordinate_zero, mulVec_mulVec, ← h₄, ← h₆] at k
  simpa [valuation_exponent_1, n₄, h_le_2583, NeZero.ne N, map_ofNat] using k

theorem int_cast_eq_signed_nat_abs {a b : ℤ} (h : ∀ N : ℕ, 1 < N → (a : ZMod N) = b) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h ((b - a).natAbs + 2) (by omega))
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)
  omega

theorem conj : FilteredMatrixExpansion := fun σ P => ⟨by
  obtain ⟨τ, h⟩ := modular_valuation_estimates.1.1 (σ (modular_discriminant P.τ))
  obtain ⟨P', -, k⟩ := exists_conjugate_generating_system h.symm
  exact ⟨P', k⟩, fun P' c h₄ h₆ => ⟨fun X h => by
  have i₄ : σ.symm P'.c₄ = P.c₄ := by simp [← h₄]
  have i₆ : σ.symm P'.c₆ = P.c₆ := by simp [← h₆]
  obtain ⟨X', h', k⟩ := symplectic_similitude_product_transport h i₄ i₆ i₄ i₆
  obtain ⟨n, rfl⟩ := c X' h'
  have s : ∀ N : ℕ, 1 < N → ∃ t : ZMod N, dist_le_of_rare_residue_error N X = t • 1 := fun N exists_symplectic_action_with_shift => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, -⟩ := rel (by simp [← h₄, (map_c_four_cube_ne_c_six_sq c).1]) (by simp [← h₆, (map_c_four_cube_ne_c_six_sq c).2]) i₄ i₆ N exists_symplectic_action_with_shift
    have u := (isUnit_iff_isUnit_det M).2 r.2.2.1
    have e : dist_le_of_rare_residue_error N (n • 1) = (n : ZMod N) • 1 := by
      ext i j; simp only [map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    rcases k N M M exists_symplectic_action_with_shift r r with k | k <;> rw [e] at k
    · exact ⟨n, u.mul_left_cancel (by simpa using k.symm)⟩
    · exact ⟨-n, u.mul_left_cancel (by simpa using (neg_eq_iff_eq_neg.2 k).symm)⟩
  refine ⟨X 0 0, Matrix.ext fun i j => int_cast_eq_signed_nat_abs fun N exists_symplectic_action_with_shift => ?_⟩
  obtain ⟨t, e⟩ := s N exists_symplectic_action_with_shift
  have e := fun i j => congrFun (congrFun e i) j
  simp only [map_apply] at e
  fin_cases i <;> fin_cases j <;> simp [e], rel (map_c_four_cube_ne_c_six_sq c).1 (map_c_four_cube_ne_c_six_sq c).2 h₄ h₆⟩⟩

theorem prescribed_local_factors_mul_1 {Y : matrix_degree_condition_1} {τ₁ τ₂ τ₃ : ℍ} (hX : PrescribedLocalFactors X τ₂ τ₃) (hY : PrescribedLocalFactors Y τ₁ τ₂) : PrescribedLocalFactors (X * Y) τ₁ τ₃ := by
  refine ⟨by rw [det_mul]; exact mul_pos hX.1 hY.1, ?_⟩
  simp only [mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((X 0 0 : ℂ) - X 1 0 * τ₃) * hY.2 + ((Y 1 0 : ℂ) * τ₁ + Y 1 1) * hX.2

theorem non_cm_of_prescribed_local_factors {τ' : ℍ} (c : WithoutComplexMultiplication_1 τ) (h : PrescribedLocalFactors X τ τ') : WithoutComplexMultiplication_1 τ' := fun Y y => by
  have a : PrescribedLocalFactors X.adjugate τ' τ :=
    ⟨by simpa [det_adjugate] using h.1, by simp [adjugate_fin_two]; linear_combination -h.2⟩
  obtain ⟨k, e⟩ := c _ (prescribed_local_factors_mul_1 a (prescribed_local_factors_mul_1 y h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : matrix_degree_condition_1) := by
    have := congrArg (X * · * X.adjugate) e
    simpa only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_comm k] using this
  rw [smul_right_inj h.1.ne'] at e2
  have spe_100 := fun i j => congrFun (congrFun e2 i) j
  refine ⟨Y 0 0, (smul_right_inj h.1.ne').1 ?_⟩
  rw [e2, smul_smul]
  simpa using congrArg (· • (1 : matrix_degree_condition_1)) (spe_100 0 0).symm

theorem weierstrass_residue_condition_1 : elliptic_descent_condition := fun σ P Q P' Q' X c h matrix_difference_condition rational_polynomial_eval => by
  obtain ⟨P₁, eval_annihilator_eq_zero_iff, p₄, p₆⟩ := exists_conjugate_generating_system matrix_difference_condition
  obtain ⟨Q₁, etale_solution_of_mem_span_pow_mul, h_loc_24714, h_arg_903⟩ := exists_conjugate_generating_system rational_polynomial_eval
  obtain ⟨X', h', k⟩ := symplectic_similitude_product_transport h p₄ p₆ h_loc_24714 h_arg_903
  have prime_measure_cutoff := map_c_four_cube_ne_c_six_sq c
  have h_loc_20795 := map_c_four_cube_ne_c_six_sq (non_cm_of_prescribed_local_factors c h)
  have s : ∀ N : ℕ, 1 < N → ∃ M M' : residue_ring_mod_nat N, IsUnit M'.det ∧ M.det = M'.det ∧
      (dist_le_of_rare_residue_error N X' * M = M' * dist_le_of_rare_residue_error N X ∨ dist_le_of_rare_residue_error N X' * M = -(M' * dist_le_of_rare_residue_error N X)) := fun N exists_symplectic_action_with_shift => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, d⟩ := rel prime_measure_cutoff.1 prime_measure_cutoff.2 p₄ p₆ N exists_symplectic_action_with_shift
    obtain ⟨M', r', d'⟩ := rel h_loc_20795.1 h_loc_20795.2 h_loc_24714 h_arg_903 N exists_symplectic_action_with_shift
    exact ⟨M, M', r'.2.2.1, ZMod.val_injective N ((exists_primitive_residue_multiple N).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (d.symm.trans d')), k N M M' exists_symplectic_action_with_shift r r'⟩
  refine ⟨X', eval_annihilator_eq_zero_iff ▸ etale_solution_of_mem_span_pow_mul ▸ h', int_cast_eq_signed_nat_abs fun N exists_symplectic_action_with_shift => ?_, fun pr n Y e => ?_, fun N M M' exists_symplectic_action_with_shift r r' => ?_⟩
  · obtain ⟨M, M', u, d, e⟩ := s N exists_symplectic_action_with_shift
    have pow_100 : ∀ Z : matrix_degree_condition_1, (dist_le_of_rare_residue_error N Z).det = Z.det := fun Z => ((Int.castRingHom (ZMod N)).map_det Z).symm
    refine u.mul_left_cancel ?_
    rcases e with e | e <;> simpa [det_neg, pow_100, d, mul_comm] using congrArg det e
  · by_contra nu
    have n0 : n ≠ 0 := by rintro rfl; simpa [e] using h'.1
    obtain ⟨M, M', u, -, r⟩ := s n.natAbs (by rw [Int.isUnit_iff] at nu; omega)
    have z : dist_le_of_rare_residue_error n.natAbs X' = 0 := by
      ext i j; simp [e, -zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd n n.natAbs).2 (by simp)]
    have z' : dist_le_of_rare_residue_error n.natAbs X = 0 := ((isUnit_iff_isUnit_det M').2 u).mul_left_cancel (by
      rcases r with r | r <;> simpa [z] using r.symm)
    choose Z int_109 using fun i j => Int.natAbs_dvd.1
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) n.natAbs).1 (congrFun (congrFun z' i) j))
    exact nu (pr n (of Z) (Matrix.ext int_109))
  · obtain rfl := ext_of_tau_and_invariants (by simp [← p₄, prime_measure_cutoff.1]) (by simp [← p₆, prime_measure_cutoff.2]) eval_annihilator_eq_zero_iff (p₄.symm.trans r.1) (p₆.symm.trans r.2.1)
    obtain rfl := ext_of_tau_and_invariants (by simp [← h_loc_24714, h_loc_20795.1]) (by simp [← h_arg_903, h_loc_20795.2]) etale_solution_of_mem_span_pow_mul (h_loc_24714.symm.trans r'.1) (h_arg_903.symm.trans r'.2.1)
    exact k N M M' exists_symplectic_action_with_shift r r'

end PrimeValuations.C
