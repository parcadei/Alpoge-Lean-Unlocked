import P.DefinableCoordinateBounds_M01545
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1
open MvPolynomial

theorem finite_polynomial_system_estimate (h1 : scaled_corrections_mem_valuation_subring) (hS : binary_polynomial_valuation_compatibility) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {Y : ℕ} (pair_eq_code_of_equality : f ≠ 0) (hf : ZeroFreePolydisc f Y) :
    ∃ (c : τ → ℕ) (N : ℤ) (Q : Polynomial (MvPolynomial τ ℤ)), N ≠ 0 ∧ (∀ i, 0 < c i ∧ c i ≤ 2 ^ Y) ∧
      Q.natDegree = f.totalDegree ∧ f.totalDegree ≤ Y ∧ Q.coeff f.totalDegree = C N ∧
      (∀ k, ZeroFreePolydisc (Q.coeff k) ((Y + 2) * Y + Y)) ∧ ∀ (L : Type) [Field L] (w : τ → L) (t : L),
        (Q.map (eval_int_mv_polynomial w)).eval t = aeval (fun i => w i + c i * t) f := by
  obtain ⟨c, N, is_compatible_lie_extension, hc, a, b, d⟩ := hS τ f pair_eq_code_of_equality
  have hd := (h1 τ f _ _ hf).1
  refine ⟨c, N, _, is_compatible_lie_extension, fun i => ⟨(hc i).1, ((hc i).2.trans (Nat.succ_le_succ hd)).trans Nat.lt_two_pow_self⟩, a, hd, b,
    fun k => (d _ _ hf k).mono (Nat.le_add_left _ _) ?_, fun L _ w t => eval_affine_line_substitution w c t f⟩
  have : (Y : ℝ) + 2 ≤ 2 ^ (Y + 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := Y + 2)).le
  rw [pow_add _ _ Y, pow_mul]
  gcongr

theorem exists_polynomial_with_coeff {L τ : Type} [Field L] [CharZero L] {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d : ℕ} (w : τ → L)
    {s : L} (hd : q.natDegree = d) (lc : q.coeff d = C N) (is_compatible_lie_extension : N ≠ 0) (s0 : (Polynomial.C s).coeff d = 0) :
    ∃ p : Polynomial L, p.Monic ∧ p.natDegree = d ∧
      (∀ k, p.coeff k = (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L)) ∧
      ∀ t, p.eval t = 0 ↔ (q.map (eval_int_mv_polynomial w)).eval t = s := by
  have n0 : (N : L) ≠ 0 := Int.cast_ne_zero.2 is_compatible_lie_extension
  have co : ∀ k, ((q.map (eval_int_mv_polynomial w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).coeff k =
      (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L) := fun k => by
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_map, eval_int_eq_aeval, Rat.cast_inv, Rat.cast_intCast]
  have le : ((q.map (eval_int_mv_polynomial w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).natDegree ≤ d := by
    refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le
  have c1 := co d
  rw [s0, lc] at c1
  replace c1 := c1.trans (show _ = (1 : L) by simp [n0])
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one d le c1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero le (c1 ▸ one_ne_zero), co, fun t => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (inv_ne_zero n0)

theorem val_rat_cast {σ L F : Type} [Field L] [CharZero L] [Field F] [CharZero F] {T : σ → L} (φ : divisor_section_space_1 T →+* F) (q : ℚ) :
    val φ (q : L) = q := by
  have d0 : (q.den : F) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q : L) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  have := residue_congr_mul φ (rat_cast_mem T q) (natCast_mem _ q.den)
  rw [e, val_int_cast, val_nat_cast] at this
  rw [Rat.cast_def (K := F), this]; field_simp

theorem derivation_submodule_transfer (R : Type) [Field R] (m : ℕ) : ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (_ : IsAlgClosed L)
    (T : Fin m → L), IsTranscendenceBasis R T := by
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin m) R)) (nonZeroDivisors (MvPolynomial (Fin m) R))
  exact ⟨_, _, _, inferInstance, _, ((IsTranscendenceBasis.mvPolynomial (Fin m) R).algebraMap_comp
    (A := FractionRing (MvPolynomial (Fin m) R))).algebraMap_comp
    (A := AlgebraicClosure (FractionRing (MvPolynomial (Fin m) R)))⟩

theorem tangent_finrank_eq_trdeg_of_adjoin_eq_top (h0 : integral_differential_tensor_lattice) {m : ℕ} {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) {X Z : ℕ}
    (hX : 2 ≤ X) (h : Indep S Z) : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L)
      (ev : divisor_section_space_1 T →+* F), ProjectiveImageCriterion S X Z T T ev 1 := by
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := derivation_submodule_transfer ℚ m
    exact ⟨L, _, algebraRat.charZero L, i, T, by convert h; exact Subsingleton.elim _ _⟩
  obtain ⟨ev, exi_115⟩ := (h0 _ L T hT F).1 S
  refine ⟨L, _, _, inferInstance, T, ev, hT, one_pos, Nat.one_le_two_pow, fun i => ?_, exi_115,
    fun j => ⟨MvPolynomial.X j, closed_projective_embedding_mono (zero_free_polydisc_variable j) (by omega), by simp⟩, (algebraic_of_affine_coordinates _ ?_).2, by simpa only [exi_115] using h⟩
  · simpa using (finite_place_sum.exists_complex_lattice_realization (T := T) i).mono (by omega : 1 ≤ X) (one_le_two_pow_1 X)
  · refine ⟨Unit, inferInstance, fun _ => 1, by simp; omega, fun x hx => ⟨fun _ => x, fun _ => ?_, by simp⟩⟩
    rw [range_intermediate_field_map]
    exact mem_valuation_subring_of_mem_adjoin (E := (matrix_submodule T).toSubfield) (fun a => a.2) (Set.range_subset_iff.2 (mem_matrix_submodule T)) hx

theorem integral_lie_realization_map {f : ℕ → ℕ} (h : Int_100 f) : Int_100 fun X => definable_coordinate_bounds (f X) :=
  ((((((Int_100.const 2).mul h).mul h).add h).add (Int_100.const 1)).add (h.mul ((h.mul h).add h))).add h

theorem pow_mul_le_two_pow {ν n Y : ℕ} (h : ν ≤ 2 ^ Y) (h' : n ≤ 2 ^ Y) : ν ^ Y * n ≤ 2 ^ (Y * Y + Y) := by
  rw [pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left h Y) h'
theorem finite_span_pow_mul_and_finrank_le {a b Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : b ≤ 2 ^ Y') : a * b ≤ 2 ^ (Y + Y') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
theorem padic_conjugate_estimate {a Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : Y ≤ Y') : a ≤ 2 ^ Y' := h.trans (Nat.pow_le_pow_right two_pos h')

theorem con_101 (h1 : scaled_corrections_mem_valuation_subring) (hS : binary_polynomial_valuation_compatibility) (h0 : integral_differential_tensor_lattice) (h4 : valuation_absolute_value_bound_2) : ∃ e : ℕ, ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → ZeroFreePolydisc f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (coordinate_values : Fin m → L)
      (ev : divisor_section_space_1 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → ProjectiveImageCriterion S' X Z T coordinate_values ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), ProjectiveImageCriterion S (X ^ e) Z T ξ ev N' := by
  have p2 := Int_100.analytic_at_matrix_of.add Int_100.analytic_at_matrix_of
  obtain ⟨e, he⟩ := ((integral_lie_realization_map p2).add (p2.mul p2)).add ((Int_100.const 8).mul Int_100.analytic_at_matrix_of)
  refine ⟨e, fun m F _ _ _ S f Y pair_eq_code_of_equality hf hS0 => ?_⟩
  obtain ⟨c, N₁, Q, is_compatible_lie_extension, hc, nd, lift_radius, lc, hQ, h_arg_2501⟩ := finite_polynomial_system_estimate h1 hS pair_eq_code_of_equality hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T coordinate_values ev N X Z log_product_ratio_le_matrix_bound h_loc_3287 M => ?_⟩
  have he : definable_coordinate_bounds (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X log_product_ratio_le_matrix_bound
  refine ⟨by omega, ?_⟩
  have total_degree_X_and_coeff_le_one : ∀ i, c i ≤ 2 ^ X := fun i => padic_conjugate_estimate (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have h_loc_2249 : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, wei_121, tez_100⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = coordinate_values j :=
    ⟨Fin.cons 0 fun j => coordinate_values j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have h_loc_2383 : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := finite_span_pow_mul_and_finrank_le M.le (total_degree_X_and_coeff_le_one 0)
  have hw : ∀ i, BoundedAlgebraicInteger T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [wei_121, mul_zero]; exact bounded_algebraic_integer_zero) fun j => by
    rw [Nat.cast_mul, mul_assoc, tez_100]; exact bounded_algebraic_integer_mono (M.hs j) (Nat.le_add_right _ _)
  have exists_homogeneous_auxiliary_family : ∀ i, w i ∈ divisor_section_space_1 T := fun i => mem_section_of_nat_mul_mem h_loc_2383 (hw i).matrix_relation_of_mem
  have valuation_le_pow_of_mem_pow : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [wei_121, place_val_zero]; field_simp; simp) fun j => by
    have := M.eval_eq_quadratic_remainder j
    rw [← tez_100, residue_congr_mul ev (natCast_mem _ _) (exists_homogeneous_auxiliary_family _), val_nat_cast] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, valuation_bound_polynomial_eval⟩ := exists_polynomial_with_coeff w (s := 0) nd lc is_compatible_lie_extension (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, exists_uniform_fixed_space_bounds, ht, filtered_prime_power_condition⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aeval_mem_of_integral_coeffs _ exists_homogeneous_auxiliary_family _) (rat_cast_mem T _)) (by
      have a := h_arg_2501 F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [valuation_le_pow_of_mem_pow] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, residue_congr_mul ev (aeval_mem_of_integral_coeffs _ exists_homogeneous_auxiliary_family _) (rat_cast_mem T _), place_aeval ev exists_homogeneous_auxiliary_family, val_rat_cast, Polynomial.coeff_map, eval_int_eq_aeval]
      ring)
  have hQ' : ∀ k, ZeroFreePolydisc (Q.coeff k) (X + X) := fun k => closed_projective_embedding_mono (hQ k) (by omega)
  have hr := scaled_correction_lift h1 h4 M.basis nd (by omega) lc is_compatible_lie_extension hQ' h_loc_2383 hν hw bounded_algebraic_integer_zero (by simp) ((valuation_bound_polynomial_eval t).1 ht)
  have hA := pow_mul_le_two_pow hν (nat_abs_le_of_constant_bound (lc ▸ hQ' _))
  have exists_preimage_of_mem_degree_zero : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos h_loc_2383 _) (Int.natAbs_pos.2 is_compatible_lie_extension)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA exists_preimage_of_mem_degree_zero
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos h_loc_2383 exists_preimage_of_mem_degree_zero, padic_conjugate_estimate (finite_span_pow_mul_and_finrank_le hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (algebraic_of_affine_coordinates _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact bounded_algebraic_integer_mono (bounded_algebraic_integer_add (Y := definable_coordinate_bounds (X + X) + (X + X) * (X + X) + 4 * X) (bounded_algebraic_integer_mono (bounded_algebraic_integer_mul (bounded_algebraic_integer_nat hA) (hw i)) (by omega))
      (bounded_algebraic_integer_mono (bounded_algebraic_integer_mul (bounded_algebraic_integer_nat (finite_span_pow_mul_and_finrank_le hν (total_degree_X_and_coeff_le_one i))) hr) (by omega))) (by omega)
  · rw [has_value_at_add ev (exists_homogeneous_auxiliary_family i) (mul_mem (natCast_mem _ _) exists_uniform_fixed_space_bounds), residue_congr_mul ev (natCast_mem _ _) exists_uniform_fixed_space_bounds, val_nat_cast, filtered_prime_power_condition, valuation_le_pow_of_mem_pow]
  · obtain ⟨G, hG, h_loc_16674⟩ := M.poly j
    have deformed_anticommutator : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, closed_projective_embedding_mono (zero_free_polydisc_aeval hG fun i => bounded_linear_binomial (total_degree_X_and_coeff_le_one 0) (total_degree_X_and_coeff_le_one i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← h_loc_16674]
    congr 2
    funext i
    simp [wei_121, ← tez_100]
    ring
  · have al : Algebra.IsAlgebraic (matrix_submodule T) L := M.basis.isAlgebraic_field
    have := finite_dimensional_adjoin_finite (K := matrix_submodule T) coordinate_values
    have h_mem_747 : ∀ i, w i ∈ IntermediateField.adjoin (matrix_submodule T) (Set.range coordinate_values) :=
      Fin.cases (wei_121 ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (tez_100 j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := adjoin_bound_of_root (K := IntermediateField.adjoin (matrix_submodule T) (Set.range coordinate_values)) pm.ne_zero (fun k => by
      rw [range_intermediate_field_map, pc]; exact mul_mem (aeval_mem_of_integral_coeffs _ h_mem_747 _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [range_intermediate_field_map] at r1
    refine ((quotient_coordinate_adjoin _).trans r1).mono subset_rfl (mem_valuation_subring_of_mem_adjoin (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (matrix_submodule T) (Set.range coordinate_values))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, h_mem_747 i⟩ : IntermediateField.adjoin (matrix_submodule T) (Set.range coordinate_values)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))

theorem semiconj_complexify_pow (h1 : scaled_corrections_mem_valuation_subring) (hS : binary_polynomial_valuation_compatibility) (h0 : integral_differential_tensor_lattice) (h4 : valuation_absolute_value_bound_2) : exists_projective_image_with_power_bound := by
  obtain ⟨e, st⟩ := con_101 h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, fun F _ _ _ S P BinaryPolynomial_1 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top h0 S (Z := P ^ C) BinaryPolynomial_1 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', ih⟩ := ih (e * C)
    have period_field_value : Int_100 fun P => P ^ C := ⟨C, fun _ _ => le_rfl⟩
    obtain ⟨a, ha⟩ := (((period_field_value.add (Int_100.const 2)).mul period_field_value).add period_field_value).add Int_100.analytic_at_matrix_of
    refine ⟨a * C' * e + 1, fun F _ _ _ S P BinaryPolynomial_1 => ?_⟩
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top h0 S BinaryPolynomial_1 h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, pair_eq_code_of_equality⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ pair_eq_code_of_equality hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P BinaryPolynomial_1
    obtain ⟨r, X, L, _, _, _, T, coordinate_values, ev, N, matrix_map_mul_1, homogeneous_component_function, MatrixNorm_1, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨h_loc_5076, ξ, N', M'⟩ := st _ L T coordinate_values ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left MatrixNorm_1 e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
end SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1
