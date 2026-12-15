import P.ExistsBoundedLocalIdealExpansion_M32133

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1
open Polynomial

variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem ist_100 (Y : ℕ) : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
theorem has_normalized_inverse_data.add {x y : ℝ} {a : ℕ} (h : has_normalized_inverse_data x a) (h' : has_normalized_inverse_data y a) : has_normalized_inverse_data (x + y) (a + 1) :=
  ⟨add_nonneg h.1 h'.1, by rw [pow_succ]; linarith [h.2, h'.2]⟩
theorem has_normalized_inverse_data.mono {x : ℝ} {a b : ℕ} (h : has_normalized_inverse_data x a) (l : a ≤ b) : has_normalized_inverse_data x b := ⟨h.1, h.le l⟩
theorem has_normalized_inverse_data.reindex_bounded_family {m Y : ℕ} (h : m ≤ 2 ^ Y) : has_normalized_inverse_data m Y := ⟨by positivity, by exact_mod_cast h⟩

theorem mem_of_nat_mul_mem {N : ℤ} (hN : N ≠ 0) {a : L} (h : N * a ∈ divisor_section_space_1 T) : a ∈ divisor_section_space_1 T := by
  have := mul_mem (rat_cast_mem T (N : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hN)] at this
theorem mem_divisor_space_of_nat_mul_mem {N : ℕ} (hN : 0 < N) {a : L} (h : N * a ∈ divisor_section_space_1 T) : a ∈ divisor_section_space_1 T :=
  mem_of_nat_mul_mem (N := N) (by omega) (by simpa using h)

theorem valuation_aeval_le {A : Subring L} (φ : A →+* ℂ) {N : ℕ} (hN : 0 < N) {a : L} (ha : a ∈ A) :
    ‖val φ a‖ ≤ ‖val φ (N * a)‖ := by
  rw [residue_congr_mul φ (natCast_mem _ N) ha, val_nat_cast, norm_mul, Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hN)

theorem eval_weighted_homogeneous_scale {b : τ → L} {N D E : ℕ} {B W : ℝ} (hN : 0 < N) (hW : 1 ≤ W) (hb : ∀ i, finite_place_sum T (N * b i) E W) {a : L}
    (h1 : ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (b i) ≤ γ) → O.valuation a ≤ γ ^ D)
    (h2 : GradedFractionGenerators (divisor_section_space_1 T) b a D B) : finite_place_sum T ((N ^ D : ℕ) * a) (E * D) (N ^ D * (B * W ^ D)) := by
  have ha : ((N ^ D : ℕ) : L) * a ∈ mem_valuation_subring_of_over T := mem_valuation_intersection_iff.2 fun O hO => by
    have vp : 0 < O.valuation N := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hN.ne'))
    have := h1 O _ ((one_le_inv₀ vp).2 (valuation_nat_le_one _ N)) fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ vp, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (mem_valuation_intersection_iff.1 (hb i).1 O hO)
    rw [← O.valuation_le_one_iff, Nat.cast_pow, map_mul, map_pow]
    exact (mul_le_mul' le_rfl this).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ vp.ne', one_pow])
  refine ⟨ha, fun φ ρ r1 r2 => ?_⟩
  have := h2 φ (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ r1)) fun i =>
    (valuation_aeval_le φ hN (mem_divisor_space_of_nat_mul_mem hN (hb i).matrix_relation_of_mem)).trans ((hb i).2 φ ρ r1 r2)
  rw [residue_congr_mul φ (natCast_mem _ _) (mem_divisor_space_of_nat_mul_mem (pow_pos hN D) (mem_field_of_mem_valuation_set ha)), val_nat_cast, norm_mul, Complex.norm_natCast,
    Nat.cast_pow, mul_assoc, mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem finite_place_sum_of_polynomial_relation {ν : ℤ} (hν : ν ≠ 0) {V : L} {c : ℕ → L} {d D : ℕ} {B : ℝ} (hB : 1 ≤ B) (hc : ∀ k, finite_place_sum T (c k) D B)
    (h : ∑ k ∈ Finset.range d, c k * V ^ k + ν * V ^ d = 0) : finite_place_sum T (ν.natAbs * V) D (ν.natAbs * (d * B)) := by
  have n0 : (ν : L) ≠ 0 := Int.cast_ne_zero.2 hν
  have h1 : ν * V ∈ mem_valuation_subring_of_over T := mem_valuation_intersection_iff.2 fun O hO => by
    rcases O.mem_or_inv_mem V with l | l
    · exact mul_mem (intCast_mem _ _) l
    by_cases vanish_of_mul_vec_eq_zero : V = 0
    · simp [vanish_of_mul_vec_eq_zero]
    obtain rfl | ⟨m, rfl⟩ := d.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, d = m + 1)
    · simp [hν] at h
    have e : ν * V = -∑ k ∈ Finset.range (m + 1), c k * V⁻¹ ^ (m - k) := by
      apply mul_right_cancel₀ (pow_ne_zero m vanish_of_mul_vec_eq_zero)
      rw [mul_assoc, ← pow_succ', ← neg_eq_of_add_eq_zero_right h, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [Nat.add_sub_cancel_left, inv_pow]; field_simp; ring
    rw [e]; exact neg_mem (sum_mem fun k _ => mul_mem (mem_valuation_intersection_iff.1 (hc k).1 O hO) (pow_mem l _))
  have hV := mem_of_nat_mul_mem hν (mem_field_of_mem_valuation_set h1)
  refine ⟨?_, fun φ ρ r1 r2 => ?_⟩
  · rw [Nat.cast_natAbs]
    rcases abs_choice ν with e | e <;> rw [e]
    exacts [h1, by simpa using neg_mem h1]
  have n1 : (ν : ℂ) ≠ 0 := Int.cast_ne_zero.2 hν
  have := congrArg (val φ) h
  rw [place_val_zero, has_value_at_add φ (sum_mem fun k _ => mul_mem (hc k).matrix_relation_of_mem (pow_mem hV k)) (mul_mem (intCast_mem _ _) (pow_mem hV d)),
    place_val_linear_combination φ _ fun k _ => mul_mem (hc k).matrix_relation_of_mem (pow_mem hV k), residue_congr_mul φ (intCast_mem _ _) (pow_mem hV d)] at this
  simp only [residue_congr_mul φ (hc _).matrix_relation_of_mem (pow_mem hV _), valuation_bound_of_curve_expansion φ hV, val_int_cast] at this
  have hb := norm_root_le_of_coeff_bound_1 (x := val φ V) (c := fun k => (ν : ℂ)⁻¹ * val φ (c k)) (n := d) hB (one_le_pow₀ r1 (n := D)) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left this]; field_simp; ring) fun k hk => by
      have : (1 : ℝ) ≤ ‖(ν : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hν
      rw [norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ this)).trans (((hc k).2 φ ρ r1 r2).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ r1) (by omega)) (by linarith)))
  rw [residue_congr_mul φ (natCast_mem _ _) hV, val_nat_cast, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem eval_polynomial_linear_substitution {F : Type} [Field F] (c : τ → ℕ) (P : MvPolynomial τ ℤ) (b : τ → F) (V : F) :
    (MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (c i : ℤ)) * X) P :
      (MvPolynomial τ ℤ)[X]).eval₂ (eval_int_mv_polynomial b) V = MvPolynomial.aeval (fun i => b i + c i * V) P := by
  refine (MvPolynomial.map_aeval _ (eval₂RingHom (eval_int_mv_polynomial b) V) P).trans ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

theorem con_101 (p1 : scaled_corrections_mem_valuation_subring) [Fintype τ] {b : τ → L} {c : τ → ℕ} {N X d : ℕ} {ν : ℤ} {Q : (MvPolynomial τ ℤ)[X]} {V z : L}
    (hX : 2 ≤ X) (hN : 0 < N) (hN' : N ≤ 2 ^ X) (hb : ∀ i, finite_place_sum T (N * b i) X (2 ^ X)) (hc : ∀ i, c i ≤ X) (hν : ν ≠ 0)
    (d0 : 0 < d) (dX : d ≤ X) (hd : Q.natDegree = d) (hl : Q.coeff d = MvPolynomial.C ν)
    (hQ : ∀ k, ClosedProjectiveEmbedding (Q.coeff k) X (2 ^ X)) (hz : finite_place_sum T z X (2 ^ X)) (e : Q.eval₂ (eval_int_mv_polynomial b) V = z) :
    ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (8 * (X * X)) ∧ ∀ i, finite_place_sum T (N' * (b i + c i * V)) (8 * (X * X)) (2 ^ (8 * (X * X))) := by
  have indexed_univariate_polynomial : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX
  have bN := has_normalized_inverse_data.reindex_bounded_family hN'
  have point_pair_value : has_normalized_inverse_data ν.natAbs X := ⟨by positivity, by
    have := (hl ▸ hQ d) 0 1 le_rfl (by simp)
    simpa [Nat.cast_natAbs] using this⟩
  have s1 : ∀ k, finite_place_sum T ((N ^ X : ℕ) * eval_int_mv_polynomial b (Q.coeff k)) (X * X) (2 ^ (3 * (X * X))) := fun k =>
    (eval_weighted_homogeneous_scale hN (ist_100 X) hb (fun O γ g1 g2 => valuation_eval_le_pow_1 g1 g2 (p1 _ _ _ _ (hQ k)).1) fun φ ρ r1 r2 => by
      rw [eval_int_eq_aeval, place_aeval φ fun i => mem_divisor_space_of_nat_mul_mem hN (hb i).matrix_relation_of_mem]; exact hQ k _ ρ r1 r2).mono le_rfl
      (((bN.pow le_rfl).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).pow le_rfl))).le (by omega))
  have s2 : finite_place_sum T ((N ^ X : ℕ) * z) (X * X) (2 ^ (3 * (X * X))) := ((finite_place_sum.natCast _).mul hz).mono (by omega) (by
    rw [Nat.cast_pow]; exact ((bN.pow le_rfl).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X)).le (by omega))
  have mul_vec_eq_zero_of_det_ne_zero := finite_place_sum_of_polynomial_relation (T := T) (ν := ν * (N ^ X : ℕ)) (mul_ne_zero hν (by positivity)) (V := V) (d := d) (D := X * X)
    (c := fun k => (N ^ X : ℕ) * eval_int_mv_polynomial b (Q.coeff k) - if k = 0 then (N ^ X : ℕ) * z else 0) (ist_100 (3 * (X * X) + 1))
    (fun k => ((s1 k).fg_adjoin_and_is_transcendence_basis (B' := 2 ^ (3 * (X * X))) (by split_ifs; exacts [s2, finite_place_sum.exists_bounded_local_ideal_expansion (by positivity)])).mono le_rfl
      ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).add (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _)).2) (by
      rw [eval₂_eq_sum_range, hd, Finset.sum_range_succ, hl] at e
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, d0, if_true,
        mul_assoc, ← Finset.mul_sum]
      rw [← e]; simp; ring)
  set n := (ν * (N ^ X : ℕ)).natAbs
  have recursive_bound_iff_norm_le : has_normalized_inverse_data n (X + X * X) := by
    rw [show n = ν.natAbs * N ^ X by simp [n, Int.natAbs_mul, Int.natAbs_pow], Nat.cast_mul, Nat.cast_pow]
    exact point_pair_value.mul (bN.pow le_rfl)
  refine ⟨n * N, Nat.mul_pos (Int.natAbs_pos.2 (mul_ne_zero hν (by positivity))) hN, by
    exact_mod_cast (recursive_bound_iff_norm_le.mul bN).le (b := 8 * (X * X)) (by omega), fun i => ?_⟩
  have := ((((finite_place_sum.natCast n).mul (hb i)).mono (D' := 0 + 0 + X * X) (by omega) le_rfl).add
    (((finite_place_sum.natCast N).mul (finite_place_sum.natCast (c i))).mul mul_vec_eq_zero_of_det_ne_zero)).mono (D' := 8 * (X * X)) (by omega)
    ((((recursive_bound_iff_norm_le.mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X)).mono (b := 7 * (X * X)) (by omega)).add (((bN.mul (has_normalized_inverse_data.linear_differential_operator_identity (hc i))).mul
      (recursive_bound_iff_norm_le.mul ((has_normalized_inverse_data.linear_differential_operator_identity dX).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _)))).mono (by omega))).le (b := 8 * (X * X)) (by omega))
  convert this using 1
  push_cast; ring

theorem span_image_injective_comp {ξ : τ → L} {A : IntermediateField ℚ L} (h : A ≤ matrix_submodule ξ) :
    Module.finrank A (IntermediateField.adjoin A (Set.range ξ)) = A.relfinrank (matrix_submodule ξ) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, IntermediateField.extendScalars_adjoin]

theorem algebraic_of_affine_coordinates {ξ b : τ → L} {c : τ → ℕ} {A : IntermediateField ℚ L} (h : A ≤ matrix_submodule ξ) {V : L} (hV : V ∈ matrix_submodule ξ)
    (hb : ∀ i, b i ∈ A) (e : ∀ i, ξ i = b i + c i * V) {p : L[X]} (p0 : p ≠ 0) (hp : ∀ k, p.coeff k ∈ A)
    (hr : p.eval V = 0) : A.relfinrank (matrix_submodule ξ) ≤ p.natDegree := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap A L) p).1 ((lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hp k⟩, rfl⟩)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [eval_map_algebraMap] at hr
  have e' : IntermediateField.extendScalars h = IntermediateField.adjoin A {V} := by
    refine le_antisymm ?_ (IntermediateField.adjoin_simple_le_iff.2 hV)
    rw [IntermediateField.extendScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [e]
    exact add_mem (IntermediateField.algebraMap_mem _ (⟨_, hb i⟩ : A))
      (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ V))
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, e', natDegree_map,
    IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral ⟨q, q0, hr⟩)]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hr) q0

theorem generated_field_le_of_mem {A : IntermediateField ℚ L} (h : ∀ i, T i ∈ A) : matrix_submodule T ≤ A :=
  IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h)

theorem is_algebraic_of_mul_le_span_pow {A B : IntermediateField ℚ L} [Algebra.IsAlgebraic A L]
    (h : A ≤ (algebraicClosure B L).restrictScalars ℚ) : Algebra.IsAlgebraic B L :=
  ⟨fun a => IsIntegral.isAlgebraic ((is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap B L)).2 fun O hO =>
    (is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap A L)).1 (Algebra.IsIntegral.isIntegral (R := A) a) O fun x =>
      (is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap B L)).1 (mem_algebraicClosure_iff'.1 (h x.2)) O hO)⟩

theorem prime_condition_change_point [Finite σ] {T' : σ → L} (hT : IsTranscendenceBasis ℚ T) (h : ∀ i, T i ∈ divisor_section_space_1 T') :
    IsTranscendenceBasis ℚ T' := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (matrix_submodule T') L := is_algebraic_of_mul_le_span_pow (A := matrix_submodule T) (generated_field_le_of_mem fun i => mem_algebraicClosure_iff'.2
    ((is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap (matrix_submodule T') L)).2 fun O hO => mem_iff_forall_valuation_subrings.1 (h i) O (fun i => hO ⟨_, mem_matrix_submodule T' i⟩)
      fun q => hO ⟨_, SubfieldClass.ratCast_mem _ q⟩))
  have := (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ T' hT.cardinalMk_eq_trdeg.le

theorem polynomial_condition_of_field_hypotheses (p1 : scaled_corrections_mem_valuation_subring) (sh : binary_polynomial_valuation_compatibility) (h3 : binary_cubic_covariant) (abv_100 : binary_polynomial_absolute_value_condition) (semiconj_complexify_pow : exists_projective_image_with_power_bound) : valuation_absolute_value_condition := by
  intro m C
  let transformed_component : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let spec_sup_to_inverse : ℕ → ℕ := fun X => 8 * (transformed_component X * transformed_component X)
  obtain ⟨c, hc⟩ : Int_100 fun X => 4 * (spec_sup_to_inverse X * X) + 4 * (X * transformed_component X) + 4 * transformed_component X := by
    have indexed_univariate_polynomial := Int_100.analytic_at_matrix_of.mul Int_100.analytic_at_matrix_of
    have extend_rational_matrix_algebra : Int_100 transformed_component := (((((indexed_univariate_polynomial.add (Int_100.const 2)).mul indexed_univariate_polynomial).add ((Int_100.analytic_at_matrix_of.add (Int_100.const 1)).mul Int_100.analytic_at_matrix_of)).add indexed_univariate_polynomial).add
      Int_100.analytic_at_matrix_of).add (Int_100.const 3)
    exact (((Int_100.const 4).mul (((Int_100.const 8).mul (extend_rational_matrix_algebra.mul extend_rational_matrix_algebra)).mul Int_100.analytic_at_matrix_of)).add ((Int_100.const 4).mul (Int_100.analytic_at_matrix_of.mul extend_rational_matrix_algebra))).add
      ((Int_100.const 4).mul extend_rational_matrix_algebra)
  obtain ⟨C', semiconj_complexify_pow⟩ := semiconj_complexify_pow m (c * (C + 1))
  refine ⟨C' * c, ?_⟩
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, matrix_map_mul_1, homogeneous_component_function, MatrixNorm_1, M⟩ := semiconj_complexify_pow F S P hP
  have hc : 4 * (spec_sup_to_inverse X * X) + 4 * (X * transformed_component X) + 4 * transformed_component X ≤ X ^ c := hc X (by omega)
  have weierstrass_aux_coordinates : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left MatrixNorm_1 c
  have hA : transformed_component X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : spec_sup_to_inverse X = 8 * (transformed_component X * transformed_component X) := rfl
  generalize transformed_component X = A at *
  have := M.basis.isAlgebraic_field
  choose IndependentResidueFamily product_coordinate_model_of_automorphic_norm h_loc_16674 using M.poly
  have h_mem_1825 : ∀ i, ξ i ∈ divisor_section_space_1 T := fun i => mem_divisor_space_of_nat_mul_mem M.pos (M.hs i).matrix_relation_of_mem
  have : FiniteDimensional (matrix_submodule T) (IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : finrank_adjoin_le_card_of_galois_labels T (N * ξ i₀) ≤ X := (minpoly_degree_le_finrank (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (matrix_submodule T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, valuation_bound_polynomial_eval, zero_free_polydisc_iff_ring_bifiltration⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have zero_free_polydisc_iff_ring_bifiltration : ∀ k, ClosedProjectiveEmbedding (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (zero_free_polydisc_iff_ring_bifiltration X _ (ist_100 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((has_normalized_inverse_data.exists_rescaled_parameter_bounds X).pow dg).2
  have period_function_space : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) valuation_bound_polynomial_eval
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.eval_eq_quadratic_remainder, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), place_val_zero])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval IndependentResidueFamily f) = eval_int_mv_polynomial T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [h_loc_16674]; rfl
  have bN := has_normalized_inverse_data.reindex_bounded_family M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, complex_auxiliary_function_1⟩ : ∃ Q, ClosedProjectiveEmbedding Q (X ^ c) (2 ^ X ^ c) ∧ eval_int_mv_polynomial T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have finite_sequence_average : ∀ n : ℤ, n.natAbs = N → ClosedProjectiveEmbedding (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (ClosedProjectiveEmbedding.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval IndependentResidueFamily (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((finite_sequence_average _ (by simp)).mul (ClosedProjectiveEmbedding.pol_100 _ fun k hk =>
        ((zero_free_polydisc_iff_ring_bifiltration (k + 1)).comp (ist_100 X) product_coordinate_model_of_automorphic_norm).mul ((((finite_sequence_average _ (by simp)).mul (ClosedProjectiveEmbedding.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).mul ((has_normalized_inverse_data.linear_differential_operator_identity (Finset.card_range X).le).mul (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).pow le_rfl)).mul
        (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (eval_int_mv_polynomial T) (N * ξ i₀) = 0 := by rw [← eval_map, valuation_bound_polynomial_eval, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have zero_free_polydisc_zero_iff := zero_free_polydisc_iff_ring_bifiltration 0
  generalize p.coeff 0 = G at period_function_space complex_auxiliary_function_1 zero_free_polydisc_zero_iff
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => period_function_space (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ zero_free_polydisc_zero_iff : ClosedProjectiveEmbedding (MvPolynomial.C g) _ _).mono le_rfl ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) complex_auxiliary_function_1
      rw [hg, residue_congr_mul ev (h_mem_1825 _) (aeval_mem_of_integral_coeffs _ h_mem_1825 Q), place_aeval ev h_mem_1825] at this
      simpa [M.eval_eq_quadratic_remainder] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, h_loc_2383, he, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := sh _ G period_function_space
  have bounded_relation_complexity_comp := (p1 _ _ _ _ zero_free_polydisc_zero_iff).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have residue_fiber_transform : ∀ j, ClosedProjectiveEmbedding (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), ClosedProjectiveEmbedding (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((ClosedProjectiveEmbedding.C _).mul (ClosedProjectiveEmbedding.X k)).mono (by omega) (by simpa using (has_normalized_inverse_data.linear_differential_operator_identity ((he i).2.trans (Nat.succ_le_succ bounded_relation_complexity_comp))).2)
    exact Fin.cases (zero_free_polydisc_zero_iff.mono (by omega) ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).le (by omega))) fun j =>
      ((this _ _).fg_adjoin_and_is_transcendence_basis (this _ _)).mono le_rfl (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).add (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => eval_int_mv_polynomial T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have polynomial_eval_at_point := eval_polynomial_linear_substitution e G b (T 0 / e 0)
  simp only [← eT] at polynomial_eval_at_point
  change _ = T' 0 at polynomial_eval_at_point
  obtain ⟨N', n0, n1, power_growth_estimate_of_le_pow⟩ := con_101 (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using finite_place_sum.exists_bounded_local_ideal_expansion (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (finite_place_sum.exists_complex_lattice_realization (T := T') j.succ).mono (by omega) (ist_100 A))
    (fun i => (he i).2.trans (by omega)) h_loc_2383 (Nat.pos_of_ne_zero d0) (by omega) bracket_quadratic_form_le definable_formula_exists_arrays (fun k => (eva_104 _ _ zero_free_polydisc_zero_iff k).mono
      (by omega) (by
        have := (((has_normalized_inverse_data.linear_differential_operator_identity (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((finite_place_sum.exists_complex_lattice_realization 0).mono (by omega) (ist_100 A)) polynomial_eval_at_point
  simp only [← eT, ← hB] at n1 power_growth_estimate_of_le_pow
  have root_coroot_compatibility_3 : ∀ i, T i ∈ divisor_section_space_1 T' := fun i => mem_divisor_space_of_nat_mul_mem n0 (power_growth_estimate_of_le_pow i).matrix_relation_of_mem
  have eA : divisor_section_space_1 T' = divisor_section_space_1 T := le_antisymm
    (fun a ha => mem_iff_forall_valuation_subrings.2 fun O h1 h2 => mem_iff_forall_valuation_subrings.1 ha O (fun j => aeval_mem_of_integral_coeffs O h1 _) h2)
    fun a ha => mem_iff_forall_valuation_subrings.2 fun O h1 h2 => mem_iff_forall_valuation_subrings.1 ha O (fun j => mem_iff_forall_valuation_subrings.1 (root_coroot_compatibility_3 j) O h1 h2) h2
  have bs := prime_condition_change_point M.basis root_coroot_compatibility_3
  obtain ⟨eval_sum_eq_zero_map, exi_115⟩ : ∃ eval_sum_eq_zero_map : divisor_section_space_1 T' →+* F, ∀ a, val eval_sum_eq_zero_map a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have shifted_commutator_sandwich_eq_zero : matrix_submodule T' ≤ matrix_submodule T := generated_field_le_of_mem fun j => aeval_mem_of_integral_coeffs _ (mem_matrix_submodule T) _
  have mul_106 : matrix_submodule T ≤ matrix_submodule ξ := generated_field_le_of_mem fun j => h_loc_16674 j ▸ aeval_mem_of_integral_coeffs _ (mem_matrix_submodule ξ) _
  have augmented_witt_coordinate : ∀ i, b i ∈ matrix_submodule T' := Fin.cases (zero_mem _) fun j => div_mem (mem_matrix_submodule T' _) (natCast_mem _ _)
  have bN' := has_normalized_inverse_data.reindex_bounded_family n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, eval_sum_eq_zero_map, N' ^ X * N, matrix_map_mul_1, by omega, weierstrass_aux_coordinates, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (exi_115 _).trans (M.eval_eq_quadratic_remainder i), fun j => ⟨_, ((residue_fiber_transform j).comp (ist_100 X) product_coordinate_model_of_automorphic_norm).mono (by omega)
      (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets A).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, complex_auxiliary_function_1⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (eval_weighted_homogeneous_scale n0 (ist_100 _) power_growth_estimate_of_le_pow ((abv_100 _ L T M.basis _ X _ (ist_100 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).pow le_rfl))).le (by omega))
  · have r1 := algebraic_of_affine_coordinates shifted_commutator_sandwich_eq_zero (div_mem (mem_matrix_submodule T 0) (natCast_mem _ (e 0))) augmented_witt_coordinate eT (p := map (eval_int_mv_polynomial b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, definable_formula_exists_arrays, coeff_C_of_ne_zero d0] at this
        simp [h_loc_2383] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aeval_mem_of_integral_coeffs _ augmented_witt_coordinate _) (by split_ifs; exacts [mem_matrix_submodule T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans polynomial_eval_at_point).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [span_image_injective_comp mul_106] at r2
    rw [span_image_injective_comp (shifted_commutator_sandwich_eq_zero.trans mul_106), ← IntermediateField.relfinrank_mul_relfinrank shifted_commutator_sandwich_eq_zero mul_106, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (bracket_quadratic_form_le.trans_le bounded_relation_complexity_comp)))).trans (by omega)
  · have map_zeta_ratio_inv_action : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at map_zeta_ratio_inv_action
    have := M.indep _ ((sf.comp (ist_100 A) residue_fiber_transform).mono (by omega) (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [exi_115]
      simp only [T', eval_int_eq_aeval, place_aeval ev (coordinate_mem_generated T)])
    refine eval_int_mv_polynomial_injective bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)

end SiegelGeometry.scalar_extension_condition_1
