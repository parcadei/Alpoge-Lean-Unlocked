module
public import P.ThetaBoundOfReducedPeriods_M60081
public import P.ExistsBoundedIntegerKernelGenerators_M89132
public import P.PowDvdOfMemSupSpan_M37672
public import P.ModularPolynomialConditionHolds_M39187
public import P.PoleSumLeLogHeight_M31878

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module
open scoped MatrixGroups Classical

namespace PrimeValuations.G
noncomputable section

variable {τ τ' τ'' : ℍ} {X X' : matrix_degree_condition_1} {p : ℕ}

theorem exists_differential_generating_system_1 (τ : ℍ) : ∃ P : DifferentialGeneratingSystem, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (upper_half_plane_value τ) (n := 6) (by norm_num)
  ⟨⟨τ, u, h⟩, rfl⟩

theorem discriminant_eq_c_four_cube (P : DifferentialGeneratingSystem) : modular_discriminant P.τ = P.c₄ ^ 3 := by
  rw [← modular_polynomial_condition_holds, modular_value_1, DifferentialGeneratingSystem.c₄, div_pow, ← pow_mul, P.scaled_ball_mean_le_integral]

theorem without_cm_of_prescribed_local_factors (c : WithoutComplexMultiplication_1 τ) (h : PrescribedLocalFactors X τ τ') : WithoutComplexMultiplication_1 τ' := by
  intro Y hY
  obtain ⟨k, hk⟩ := c _ (H.prescribed_local_factors_mul_1 (H.off_diag_pair_le_neg_one h) (H.prescribed_local_factors_mul_1 hY h))
  have d := h.1.ne'
  have e := congrArg (fun A ↦ X * A * X.adjugate) hk
  simp only [← mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at e
  simp only [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one] at e
  have f (i j) : X.det * (X.det * Y i j) = k * (X.det * (1 : matrix_degree_condition_1) i j) := congrFun₂ e i j
  have a := f 0 0
  have b := f 1 1
  have a' := f 0 1
  have b' := f 1 0
  simp [d] at a b a' b'
  have : Y 1 1 = Y 0 0 := mul_left_cancel₀ d (mul_left_cancel₀ d (b.trans a.symm))
  refine ⟨Y 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [*]

theorem hecke_representative_spec_1 (hp : p.Prime) (B : Option (Fin p)) (τ : ℍ) :
    PrescribedLocalFactors (hecke_representative p B) τ (hecke_translate p B τ) ∧ (hecke_representative p B).det = p := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have := τ.im_pos
  cases B with
  | none =>
    refine ⟨⟨by simpa [hecke_representative] using hp.pos, ?_⟩, by simp [hecke_representative]⟩
    rw [hecke_translate, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [hecke_representative]
  | some k =>
    refine ⟨⟨by simpa [hecke_representative] using hp.pos, ?_⟩, by simp [hecke_representative]⟩
    rw [hecke_translate, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [hecke_representative]
    field_simp

theorem exists_hecke_translate_discriminant (hp : p.Prime) (h : PrescribedLocalFactors X τ τ') (d : X.det = p) : ∃ B, modular_discriminant (hecke_translate p B τ) = modular_discriminant τ' := by
  obtain ⟨γ, x, hx, e⟩ := PolynomialMinor.coe_smul_hecke_action X h.1
  rw [d, Int.toNat_natCast] at hx
  have e1 := e τ
  have n : (X 1 0 * τ + X 1 1 : ℂ) ≠ 0 := fun n ↦ UpperHalfPlane.ne_zero _ (by rw [e1, n, div_zero])
  rw [h.2, mul_div_cancel_left₀ _ n] at e1
  have e2 : modular_discriminant (PolynomialMinor.hecke_action x τ) = modular_discriminant τ' := by
    rw [← UpperHalfPlane.ext e1]
    exact (ModularForm.modular_value_smul _ _).symm
  have := product_hecke_translates hp (fun t ↦ modular_discriminant t - modular_discriminant τ') τ
  rw [Finset.prod_eq_zero hx (sub_eq_zero.2 e2), Finset.prod_eq_zero_iff] at this
  obtain ⟨B, -, hB⟩ := this
  exact ⟨B, sub_eq_zero.1 hB⟩

theorem modular_discriminant_eq_of_local_factors (hp : p.Prime) (h : PrescribedLocalFactors X τ τ') (d : X.det = p) (h' : PrescribedLocalFactors X' τ τ'') (d' : X'.det = p)
    {M : residue_ring_mod_nat p} (e : dist_le_of_rare_residue_error p X' = M * dist_le_of_rare_residue_error p X) : modular_discriminant τ'' = modular_discriminant τ' := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have z : dist_le_of_rare_residue_error p (X' * X.adjugate) = 0 := by
    rw [H.reduce_prime_pow_mul, H.residue_transform_adjugate, e, mul_assoc, mul_adjugate, H.det_approx_eq, d]
    simp
  have map_zeta_ratio_inv_action (i j) : (p : ℤ) ∣ (X' * X.adjugate) i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ z i j)
  choose g hg using map_zeta_ratio_inv_action
  have determinant_product_equations_of_fintype : X' * X.adjugate = (p : ℤ) • Matrix.of g := by
    ext i j
    exact hg i j
  have unit_equation_ratio_height_le : (Matrix.of g).det = 1 := by
    have := congrArg det determinant_product_equations_of_fintype
    rw [det_mul, det_adjugate, det_smul, d, d', Fintype.card_fin] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 p0) (by linear_combination -this)
  have c := H.prescribed_local_factors_mul_1 h' (H.off_diag_pair_le_neg_one h)
  rw [determinant_product_equations_of_fintype, H.prescribed_local_factors_smul_iff p0] at c
  rw [H.prescribed_local_factors_unique c (H.prescribed_local_factors_smul_2 ⟨_, unit_equation_ratio_height_le⟩ τ')]
  exact ModularForm.modular_value_smul _ _

def AdmissibleSubobjectAction (τ : ℍ) (σ : RingAut ℂ) (M : residue_ring_mod_nat p) : Prop := ∀ X τ', PrescribedLocalFactors X τ τ' → X.det = p →
  ∃ X' τ'' M', PrescribedLocalFactors X' τ τ'' ∧ X'.det = p ∧ σ (modular_discriminant τ') = modular_discriminant τ'' ∧ dist_le_of_rare_residue_error p X' * M = M' * dist_le_of_rare_residue_error p X

theorem tensor_action_pow {σ : RingAut ℂ} {M : residue_ring_mod_nat p} (h : AdmissibleSubobjectAction τ σ M) (n : ℕ) : AdmissibleSubobjectAction τ (σ ^ n) (M ^ n) := by
  induction n with
  | zero => exact fun X τ' a b ↦ ⟨X, τ', 1, a, b, rfl, by simp⟩
  | succ n ih =>
    intro X τ' a b
    obtain ⟨exists_minor_with_bounded_coordinates_1, t1, FreeGradedGenerators, a1, evr_100, c1, d1⟩ := h X τ' a b
    obtain ⟨log_product_ratio_le_matrix_bound, t2, M2, a2, blm_100, c2, d2⟩ := ih exists_minor_with_bounded_coordinates_1 t1 a1 evr_100
    refine ⟨log_product_ratio_le_matrix_bound, t2, M2 * FreeGradedGenerators, a2, blm_100, by rw [pow_succ, ← c2, ← c1]; rfl, ?_⟩
    rw [pow_succ, ← mul_assoc, d2, mul_assoc, d1, mul_assoc]

theorem upper_half_plane_action_of_period_eq [Fact p.Prime] (hC : FilteredMatrixExpansion) (hI : elliptic_descent_condition) {σ : RingAut ℂ} {P P' : DifferentialGeneratingSystem} {M : residue_ring_mod_nat p} (c : WithoutComplexMultiplication_1 P.τ)
    (e : P'.τ = P.τ) (r : Bou_100 σ P P' p M) : AdmissibleSubobjectAction P.τ σ M := by
  intro X τ' a b
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨Q, rfl⟩ := exists_differential_generating_system_1 τ'
  obtain ⟨⟨Q', bracket_quadratic_form_le, definable_formula_exists_arrays⟩, q⟩ := hC σ Q
  obtain ⟨M', r', -⟩ := (q Q' (without_cm_of_prescribed_local_factors c a) bracket_quadratic_form_le definable_formula_exists_arrays).2 p p1
  have automorphy_factor_ne_zero_of_iso : σ (modular_discriminant Q.τ) = modular_discriminant Q'.τ := by rw [discriminant_eq_c_four_cube, discriminant_eq_c_four_cube, map_pow, bracket_quadratic_form_le]
  obtain ⟨X', x1, deformed_anticommutator, -, cubic_parameter_bound⟩ := hI σ P Q P' Q' X c a (by rw [discriminant_eq_c_four_cube, discriminant_eq_c_four_cube, map_pow, r.1]) automorphy_factor_ne_zero_of_iso
  rw [e] at x1
  rcases cubic_parameter_bound p M M' p1 r r' with x | x
  · exact ⟨X', _, M', x1, deformed_anticommutator.trans b, automorphy_factor_ne_zero_of_iso, x⟩
  · exact ⟨X', _, -M', x1, deformed_anticommutator.trans b, automorphy_factor_ne_zero_of_iso, by rw [x, neg_mul]⟩

section Field
variable {K : Type} [Field K] [NumberField K]

theorem valuation_gt_one_of_order_neg {w : HeightOneSpectrum (𝓞 K)} {j : K} (h : finite_place_order w j < 0) : 1 < w.valuation K j := by
  have n : w.valuation K j ≠ 0 := fun n ↦ by simp [finite_place_order, n] at h
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  simpa [finite_place_order] using h

theorem finite_places_failing_local_contribution_bound (j : K) : {w : HeightOneSpectrum (𝓞 K) | finite_place_order w j < 0}.Finite :=
  (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun _ h ↦ valuation_gt_one_of_order_neg h

theorem bound_of_disjoint_prime_supports (j : K) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, ((max (-finite_place_order v j) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ K * ht j := by
  have d : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [ht, mul_div_cancel₀ _ d]
  rcases eq_or_ne j 0 with rfl | h
  · simp [finite_place_order]
  · exact normalized_j_radical_bound.pole_sum_le_log_height h s

theorem prime_mul_degree_le_finrank (hW : ∀ w : HeightOneSpectrum (𝓞 K), weighted_idempotent_presentation w ≤ finrank ℚ K) {j j' : K}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), finite_place_order w j < 0 → finite_place_order w (6 * p : K) = 0 →
      p ≤ -finite_place_order w j ∨ p ≤ -finite_place_order w j') : p * cont_diff_and_polynomial_of_linear_generators p j ≤ finrank ℚ K * (ht j + ht j') := by
  have d : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [mul_add]
  refine le_trans ?_ (add_le_add (bound_of_disjoint_prime_supports j (finite_places_failing_local_contribution_bound j).toFinset) (bound_of_disjoint_prime_supports j' (finite_places_failing_local_contribution_bound j).toFinset))
  rw [cont_diff_and_polynomial_of_linear_generators, paired_frame_bound_of_det, finsum_eq_sum_of_support_subset _ (s := (finite_places_failing_local_contribution_bound j).toFinset), Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← add_mul, mul_div_right_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
    split_ifs with c
    · have a : (weighted_idempotent_presentation w : ℝ) / finrank ℚ K ≤ 1 := (div_le_one d).2 (by exact_mod_cast hW w)
      refine (mul_le_of_le_one_right p.cast_nonneg a).trans ?_
      have : (p : ℤ) ≤ max (-finite_place_order w j) 0 + max (-finite_place_order w j') 0 := by
        have := h w c.1 c.2
        omega
      exact_mod_cast this
    · have : (0 : ℤ) ≤ max (-finite_place_order w j) 0 + max (-finite_place_order w j') 0 := by omega
      rw [zero_div, mul_zero]
      exact_mod_cast this
  · intro w hw
    by_contra c
    have c' : ¬finite_place_order w j < 0 := by simpa using c
    simp [c'] at hw

theorem valuation_two_and_nat_eq_one_of_mul {w : HeightOneSpectrum (𝓞 K)} (p0 : p ≠ 0) (h : finite_place_order w (6 * p : K) = 0) : w.valuation K 2 = 1 := by
  have n : w.valuation K (6 * p) ≠ 0 := by simp [p0]
  have a : w.valuation K (6 * p) = 1 := by
    rw [← WithZero.exp_log n, neg_eq_zero.1 h, WithZero.exp_zero]
  have b (n : ℕ) : w.valuation K n ≤ 1 := by simpa using w.valuation_le_one (K := K) n
  rw [show (6 * p : K) = (2 : ℕ) * (3 * p : ℕ) by push_cast; ring, map_mul] at a
  exact_mod_cast (b 2).antisymm (a.ge.trans (mul_le_of_le_one_right' (b _)))

end Field

theorem chart_relation_of_vanishing_sum (hW : weierstrass_reduction_condition_6) (hE : Ext) (hC : FilteredMatrixExpansion) (hI : elliptic_descent_condition) : idempotent_transform_condition := by
  intro p hp K _ _ ι τ j h_le_8046 hj
  have pp : p.Prime := hp.out
  have odd : Odd p := pp.odd_of_ne_two (by omega)
  obtain ⟨Ψ, d1, d2, hΨ⟩ := exists_scaled_comparison_maps p pp
  obtain ⟨singleton_height_bound_iff, -, -, polynomial_differential_condition_15⟩ := hW K
  have eqv (w : HeightOneSpectrum (𝓞 K)) : ∃ O : ValuationSubring ℂ,
      (O.valuation.comap ι).IsEquiv (w.valuation K) := by
    obtain ⟨O, h⟩ := polynomial_differential_condition_15 ι w
    exact ⟨O, Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (h x).1⟩
  refine ⟨fun φ s hd ↦ ?_, fun τ' j' X hj' c d ↦ prime_mul_degree_le_finrank (fun w ↦ (singleton_height_bound_iff w).2) fun w a b ↦ ?_⟩
  · refine (prime_mul_degree_le_finrank (j' := 0) (fun w ↦ (singleton_height_bound_iff w).2) fun w a b ↦ Or.inl ?_).trans_eq (by simp [ht])
    obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (modular_discriminant τ) := hj ▸ e.one_lt_iff_one_lt.2 (valuation_gt_one_of_order_neg a)
    have h2 : O.valuation 2 = 1 := by simpa [map_ofNat] using e.eq_one_iff_eq_one.2 (valuation_two_and_nat_eq_one_of_mul pp.ne_zero b)
    obtain ⟨⟨B, hB⟩, wed_100⟩ := valuation_bound_of_perturbed_factorization odd pp.one_lt d1 d2 hx h2 (hΨ τ)
    let Γ : Subgroup (RingAut ℂ) :=
      { carrier := {σ | ∀ x, σ (ι x) = ι x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} h h' x ↦ (congrArg a (h' x)).trans (h x)
        inv_mem' := fun {a} h x ↦ a.symm_apply_eq.2 (h x).symm }
    have act : ∀ σ ∈ Γ, ∃ M : residue_ring_mod_nat p, AdmissibleSubobjectAction τ σ M ∧ M ^ (2 * (p ^ 2 - 1)) = 1 := by
      intro σ hσ
      obtain ⟨P, P', M, c, rfl, e', r, m⟩ := s.fix σ hσ
      exact ⟨M, upper_half_plane_action_of_period_eq hC hI s.cm e' r, pow_eq_one_of_projective_commutation odd r.2.2.1 s.tr hd m⟩
    obtain ⟨F, m, pm, fix, hF⟩ := theta_bound_of_reduced_periods (O := O) (x := modular_discriminant τ) pp Γ
      (Set.finite_range fun B ↦ modular_discriminant (hecke_translate p B τ)) (N := 2 * (p ^ 2 - 1)) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, -⟩ := act σ hσ
        obtain ⟨X', t, -, x1, deformed_anticommutator, cubic_parameter_bound, -⟩ := h _ _ (hecke_representative_spec_1 pp B τ).1 (hecke_representative_spec_1 pp B τ).2
        exact cubic_parameter_bound ▸ exists_hecke_translate_discriminant pp x1 deformed_anticommutator) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, h1⟩ := act σ hσ
        obtain ⟨X', t, M', x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := tensor_action_pow h _ _ _ (hecke_representative_spec_1 pp B τ).1 (hecke_representative_spec_1 pp B τ).2
        rw [h1, mul_one] at delta_le_initial_mul_pow_two
        exact cubic_parameter_bound.trans (modular_discriminant_eq_of_local_factors pp (hecke_representative_spec_1 pp B τ).1 (hecke_representative_spec_1 pp B τ).2 x1 deformed_anticommutator delta_le_initial_mul_pow_two)) (by
        intro h
        rcases (Nat.Prime.dvd_mul pp).1 h with h | h
        · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
        · have := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ pp.pos) (dvd_pow_self p two_ne_zero)).1 h
          exact absurd (Nat.le_of_dvd one_pos this) (by omega)) ⟨B, rfl⟩ ⟨none, rfl⟩ hB (by
        rintro _ ⟨B, rfl⟩ _ ⟨B', rfl⟩ n
        exact wed_100 B B' fun h ↦ n (by rw [h]))
    obtain ⟨f, rfl⟩ := (hE K ι).2 F fix
    have h1 : w.valuation K (f ^ p * j ^ m) = 1 := e.eq_one_iff_eq_one.1 (by simpa [hj] using hF)
    rw [map_mul, map_pow, map_pow] at h1
    have h3 := congrArg WithZero.log h1
    rw [WithZero.log_mul (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1), WithZero.log_pow,
      WithZero.log_pow, WithZero.log_one, nsmul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (p : ℤ) ∣ m * -finite_place_order w j := ⟨-WithZero.log (w.valuation K f), by rw [finite_place_order]; linear_combination h3⟩
    exact Int.le_of_dvd (by omega) (((Nat.prime_iff_prime_int.1 pp).dvd_or_dvd h4).resolve_left
      (by exact_mod_cast pm))
  · obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (modular_discriminant τ) := hj ▸ e.one_lt_iff_one_lt.2 (valuation_gt_one_of_order_neg a)
    obtain ⟨B, hB⟩ := exists_hecke_translate_discriminant pp c d
    have p0 : (0 : ℤ) < p := by omega
    rcases eval_eq_zero_of_specialization d1 d2 hx ((hΨ τ (modular_discriminant τ')).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ B) (sub_eq_zero.2 hB.symm))) with h | h
    · have h1 : w.valuation K j' = w.valuation K (j ^ p) := e.eq_iff.1 (by simpa [hj, hj'] using h)
      have h3 : finite_place_order w j' = p * finite_place_order w j := by simp [finite_place_order, h1]
      exact Or.inr (by nlinarith)
    · have h1 : w.valuation K (j' ^ p) = w.valuation K j := e.eq_iff.1 (by simpa [hj, hj'] using small h)
      have h3 : finite_place_order w j = p * finite_place_order w j' := by simp [finite_place_order, ← h1]
      exact Or.inl (Int.le_of_dvd (by omega) ⟨-finite_place_order w j', by rw [h3, mul_neg]⟩)

end
end PrimeValuations.G
