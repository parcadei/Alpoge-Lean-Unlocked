import P.ExistsGluedResidueData_M33722

noncomputable section
namespace w_arith.UniformTestBounds.ValuationRestriction_5
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} [H : BlockMatrixModel W] {f x y z : L} {U U' : ValuationSubring L} {b b' : PolynomialIdentityWitness L W} {V : ValuationExtensionWithFrame L W}
  {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

theorem uniformizer_properties {k F : Type} [Field k] [Field F] [Algebra k F] {P : PadicComplexValuation k F} {u : F} (h : P.valuation_pow_degree_le_of_total_degree_le u = 1) :
    u ≠ 0 ∧ P.1 u = WithZero.exp (-1) ∧ P.1 u < 1 := by
  have u0 : u ≠ 0 := by rintro rfl; simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at h
  exact ⟨u0, by rw [P.valuation_eq_exp_neg_valuation_exponent u0, h], (P.valuation_factor_pos_of_finite u0).1 (by omega)⟩

theorem valuation_div_uniformizer_le_one_of_lt_one_1 {k F : Type} [Field k] [Field F] [Algebra k F] {P : PadicComplexValuation k F} {u x : F} (h : P.valuation_pow_degree_le_of_total_degree_le u = 1)
    (hx : P.1 x < 1) : P.1 (x / u) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  have := (P.valuation_factor_pos_of_finite x0).2 hx
  rw [map_div₀, P.valuation_eq_exp_neg_valuation_exponent x0, (uniformizer_properties h).2.1, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem residue_sub_algebra_map_eq (hx : x ∈ b.1.V) {a a' : W} (h : b.2.1 (b.1.dist_le_of_rare_residue_error (x - algebraMap K L a)) < 1)
    (h' : b.2.1 (b.1.dist_le_of_rare_residue_error (x - algebraMap K L a')) < 1) :
    b.1.dist_le_of_rare_residue_error (x - algebraMap K L a) = b.1.dist_le_of_rare_residue_error (x - algebraMap K L a') := by
  rw [residue_sub_algebra_map hx] at h h' ⊢
  rw [residue_sub_algebra_map hx, constant_eq_of_valuation_sub_lt_one _ h h']

theorem fiber_has_at_most_two_points (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (hb' : b'.1 ∈ exists_bounded_irreducible_cover W f) (e : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f) (ne : b ≠ b') :
    b ∈ ν.N ∧ ∀ b'' : PolynomialIdentityWitness L W, b''.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = b''.exists_column_choice_for_det_product f → b'' = b ∨ b'' = b' :=
  (H.h.exact K L W H.rat f m Q ν).2.1 b b' hb hb' e ne

variable (f b z) in
structure SmoothCoordinateFrame (a : W) : Prop where
  on : b.1 ∈ exists_bounded_irreducible_cover W f
  mem : z ∈ preserves_product_and_polynomial_of_approx W.toSubring f
  lt : b.ring.valuation (f - algebraMap K L a) < 1
  one : b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error z) = 1
  two : ∀ b' : PolynomialIdentityWitness L W, b'.1 ∈ exists_bounded_irreducible_cover W f → b' ≠ b → b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f →
    b'.2.1 (b'.1.dist_le_of_rare_residue_error z) < b'.2.1 (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) ∧
      b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1 ∧ b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1
  unit : ∀ b' : PolynomialIdentityWitness L W, b'.1 ∈ exists_bounded_irreducible_cover W f → b'.ring.valuation (f - algebraMap K L a) < 1 → b.exists_column_choice_for_det_product f ≠ b'.exists_column_choice_for_det_product f →
    b'.2.1 (b'.1.dist_le_of_rare_residue_error z - 1) < b'.2.1 (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a))

theorem exists_ltwo_coordinate (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f → ∃ a ∈ W, b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1) :
    ∃ z a, SmoothCoordinateFrame f z b a := by
  obtain ⟨a, ha⟩ := evaluation_commutes_with_aeval hr
  have lt (b' : PolynomialIdentityWitness L W) (e : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f) := general_position_valuation_estimate ν.tr (uniform_frame_bounds_of_polynomial_identity b) (uniform_frame_bounds_of_polynomial_identity b') e
    (approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) hr (sub_algebra_map_mem a)) ha
  have hN' (b') (h : b' ∈ ν.N) (e : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f) : b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1 := by
    obtain ⟨a', m', h'⟩ := hN b' h e.symm
    rwa [residue_sub_algebra_map_eq (ν.on b' h).1 (a' := ⟨a', m'⟩) (composite_valuation_lt_one_iff.1 (lt b' e)).2 (uniformizer_properties h').2.2]
  obtain ⟨z, hz, h⟩ := exists_glued_residue_data ν (homogeneous_system_reduction ν.tr a)
    (fun b' => if b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f then if b' = b then b'.2.u else 0 else 1)
    (fun b' => if b' = b then b'.2.1 b'.2.u else b'.2.1 (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a))) (fun b' h1 _ => by
      constructor
      · split_ifs <;> simp [(uniformizer_valuation_below_one _).le]
      · split_ifs <;> simp [uniformizer_ne_zero_3, residue_difference_ne_zero h1]) fun b₁ _ b₂ _ _ e => by
      have z (b' : PolynomialIdentityWitness L W) : b'.2.ev (if b' = b then b'.2.u else 0) = 0 := b'.2.eval_eq_quadratic_remainder (by
        split_ifs <;> simp [uniformizer_valuation_below_one])
      have o (b' : PolynomialIdentityWitness L W) : b'.2.ev 1 = 1 := b'.2.eval_eq_quadratic_remainder (by simp)
      rw [← e]
      by_cases c : b.exists_column_choice_for_det_product f = b₁.exists_column_choice_for_det_product f
      · rw [if_pos c, if_pos c, z, z]
      · rw [if_neg c, if_neg c, o, o]
  refine ⟨z, a, hb, hz, ha, ?_, fun b' h1 ne e => ⟨?_, hN' b' (fiber_has_at_most_two_points ν h1 hb e.symm ne).1 e,
    hN' b (fiber_has_at_most_two_points ν hb h1 e ne.symm).1 rfl⟩, fun b' h1 h2 ne => ?_⟩
  · have := h b ⟨hb, ha⟩ hb hr
    simp only [if_true] at this
    rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, b.2.1.map_eq_of_sub_lt this]
    exact b.2.uniformizer_spec.2.1
  · simpa [ne, e] using h b' ⟨h1, lt b' e⟩ h1 (mem_of_sub_scalar_valuation_lt_one (lt b' e))
  · have : b' ≠ b := fun c => ne (c ▸ rfl)
    simpa [ne, this] using h b' ⟨h1, h2⟩ h1 (mem_of_sub_scalar_valuation_lt_one h2)

variable {a : W} (c : SmoothCoordinateFrame f z b a)
include c

theorem SmoothCoordinateFrame.exists_fraction_of_adjoin_eq : f ∈ b.ring := mem_of_sub_scalar_valuation_lt_one c.lt

theorem SmoothCoordinateFrame.valuation_z_lt_one : b.ring.valuation z < 1 := composite_valuation_lt_one_iff.2 ⟨by
  by_contra h; exact (uniformizer_properties c.one).1 (b.1.residue_eq_zero_of_not_mem_2 h), (uniformizer_properties c.one).2.2⟩

theorem SmoothCoordinateFrame.unit' (h1 : b'.1 ∈ exists_bounded_irreducible_cover W f) (h2 : b'.ring.valuation (f - algebraMap K L a) < 1)
    (ne : b.exists_column_choice_for_det_product f ≠ b'.exists_column_choice_for_det_product f) : b'.2.1 (b'.1.dist_le_of_rare_residue_error z) = 1 := by
  simpa using b'.2.1.map_eq_of_sub_lt (x := 1) (by simpa using (c.unit b' h1 h2 ne).trans (composite_valuation_lt_one_iff.1 h2).2)

include ν

theorem SmoothCoordinateFrame.flat (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) : ∃ (c₀ c₁ : W) (x' : L),
    x = algebraMap K L c₀ + (f - algebraMap K L a) * algebraMap K L c₁ + x' ∧ b.ring.valuation x' < 1 ∧
      ∀ b' : PolynomialIdentityWitness L W, b'.1 ∈ exists_bounded_irreducible_cover W f → b' ≠ b → b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f →
        b'.2.1 (b'.1.dist_le_of_rare_residue_error x') < b'.2.1 (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) := by
  have hl := approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq
  obtain ⟨c₀, h₀⟩ := evaluation_commutes_with_aeval (log_height_le_of_local_bounds ν.tr (uniform_frame_bounds_of_polynomial_identity b) (hl hx))
  have m₀ := sub_mem hx (algebra_map_mem_approximation (R := W.toSubring) c₀.2)
  by_cases h : ∃ b' : PolynomialIdentityWitness L W, b'.1 ∈ exists_bounded_irreducible_cover W f ∧ b' ≠ b ∧ b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f
  · obtain ⟨b', h1, ne, e⟩ := h
    have o := (c.two b' h1 ne e).2.1
    have l := composite_valuation_lt_one_iff.1 (general_position_valuation_estimate ν.tr (uniform_frame_bounds_of_polynomial_identity b) (uniform_frame_bounds_of_polynomial_identity b') e (hl m₀) h₀)
    have mt := weighted_log_prime_bound ν.tr h1 (sub_algebra_map_mem a)
    obtain ⟨c₁, e₁⟩ := residue_surjective
      (b'.2.ev (b'.1.dist_le_of_rare_residue_error (x - algebraMap K L c₀) / b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)))
    have m₁ := (b'.1.above _).2 c₁.2
    refine ⟨c₀, c₁, x - algebraMap K L c₀ - (f - algebraMap K L a) * algebraMap K L c₁, by ring, ?_,
      fun b'' h2 ne' e' => ?_⟩
    · refine b.ring.valuation.map_sub_lt h₀ ?_
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le c.lt (valuation_le_iff_inv_mul_mem_comap.2 ((uniform_frame_bounds_of_polynomial_identity b _).2 c₁.2))
    · obtain rfl := ((fiber_has_at_most_two_points ν c.on h1 e ne.symm).2 b'' h2 e').resolve_left ne'
      have := b''.2.from_spec_eval_of_is_affine_open (valuation_div_uniformizer_le_one_of_lt_one_1 o l.2)
      rw [← e₁, div_sub' (uniformizer_properties o).1, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using (uniformizer_properties o).1)] at this
      rwa [b''.1.red_sub l.1 (mul_mem mt m₁), b''.1.reduce_prime_pow_mul mt m₁, b''.1.map_algebra_map_eq_algebra_map_residue]
  · exact ⟨c₀, 0, _, by simp, h₀, fun b' h1 h2 h3 => (h ⟨b', h1, h2, h3⟩).elim⟩

theorem SmoothCoordinateFrame.split (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) : ∃ c₀ μ : W, W.valuation (μ : K) < 1 ∧ ∃ u ∈ preserves_product_and_polynomial_of_approx W.toSubring f,
    ∃ v ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∃ r ∈ preserves_product_and_polynomial_of_approx W.toSubring f,
      x = algebraMap K L c₀ + ((f - algebraMap K L a) * u + z * v + algebraMap K L μ * r) := by
  obtain ⟨c₀, c₁, x', e, h1, h2⟩ := c.flat ν hx
  have ht := sub_algebra_map_mem (f := f) a
  have hx' : x' ∈ preserves_product_and_polynomial_of_approx W.toSubring f := by
    have := sub_mem hx (add_mem (algebra_map_mem_approximation (R := W.toSubring) c₀.2) (mul_mem ht (algebra_map_mem_approximation c₁.2)))
    rwa [e, add_sub_cancel_left] at this
  have r₀ := valuation_div_uniformizer_le_one_of_lt_one_1 c.one (composite_valuation_lt_one_iff.1 h1).2
  set α : ∀ b' : PolynomialIdentityWitness L W, b'.1.extended_coordinate_values := fun b' => if b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f ∧ b' ≠ b then
    algebraMap _ _ (b.2.ev (b.1.dist_le_of_rare_residue_error x' / b.1.dist_le_of_rare_residue_error z)) else if b'.ring.valuation (f - algebraMap K L a) < 1 then
      b'.1.dist_le_of_rare_residue_error x' / b'.1.dist_le_of_rare_residue_error z else 0 with hα
  obtain ⟨v, wed_100, h⟩ := exists_glued_residue_data ν (homogeneous_system_reduction ν.tr a) α (fun b' => b'.2.1 (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)))
    (fun b' shifted_commutator_sandwich_eq_zero mul_106 => ⟨by
      simp only [hα]
      split_ifs with ist_101 ite_101
      · exact valuation_algebra_map_le_one_3 _ _
      · by_cases e : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f
        · obtain rfl : b' = b := by simpa [e] using ist_101
          exact r₀
        · rw [map_div₀, c.unit' shifted_commutator_sandwich_eq_zero ite_101 e, div_one]; exact residue_value_le_one ν.tr mul_106 hx'
      · simp, by simp [residue_difference_ne_zero shifted_commutator_sandwich_eq_zero]⟩) fun b₁ n₁ b₂ n₂ k e => by
      by_cases i : b.exists_column_choice_for_det_product f = b₁.exists_column_choice_for_det_product f
      · have (b' : PolynomialIdentityWitness L W) (i : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f) : b'.2.ev (α b') = b.2.ev (b.1.dist_le_of_rare_residue_error x' / b.1.dist_le_of_rare_residue_error z) := by
          rcases eq_or_ne b' b with rfl | ne
          · simp [hα, c.lt]
          · exact b'.2.eval_eq_quadratic_remainder (by simp [hα, i, ne])
        rw [this _ i, this _ (i.trans e)]
      · have i' : ¬ b.exists_column_choice_for_det_product f = b₂.exists_column_choice_for_det_product f := e ▸ i
        have l := approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b₁) k ht
        simp only [hα, i, i', false_and, if_false]
        by_cases j : b₁.ring.valuation (f - algebraMap K L a) < 1
        · rw [if_pos j, if_pos (general_position_valuation_estimate ν.tr (uniform_frame_bounds_of_polynomial_identity b₁) (uniform_frame_bounds_of_polynomial_identity b₂) e l j)]
          exact eval_quotient_congr ν.tr k e hx' c.mem (c.unit' (ν.on _ n₁) j i)
        · rw [if_neg j, if_neg fun j' => j (general_position_valuation_estimate ν.tr (uniform_frame_bounds_of_polynomial_identity b₂) (uniform_frame_bounds_of_polynomial_identity b₁) e.symm
            (show _ ∈ b₂.exists_column_choice_for_det_product f from e ▸ l) j'), (b₁.2.ev_eq_zero_iff_valuation_lt_one (by simp)).2 (by simp),
            (b₂.2.ev_eq_zero_iff_valuation_lt_one (by simp)).2 (by simp)]
  obtain ⟨u, hu, μ, hμ, r, hr, e'⟩ := exists_polynomial_quotients_and_remainder ν a (sub_mem hx' (mul_mem c.mem wed_100)) fun b' shifted_commutator_sandwich_eq_zero mul_106 => by
    have k := mem_of_sub_scalar_valuation_lt_one mul_106
    have := h b' ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ shifted_commutator_sandwich_eq_zero k
    rw [b'.1.red_sub (weighted_log_prime_bound ν.tr shifted_commutator_sandwich_eq_zero hx') (weighted_log_prime_bound ν.tr shifted_commutator_sandwich_eq_zero (mul_mem c.mem wed_100)),
      b'.1.reduce_prime_pow_mul (weighted_log_prime_bound ν.tr shifted_commutator_sandwich_eq_zero c.mem) (weighted_log_prime_bound ν.tr shifted_commutator_sandwich_eq_zero wed_100)]
    by_cases i : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f ∧ b' ≠ b
    · refine b'.2.1.map_sub_lt (h2 b' shifted_commutator_sandwich_eq_zero i.2 i.1) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' (residue_value_le_one ν.tr k wed_100)).trans_lt (c.two b' shifted_commutator_sandwich_eq_zero i.2 i.1).1
    · simp only [hα, i, mul_106, if_true, if_false] at this
      have z0 : b'.1.dist_le_of_rare_residue_error z ≠ 0 := by
        by_cases e : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f
        · obtain rfl : b' = b := by simpa [e] using i
          exact (uniformizer_properties c.one).1
        · exact fun z0 => by simpa [z0] using c.unit' shifted_commutator_sandwich_eq_zero mul_106 e
      rw [b'.2.1.map_sub_swap, ← mul_div_cancel₀ (b'.1.dist_le_of_rare_residue_error x') z0, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left' (residue_value_le_one ν.tr k c.mem)).trans_lt this
  exact ⟨c₀, μ, hμ, u + algebraMap K L c₁, add_mem hu (algebra_map_mem_approximation c₁.2), v, wed_100, r, hr, by
    linear_combination e + e'⟩

end w_arith.UniformTestBounds.ValuationRestriction_5
