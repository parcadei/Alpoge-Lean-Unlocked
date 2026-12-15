import P.NineDvdDegreeBoundFactorial_M01233
import P.WeightedMonomialSystemBound_M46496
import P.ComputableSumRange_M38877

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Eff_100 ComplexArithmetic.K NumberField Module Finset IntegralPolynomialModels_1 denominator_number_field_valuation_condition int_106.Int_102

variable {n : ℕ} {K : Equ_100} [NumberField K] {β : Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  {δ : Fin n → ℚ} {b k H ν : ℕ} {out : Finset (ExplicitConstantsForm_1 n)}

omit [NumberField K] in
theorem exists_pos_nat_norm_ne_one_and_log_eq (int : IsIntegral ℤ (basis_coordinates_to_algebraic β δ)) : ∃ x : 𝓞 K, (x : K) = ∑ i, δ i • β i :=
  ⟨⟨_, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 int⟩, rfl⟩

theorem reduction_iff_frobenius_test (int : IsIntegral ℤ (basis_coordinates_to_algebraic β δ)) {g m : ℕ} {c : The_100 g k m} (v : c.theta_value_entry_nonvanishing K ν) (nine : 9 ∣ k)
    {A : Abe_100 K} (d : c.Isw_100 A) : c.ThetaValueCompatibility K (2 * basis_coordinates_to_algebraic β δ) ∧ c.ThetaTableReduction K (3 * basis_coordinates_to_algebraic β δ) ↔
      ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), ‖E.e (basis_coordinates_to_algebraic β δ)‖ = 1 → iterated_derivative_bound A w := by
  obtain ⟨x, hx⟩ := exists_pos_nat_norm_ne_one_and_log_eq int
  rw [basis_coordinates_to_algebraic, ← hx]
  exact (and_congr (v.double_mem_iff_local_condition d x) (v.theta_reduction_of_weighted_system nine (fun B _ _ => weighted_monomial_system_estimate B) d x)).trans (frobenius_derivative_criterion x).symm

variable (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem abs_discr_le_of_embedding_bound_1 : (discr K).natAbs ≤ rational_vector_bound T δ b := by
  refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  let c := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv β)
  let a (i) : 𝓞 K := ⟨β i, basis_is_integral table i⟩
  have t (i j) : (Algebra.traceMatrix ℤ a i j : ℚ) = Algebra.trace ℚ K (β i * β j) := Algebra.coe_trace_int _
  have e := Algebra.discr_of_matrix_vecMul c (c.toMatrix a)
  rw [c.toMatrix_map_vecMul, discr_eq_discr] at e
  have z : Algebra.discr ℤ a ≠ 0 := Int.cast_ne_zero.1 ((((Int.castRingHom ℚ).map_det _).trans
    (congrArg Matrix.det (Matrix.ext t))).trans_ne (Algebra.discr_not_zero_of_basis ℚ β))
  have u := Matrix.det_le (abv := AbsoluteValue.abs) (A := Algebra.traceMatrix ℤ a) (x := n * M ^ 2) fun i j => by
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (β i * β j)) (n := fun _ => (M ^ 2 : ℝ))
      fun σ _ => by
        rw [map_mul, norm_mul, sq]
        exact mul_le_mul (basis_embedding_norm_le table hM σ i) (basis_embedding_norm_le table hM σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← t, sum_const, card_univ, AlgHom.card, finrank_eq_card_basis β] at this
    simp only [map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    change |_| ≤ _
    exact_mod_cast this
  have := (Int.le_of_dvd (abs_pos.2 z) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ e.symm))).trans u
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem place_action_on_set : ∀ z ∈ K, place_action_condition (rational_vector_bound T δ b) z :=
  (number_field_prime_condition_holds_1 K _).2 fun _ _ lt q => lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K))
    (Int.natCast_dvd.1 q)).trans (abs_discr_le_of_embedding_bound_1 table))

variable (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (basis_coordinates_to_algebraic β δ))
include δ₀ int

theorem basis_coordinate_norms_eq_one (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) (hp : rational_vector_bound T δ b < p) :
    ‖ι (basis_coordinates_to_algebraic β δ)‖ = 1 ∧ ‖ι (2 * basis_coordinates_to_algebraic β δ)‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_pos_nat_norm_ne_one_and_log_eq int
  have x₀ : x ≠ 0 := fun o => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ (by simp [← hx, o])))
  rw [rational_vector_bound, embedding_matrix_eq_left_mul table, ← Algebra.norm_eq_matrix_det, ← hx, ← Algebra.coe_norm_int, Rat.num_intCast] at hp
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  have pos := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 x₀ : Algebra.norm ℤ x ≠ 0)
  have unit {a : ℕ} (a₀ : 0 < a) (lt : a < p) : 1 ≤ ‖(a : PadicAlgCl p)‖ :=
    not_lt.1 fun o => (Nat.le_of_dvd a₀ (norm_nat_cast_lt_one_iff_dvd.1 o)).not_gt lt
  have one : ‖ι (basis_coordinates_to_algebraic β δ)‖ = 1 := by
    have e := congrArg (fun z : 𝓞 K => ‖ι.comp (algebraMap K Alg_100) (algebraMap _ K z)‖) hy
    simp only [map_natCast, map_mul, norm_mul] at e
    rw [basis_coordinates_to_algebraic, ← hx]
    exact le_antisymm (abs_le_one_of_is_integral (ι.comp (algebraMap K Alg_100)) x) (((unit pos (by omega)).trans_eq e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (abs_le_one_of_is_integral _ y)))
  rw [map_mul, norm_mul, one, mul_one, map_ofNat]
  exact ⟨rfl, le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 2) (unit (a := 2) (by decide) (by omega))⟩

omit table δ₀ in
theorem exists_polynomial_presentation (nine : 9 ∣ k) (h : ∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : The_100 g k m, c.theta_value_entry_nonvanishing K ν ∧
    c.ThetaValueCompatibility K (2 * basis_coordinates_to_algebraic β δ) ∧ c.ThetaTableReduction K (3 * basis_coordinates_to_algebraic β δ) ∧
      ∀ A : Abe_100 K, c.Isw_100 A → CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) :
    ∀ x ∈ out, ∃ A : Abe_100 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧ CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A := fun x hx =>
  have ⟨_, hg, _, _, valid, two, three, compatible_presentation_of_gap_basis⟩ := h x hx
  have ⟨A, dim, d, _⟩ := valid.base_change_degree_discriminant_bound
  ⟨A, ⟨dim.trans_le hg, (reduction_iff_frobenius_test int valid nine d).1 ⟨two, three⟩⟩, compatible_presentation_of_gap_basis A d⟩

theorem exists_normalized_theta_gap_basis {S : ℕ} (bound : Bounded_1 (b + n) (rational_vector_bound T δ b) S)
    (hk : (field_degree_bound_1 (b + n) S).factorial = k)
    (hH : field_degree_bound_3 (b + n) (rational_vector_bound T δ b) S + 2 * extension_degree_bound b k ^ 2 = H)
    (h : ∀ g ≤ b, ∀ m (c : The_100 g k m), c.theta_value_entry_nonvanishing K (rational_vector_bound T δ b) → c.ThetaValueCompatibility K (2 * basis_coordinates_to_algebraic β δ) →
      c.ThetaTableReduction K (3 * basis_coordinates_to_algebraic β δ) → c.projective_point_field_condition H → 2 * extension_degree_bound g k ^ 2 ≤ H →
        ∃ x ∈ out, ∀ A : Abe_100 K, c.Isw_100 A → CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A)
    (A : Abe_100 K) (good : ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A) : ∃ x ∈ out, CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A := by
  have := bound.theta_table_of_lists K A (Nat.le_add_left 2 _) (by
    rw [finrank_eq_card_basis β, Fintype.card_fin, rational_vector_bound]
    omega) (abs_discr_le_of_embedding_bound_1 table)
    ⟨good.1.trans le_self_add, fun w E l => good.2 w E (basis_coordinate_norms_eq_one table δ₀ int _ E.e l).1⟩
  rw [hk] at this
  obtain ⟨m, c, valid, small, d⟩ := this
  have le := le_self_add.trans hH.le
  obtain ⟨two, three⟩ := (reduction_iff_frobenius_test int valid (hk ▸ nine_dvd_degree_bound_factorial _ _) d).2 good.2
  exact (h _ good.1 m c valid two three ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P q =>
    ⟨q.1, q.2.1.trans le, fun i => (q.2.2.1 i).trans le, q.2.2.2⟩⟩ ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (mul_ne_zero (by decide) valid.ne_zero) good.1)) 2)).trans
        (le_add_self.trans hH.le))).imp fun x q => ⟨q.1, q.2 A d⟩

theorem theta_value_compatibility_of_bound (E b : ℕ) : ∃ out ∈ enumerate_explicit_constants T E δ b,
    (∀ x ∈ out, ∃ A : Abe_100 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧ CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
      (Bounded_1 (b + n) (rational_vector_bound T δ b) (field_complexity_bound (b + n) (rational_vector_bound T δ b) E) →
        ∀ A : Abe_100 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A → ∃ x ∈ out, CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) := by
  unfold enumerate_explicit_constants
  generalize field_complexity_bound (b + n) (rational_vector_bound T δ b) E = S
  exact (exists_bounded_finite_encoding table δ₀ int (Nat.factorial_ne_zero _) (nine_dvd_degree_bound_factorial _ S)
    (place_action_on_set table) (fun p _ ι l => (basis_coordinate_norms_eq_one table δ₀ int p ι l).2) b _).imp fun _ q =>
      ⟨q.1, exists_polynomial_presentation int (nine_dvd_degree_bound_factorial _ S) q.2.1,
        fun bound => exists_normalized_theta_gap_basis table δ₀ int bound rfl rfl q.2.2⟩

omit table δ₀ int in
theorem integral_number_field_estimate : integrality_condition_6 := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (theta_value_compatibility_of_bound table δ₀ int _ b).imp fun _ q => ⟨q.1, q.2.1, q.2.2 (bounded_field_complexity_of_integrality_bound e C h _ _ _ le_rfl)⟩

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
