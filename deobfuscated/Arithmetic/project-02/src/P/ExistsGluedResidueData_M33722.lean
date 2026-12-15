import P.EvalWeightedHomogeneousScale_M71906

noncomputable section
namespace w_arith.UniformTestBounds.ValuationRestriction_5
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false
open scoped WithZero

theorem exists_abelian_uniformization_2 {w : ℤᵐ⁰} (h : w ≠ 0) : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < w := by
  refine ⟨(WithZero.log w).natAbs + 1, ?_⟩
  conv_rhs => rw [← WithZero.exp_log h]
  rw [WithZero.exp_lt_exp]
  omega

theorem finite_valuation_approximation (h : NormalizedMomentBounds) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [Mie_100 k F]
    {t : F} (ht : Transcendental k t) {S : Set (PadicComplexValuation k F)} (hS : S.Finite) (α : PadicComplexValuation k F → F) (w : PadicComplexValuation k F → ℤᵐ⁰)
    (hα : ∀ P ∈ S, P.1 t ≤ 1 ∧ P.1 (α P) ≤ 1 ∧ w P ≠ 0) :
    ∃ y, (∀ P : PadicComplexValuation k F, P.1 t ≤ 1 → P.1 y ≤ 1) ∧ ∀ P ∈ S, P.1 (y - α P) < w P := by
  lift S to Finset (PadicComplexValuation k F) using hS
  choose! n hn using fun P (hP : P ∈ S) => exists_abelian_uniformization_2 (hα P hP).2.2
  set M : Isr_100 k F := ∑ P ∈ S, Finsupp.single P (n P : ℤ) with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 (Int.natCast_nonneg _)
  have FreeGradedGenerators (P) (hP : P ∈ S) : M P = n P := by
    simp [hM, Finsupp.finset_sum_apply, Finsupp.single_apply, hP]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) + M.degree ≤ r := ⟨_, Int.le_natAbs⟩
  have padic_field_derivation (P : PadicComplexValuation k F) (hP : P.1 t ≤ 1) : (r • (exists_monic_division_degree_bound k t)⁻) P = 0 := by
    have : (exists_monic_division_degree_bound k t)⁻ P = 0 := by
      change (-exists_monic_division_degree_bound k t ⊔ 0) P = 0
      simpa [local_order_eq_valuation_exponent] using (P.valuation_exponent_nonneg t).2 hP
    simp [this]
  have := finite_dimensional_adjoin_transcendental ht
  have p : (1 : ℤ) ≤ finrank k⟮t⟯ F := Int.ofNat_le.2 finrank_pos
  obtain ⟨y, h1, h2⟩ := (h k F).2 (r • (exists_monic_division_degree_bound k t)⁻) (r • (exists_monic_division_degree_bound k t)⁻ - M) (sub_le_self _ M0) (by
    rw [map_sub, map_nsmul, degree_eq_finrank ht, nsmul_eq_mul]; nlinarith) (fun P => if P ∈ S then α P else 0) (fun P => by
    by_cases hP : P ∈ S
    · simpa [hP, padic_field_derivation P (hα P hP).1, -Finsupp.coe_nsmul] using (hα P hP).2.1
    · simp [hP])
  refine ⟨y, fun P hP => by simpa [padic_field_derivation P hP, -Finsupp.coe_nsmul] using mem_divisor_space_iff.1 h1 P, fun P hP => ?_⟩
  have hP' : P ∈ S := hP
  have := h2 P
  rw [Finsupp.sub_apply, padic_field_derivation P (hα P hP).1, FreeGradedGenerators P hP, zero_sub, Pi.sub_apply, if_pos hP', P.1.map_sub_swap] at this
  exact this.trans_lt (hn P hP)

theorem ev_eq_of_truncate_eq {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F] (P : PadicComplexValuation k F) {x y : F}
    (hy : P.1 y ≤ 1) (h : P.1 (x - y) < 1) : P.ev x = P.ev y := P.eval_eq_quadratic_remainder (by
  simpa using P.1.map_add_lt h (P.from_spec_eval_of_is_affine_open hy))

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} [H : BlockMatrixModel W] {f x y z : L} {U U' : ValuationSubring L} {b b' : PolynomialIdentityWitness L W} {V : ValuationExtensionWithFrame L W}
  {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

theorem exists_glued_residue_data {S : Set (PolynomialIdentityWitness L W)} (hS : S.Finite) (α : ∀ b : PolynomialIdentityWitness L W, b.1.extended_coordinate_values) (w : PolynomialIdentityWitness L W → ℤᵐ⁰)
    (hα : ∀ b, b.1 ∈ exists_bounded_irreducible_cover W f → f ∈ b.ring → b.2.1 (α b) ≤ 1 ∧ w b ≠ 0)
    (glue : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f → b.2.ev (α b) = b'.2.ev (α b')) :
    ∃ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∀ b ∈ S, b.1 ∈ exists_bounded_irreducible_cover W f → f ∈ b.ring → b.2.1 (b.1.dist_le_of_rare_residue_error x - α b) < w b := by
  have key (V : ValuationExtensionWithFrame L W) : ∃ y : V.extended_coordinate_values, V ∈ exists_bounded_irreducible_cover W f → (∀ P : PadicComplexValuation (ResidueField W) V.extended_coordinate_values, P.1 (V.dist_le_of_rare_residue_error f) ≤ 1 → P.1 y ≤ 1) ∧
      ∀ P, (⟨V, P⟩ : PolynomialIdentityWitness L W) ∈ S ∪ ν.N → f ∈ PolynomialIdentityWitness.ring ⟨V, P⟩ → P.1 (y - α ⟨V, P⟩) < min (w ⟨V, P⟩) 1 := by
    by_cases hV : V ∈ exists_bounded_irreducible_cover W f
    · obtain ⟨y, h1, h2⟩ := finite_valuation_approximation H.h.exists_nonsingular_derivative_matrix (period_uniformization_eq hV)
        (S := {P | (⟨V, P⟩ : PolynomialIdentityWitness L W) ∈ S ∪ ν.N ∧ f ∈ PolynomialIdentityWitness.ring ⟨V, P⟩})
        (((hS.union ν.N.finite_toSet).preimage sigma_mk_injective.injOn).subset fun _ h => h.1) (fun P => α ⟨V, P⟩)
        (fun P => min (w ⟨V, P⟩) 1) fun P hP => ⟨(mem_of_valuation_tests.1 hP.2).2, (hα ⟨V, P⟩ hV hP.2).1,
          (lt_min (zero_lt_iff.2 (hα ⟨V, P⟩ hV hP.2).2) zero_lt_one).ne'⟩
      exact ⟨y, fun _ => ⟨h1, fun P a b => h2 P ⟨a, b⟩⟩⟩
    · exact ⟨0, fun c => (hV c).elim⟩
  choose y hy using key
  have ev (b) (hb : b ∈ ν.N) (h : f ∈ b.ring) : b.2.ev (y b.1) = b.2.ev (α b) := ev_eq_of_truncate_eq _ (hα b (ν.on b hb) h).1
    (((hy b.1 (ν.on b hb)).2 b.2 (.inr hb) h).trans_le (min_le_right _ _))
  obtain ⟨x, hx, e⟩ := (H.h.exists_theta_mem_mul_with_smul_identity K L W H.rat f m Q ν).1 y (fun b hb h => (hy b.1 hb).1 _ (mem_of_valuation_tests.1 h).2)
    fun b hb b' hb' h e => by
      rw [ev b hb h, ev b' hb' (mem_of_equal_column_choice ν.tr (uniform_frame_bounds_of_polynomial_identity b) (uniform_frame_bounds_of_polynomial_identity b') e h), glue b hb b' hb' h e]
  exact ⟨x, hx, fun b hb hc h => e _ hc ▸ ((hy b.1 hc).2 b.2 (.inl hb) h).trans_le (min_le_left _ _)⟩

theorem sub_algebra_map_mem (a : W) : f - algebraMap K L a ∈ preserves_product_and_polynomial_of_approx W.toSubring f := sub_mem mem_approximation_ring (algebra_map_mem_approximation a.2)

theorem residue_difference_ne_zero (hV : V ∈ exists_bounded_irreducible_cover W f) (a : W) : V.dist_le_of_rare_residue_error (f - algebraMap K L a) ≠ 0 :=
  V.residue_ne_zero_iff_valuation_eq_one.2 ((valuation_le_iff_inv_mul_mem_comap.2 (sub_mem hV.1 ((V.above _).2 a.2))).antisymm (hV.2 a))

theorem mem_of_sub_scalar_valuation_lt_one {a : W} (h : b.ring.valuation (f - algebraMap K L a) < 1) : f ∈ b.ring := by
  simpa using add_mem (valuation_le_iff_inv_mul_mem_comap.1 h.le) (((uniform_frame_bounds_of_polynomial_identity b) _).2 a.2)

theorem homogeneous_system_reduction (hf : Transcendental K f) (a : W) :
    {b : PolynomialIdentityWitness L W | b.1 ∈ exists_bounded_irreducible_cover W f ∧ b.ring.valuation (f - algebraMap K L a) < 1}.Finite := by
  refine ((finite_exceptional_places_2 (W := W) hf).biUnion fun V hV => (finite_valuation_ne_one (k := ResidueField W) (residue_difference_ne_zero hV a)).image
    (Sigma.mk V)).subset fun b hb => Set.mem_biUnion hb.1 ⟨b.2, (composite_valuation_lt_one_iff.1 hb.2).2.ne, rfl⟩

include ν in
theorem exists_polynomial_quotients_and_remainder (a : W) (hy : y ∈ preserves_product_and_polynomial_of_approx W.toSubring f) (h : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f →
    b.ring.valuation (f - algebraMap K L a) < 1 → b.2.1 (b.1.dist_le_of_rare_residue_error y) < b.2.1 (b.1.dist_le_of_rare_residue_error (f - algebraMap K L a))) :
    ∃ u ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ preserves_product_and_polynomial_of_approx W.toSubring f,
      y = (f - algebraMap K L a) * u + algebraMap K L μ * r := by
  have ht := sub_algebra_map_mem (f := f) a
  set t := f - algebraMap K L a
  have lt (b : PolynomialIdentityWitness L W) (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (c : b.ring.valuation t < 1) :
      b.2.1 (b.1.dist_le_of_rare_residue_error y / b.1.dist_le_of_rare_residue_error t) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt (h b hb c))]; exact h b hb c
  have eq (b : PolynomialIdentityWitness L W) (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (hr : f ∈ b.ring) (c : ¬ b.ring.valuation t < 1) :
      b.2.1 (b.1.dist_le_of_rare_residue_error t) = 1 := (residue_value_le_one ν.tr hr ht).antisymm (not_lt.1 fun e => c (composite_valuation_lt_one_iff.2 ⟨weighted_log_prime_bound ν.tr hb ht, e⟩))
  obtain ⟨u, hu, e⟩ := (H.h.exists_theta_mem_mul_with_smul_identity K L W H.rat f m Q ν).1 (fun V => V.dist_le_of_rare_residue_error y / V.dist_le_of_rare_residue_error t) (fun b hb hr => by
    by_cases c : b.ring.valuation t < 1
    · exact (lt b hb c).le
    · rw [map_div₀, eq b hb hr c, div_one]; exact residue_value_le_one ν.tr hr hy) fun b hb b' hb' hr e => by
    by_cases c : b.ring.valuation t < 1
    · have h1 := lt b (ν.on b hb) c
      have h2 := lt b' (ν.on b' hb') (general_position_valuation_estimate ν.tr (uniform_frame_bounds_of_polynomial_identity b) (uniform_frame_bounds_of_polynomial_identity b') e
        (approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) hr ht) c)
      rw [(b.2.ev_eq_zero_iff_valuation_lt_one h1.le).2 h1, (b'.2.ev_eq_zero_iff_valuation_lt_one h2.le).2 h2]
    · exact eval_quotient_congr ν.tr hr e hy ht (eq b (ν.on b hb) hr c)
  obtain ⟨μ, hμ, r, hr, e'⟩ := local_height_family_bound ν.tr (sub_mem hy (mul_mem ht hu)) fun V hV => by
    rw [V.red_sub (weighted_log_prime_bound ν.tr hV hy) (weighted_log_prime_bound ν.tr hV (mul_mem ht hu)), V.reduce_prime_pow_mul (weighted_log_prime_bound ν.tr hV ht) (weighted_log_prime_bound ν.tr hV hu),
      e V hV, mul_div_cancel₀ _ (residue_difference_ne_zero hV a), sub_self]
  exact ⟨u, hu, μ, hμ, r, hr, by rw [← e']; ring⟩

end w_arith.UniformTestBounds.ValuationRestriction_5
