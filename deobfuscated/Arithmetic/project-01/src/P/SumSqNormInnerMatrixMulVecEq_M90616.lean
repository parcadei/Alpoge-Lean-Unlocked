import P.ReductionAndAtlasHypotheses_M18148
import P.LocalCongruenceOfIntertwining_M77072
set_option autoImplicit false

open MvPolynomial NumberField SmoothHypersurfaces_1

namespace ProjectiveVarieties_1
namespace NumberFieldValuation_3
open SmoothHypersurfaces_1.ValuedPolynomialMaps siegel_locus_condition

attribute [local irreducible] relation_monomials sum_relation_monomials matrix_action_on_polynomial

theorem exists_common_exceptional_integer (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) (gg : cone_transform_of_field_points) {s N n d a b : ℕ} {K : Type} [Field K] [CharZero K]
    (x : relation_monomials s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (valuation_eq_uniformizer_pow_2 : ¬ cone_transform_condition n d a b (sum_relation_monomials x)) :
    ∃ u : MvPolynomial (relation_monomials s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : relation_monomials s N d → F),
      (∀ P : MvPolynomial (relation_monomials s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ cone_transform_condition n d a b (sum_relation_monomials y) := by
  let f : MvPolynomial (relation_monomials s N d) ℚ →+* K := (aeval x : MvPolynomial (relation_monomials s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K (sum_relation_monomials fun α => Ideal.Quotient.mk _ (X α))
    ((exists_subst_hom_preserving_constant s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y h ne p => valuation_eq_uniformizer_pow_2 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (relation_monomials s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne (by
    rw [matrix_coordinate_polynomial_of_nondegenerate]
    exact (congrArg (fun t : relation_monomials s N d → F => cone_transform_condition n d a b (sum_relation_monomials t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [matrix_coordinate_polynomial_of_nondegenerate] at r
  exact (congrArg (fun t : relation_monomials s N d → K => cone_transform_condition n d a b (sum_relation_monomials t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem adjoint_commutator_estimate {K ι : Type} [Field K] [CharZero K] {p : ℕ} {x : ι → K} (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (τ : Fin p → K) :
    ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ ∀ a, aeval x (w a) = aeval x u * τ a := by
  have h : ∀ a, ∃ P Q : MvPolynomial ι ℚ, aeval x Q ≠ 0 ∧ aeval x P = aeval x Q * τ a := fun a => by
    obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x (τ a)).1 (top.ge trivial)
    by_cases z : aeval x Q = 0
    · exact ⟨0, 1, by simp, by rw [e, z, div_zero, mul_zero, map_zero]⟩
    · exact ⟨P, Q, z, by rw [e, mul_div_cancel₀ _ z]⟩
  choose P Q q0 e using h
  refine ⟨∏ a, Q a, fun a => P a * ∏ i ∈ Finset.univ.erase a, Q i, ?_, fun a => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => q0 a
  · rw [← Finset.mul_prod_erase _ Q (Finset.mem_univ a), map_mul, map_mul, e, mul_right_comm]

theorem power_series_lift_of_generators (sh : polynomial_size_dedekind_prime_condition) {F : Type} [Field F] [NumberField F] {S : ℝ} (S1 : 1 ≤ S) {y : F} (h : Pol_100 S y) :
    Height.logHeight₁ y ≤ 3 * Module.finrank ℚ F * Real.log S := by
  obtain ⟨⟨b, exi_122, coordinate_weight_family, i⟩, c⟩ := h
  have S0 : S ≠ 0 := (zero_lt_one.trans_le S1).ne'
  have n : ∀ ι : F →+* ℂ, ‖ι (b : F)‖ ≤ S := fun ι => by rwa [map_natCast, Complex.norm_natCast]
  have h1 := (sh F b).2.1 S S1 ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (b : ℤ)), n⟩
  have h2 := (sh F (b * y)).2.1 (S * S) (one_le_mul_of_one_le_of_one_le S1 S1) ⟨i, fun ι => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (n ι) (c ι) (norm_nonneg _) (zero_le_one.trans S1)⟩
  have h3 := Height.logHeight₁_mul_le (b : F)⁻¹ (b * y)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 exi_122.ne'), Height.logHeight₁_inv] at h3
  rw [Real.log_mul S0 S0] at h2
  linarith

theorem sum_sq_norm_inner_matrix_mul_vec_eq {T b : ℕ} {H : ℝ} (H1 : 1 ≤ H) : 1 ≤ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ∧ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ^ b ≤ H := by
  have l := Real.log_nonneg H1
  refine ⟨Real.one_le_exp (by positivity), ?_⟩
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (zero_lt_one.trans_le H1), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

end NumberFieldValuation_3
open siegel_locus_condition SmoothHypersurfaces_1.ValuedPolynomialMaps

theorem number_field_valuation_of_intermediate_bound : ReductionAndAtlasHypotheses → local_expansion_over_valuation_subrings → evaluated_ratio_log_height_bound → matrix_height_of_derivative_bounds := by
  intro o fb exists_rational_intertwiner_of_weight_vanishing s N n d a b r J a0 exi_122
  have exists_subst_hom_preserving_constant := o.matrix_action_on_polynomial
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, g_of_lefschetz_and_symmetric_operators⟩ := elim exists_subst_hom_preserving_constant o.valuation_integrality_4 s N (N - (n + 1)) d
  obtain ⟨c, hc⟩ := o.exists_finite_prime_witnesses (relation_monomials s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → cone_transform_condition n d a b (sum_relation_monomials y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → iterated_derivative_bound (N - (n + 1)) d O (sum_relation_monomials y)) → ∃ c₀ ≤ c, ∀ H : ℝ, 1 ≤ H →
      (∀ α, Pol_100 (H ^ J c₀) ((sum_relation_monomials y).coeff α)) → matrix_polynomial_height_bound c₀ (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c * H) (sum_relation_monomials y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨c₀, analytic_at_of_local_condition, h⟩ := h hr M M0 p go
      refine ⟨c₀, analytic_at_of_local_condition.trans le, fun H H1 sz => ?_⟩
      obtain ⟨L, _, _, _, γ, l, z⟩ := h H H1 sz
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l, fun α => local_congruence_of_intertwining (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (zero_le_one.trans H1)) (z α)⟩) (by
    intro K _ _ x top
    by_cases base_bound_of_witness : cone_transform_condition n d a b (sum_relation_monomials x)
    swap
    · obtain ⟨u, u0, h⟩ := NumberFieldValuation_3.exists_common_exceptional_integer exists_subst_hom_preserving_constant o.field_ring_condition_4 x top base_bound_of_witness
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuation_eq_one_iff_mem_and_inv]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, pow_mul_mem_of_span_mul_le o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, π, g, ind, pair_eq_code_of_equality, al, fr⟩ := fb s N n d a b K (sum_relation_monomials x) _ a0 exi_122 base_bound_of_witness ((Set.toFinite _).image _) fun T u O o v => ⟨sum_relation_monomials x, 1,
      (g_of_lefschetz_and_symmetric_operators K O x).2 ((tt O o).1 ⟨T, u, v⟩), (exists_subst_hom_preserving_constant s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw⟩ := NumberFieldValuation_3.adjoint_commutator_estimate top τ
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := o.specialise_1 s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = Fintype.card (relation_monomials s N d) * (3 * r * J b') := ⟨_, rfl⟩
    obtain ⟨u', a', mem_subfield_of_algebraic_sequence, h1⟩ := exists_rational_intertwiner_of_weight_vanishing K _ q p m x ψ τ π top ind pair_eq_code_of_equality (fun O o => by simpa only [tt O o] using fr O o) u₀ w r (T * b') hw
    obtain ⟨c, h_loc_19123, h3⟩ := exists_exponential_counting_parameters a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 mem_subfield_of_algebraic_sequence) u0, fun F _ _ y h ne hr M M0 _ go => ⟨b', h_loc_19123, fun H H1 sz => ?_⟩⟩
    rw [map_mul, map_mul] at ne
    obtain ⟨H', H2, l1, exists_square_decomposition_of_quartic⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨e1, e2⟩ := NumberFieldValuation_3.sum_sq_norm_inner_matrix_mul_vec_eq (T := T) (b := b') H1
    have cont_diff_at_smul_fderiv_apply : ∑ i, Height.logHeight₁ (y i) ≤ T * Real.log H := by
      refine (Finset.sum_le_card_nsmul _ _ (3 * r * Real.log (H ^ J b')) fun i _ => ?_).trans (le_of_eq ?_)
      · have := NumberFieldValuation_3.power_series_lift_of_generators o.logarithmic_height_condition_8 (one_le_pow₀ H1) (sz i.1)
        rwa [((exists_subst_hom_preserving_constant s N F 0).2.2.2.2.1 d y).2 i, hr] at this
      · rw [hT, Real.log_pow, nsmul_eq_mul, Finset.card_univ]
        push_cast
        ring
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y _ hr (one_le_mul_of_one_le_of_one_le H2 e1) h
      (by rw [map_mul]; exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne)) fun j => local_congruence_of_intertwining (by
        have k := (h1 F y M hr M0 h (by rw [map_mul]; exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne))
          (fun O v => (g_of_lefschetz_and_symmetric_operators F O y).1 (go O v)) j).trans (add_le_add le_rfl (div_le_div_of_nonneg_right cont_diff_at_smul_fderiv_apply (by positivity)))
        have mul_106 := l1 _ (sub_le_iff_le_add.2 k)
        rwa [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at mul_106) (o.logarithmic_height_condition_8 F _).1
    refine ⟨L, _, ‹_›, _, g', rk, fun α => local_congruence_of_intertwining ?_ (z' α)⟩
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul exists_square_decomposition_of_quartic e2 (by positivity) (by positivity))
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : relation_monomials s N d → K, sum_relation_monomials y = F := ⟨_, ((exists_subst_hom_preserving_constant s N K F).2.2.2.1 d p.multiadditive_extension).2.2.2⟩
  exact hc K y hr M M0 p go
end ProjectiveVarieties_1
