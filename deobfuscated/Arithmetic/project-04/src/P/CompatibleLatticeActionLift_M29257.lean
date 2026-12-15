import P.CoreHypothesis_M26435
import P.FiniteOfSeparatingValuations_M68881

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.NumberFieldPlace_1.Y
open MvPolynomial IntermediateField Set GT UniformBounds_1 Module NumberField w_arith.HeightTransfer_1
theorem large_degree_field_bound (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (sub : parabolic_automorphism_condition) (V : ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition) {G : ℕ → ℕ} (mono : Monotone G) (Lv : w_arith.ProjectiveHeights_1.height_alternative_with_auxiliary_family G)
    {g m M n : ℕ} (l : 2 ^ 2 ^ (g + 12) ≤ m) {K : Type} [Field K] [CharZero K] (preserves_invariant_tensors : M ≤ g) (x : Fin M → K) (T : Fin n → Fin M)
    (top : adjoin ℚ (range x) = ⊤) (tb : IsTranscendenceBasis ℚ (x ∘ T)) (sz : ∀ b, IntegralPolynomials.EffectiveForm_1.Alg_102 g (x ∘ T) (x b)) (gt : GeneralType_1 ℚ K)
    (F : Type) [Field F] [NumberField F] (y : Fin M → F) (dg : finrank ℚ F ≤ g) (derivative_transformed_section : (discr F).natAbs ≤ g) (sp : ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℚ x ≤ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℚ y) :
    IntegralPolynomials.EffectiveForm_1.Exceptional_1 (G (m + (g + 1) + g) * (g + 1)) (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ (G (m + (g + 1) + g) * (g + 1) : ℕ) := by
  have valuation_prime_pow_mul_le : n ≤ M := by simpa using Fintype.card_le_of_injective T tb.1.injective.of_comp
  have l' : 2 ^ 2 ^ (n + 12) ≤ m := (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (valuation_prime_pow_mul_le.trans preserves_invariant_tensors) 12))).trans l
  have m0 : 0 < m := (Nat.two_pow_pos _).trans_le l
  obtain ⟨D, exists_valuation_comparison_family, f, r, ind⟩ := exists_derivations_and_nonzero_family exists_homogeneous_of_bounded_polynomial sub V tb gt l'
  clear l l'
  obtain ⟨B, hB⟩ := is_transcendence_basis_of_algebraic exists_valuation_comparison_family
  let X : EquivariantResidueModel M :=
    { K := K, n := n, x := Fin.cons 1 x, T := fun i => (T i).succ, D := B, one := rfl
      top := top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)))
      basis := tb
      dual := fun i j => by rw [hB]; exact exists_valuation_comparison_family.dual i j }
  have size : X.Pol_100 (m + (g + 1)) := fun b => by
    refine Fin.cases ?_ (fun b => ?_) b
    · exact exceptional_mono_of_le (product_bound_of_factorization_1 (x ∘ T)) (by omega)
    · exact exceptional_mono_of_le (sz b) (by omega)
  have sec : ∀ i, X.Wei_100 (fun _ : Fin 1 => 1) m 0 (f i) := fun i O b exists_monic_division_degree_bound _ _ => by
    obtain ⟨-, mul_le_small_rpow, w, -, h⟩ := exists_monic_division_degree_bound
    obtain ⟨u, p, q, c⟩ := exists_unit_coordinates_with_integral_ratio (r i).2 (r i).1 m0 (valuation_bound_of_independent_coordinates dvd_of_frequently_pow_dvd gt.1 (r := n - 1) w tb (by omega) mul_le_small_rpow h)
    have e : X.hilbert_growth_and_card_bound u = ValuedFieldExtensions_6.eval_coordinate_pair D u := (Matrix.det_transpose _).symm.trans (congrArg Matrix.det (Matrix.ext fun i j => by
      show B i (u j) / u j = D i (u j) / u j
      rw [hB]))
    refine ⟨u, e.trans_ne p, ?_, fun _ => c⟩
    rw [e, pow_zero, one_mul]
    exact q
  have c0 : count_1 (fun _ : Fin 1 => 1) (fun _ => 0) (Fin.cons 1 y : Fin (M + 1) → F) = 0 := by
    unfold w_arith.HeightTransfer_1.count_1
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    refine finite_of_separating_valuations fun h => ?_
    obtain ⟨b, h⟩ := h 0
    simp at h
  refine (Lv (m + (g + 1)) M 1 m (fun _ => 1) (fun _ => 0) X f ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, bounded_one _⟩, fun i => i.elim0⟩ size m0
    (by omega) ⟨0, by rw [map_one]; exact one_ne_zero⟩ sec ind F (Fin.cons 1 y) fun P e => (exists_nonzero_integer_specialization y P).symm.trans
      (RingHom.mem_ker.1 (sp (RingHom.mem_ker.2 ((exists_nonzero_integer_specialization x P).trans e))))).imp (fun h => ?_) fun h i => add_mul_pow_le_scaled_ceil_bound derivative_transformed_section ((pointed_extension_bound y i).trans (h.trans ?_))
  · exact exceptional_mono_of_le (t := y ∘ T) h ((mono (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ g.succ_pos))
  · rw [c0, mul_zero, zero_add]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (Nat.add_le_add_left dg _))) (add_nonneg zero_le_one ?_)
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
theorem compatible_lattice_action_lift (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (sub : UniformBounds_1.parabolic_automorphism_condition) : UniformPoints_1.Y.core_hypothesis_7 := fun V Lv =>
  ⟨fun g => ack 19 (2 ^ 2 ^ (g + 12) + (g + 1) + g + 5) * (g + 1), bound, fun _ _ _ _ _ preserves_invariant_tensors _ x T top tb sz gt F _ _ y dg derivative_transformed_section sp =>
    large_degree_field_bound exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd sub V (G := fun g => ack 19 (g + 5)) (fun _ _ h => ack_mono_right 19 (Nat.add_le_add_right h 5)) Lv le_rfl preserves_invariant_tensors x T top tb sz gt F y dg derivative_transformed_section sp⟩
end UniformPoints_1.NumberFieldPlace_1.Y
