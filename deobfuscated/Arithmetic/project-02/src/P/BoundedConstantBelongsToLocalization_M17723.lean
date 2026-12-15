import P.Value_M29088

noncomputable section
namespace w_arith.UniformTestBounds.PadicValuationIdentities
open has_bounded_polynomial_representation.V Module IsLocalRing ValuedLinearIndependence_1 Filter
open scoped Classical

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

theorem polarization_eq_sub (φ : F) (P : PadicComplexValuation k F) : (exists_monic_division_degree_bound k φ)⁻ P = max (-P.valuation_pow_degree_le_of_total_degree_le φ) 0 := by
  rw [← local_order_eq_valuation_exponent]; rfl

theorem pole_part_eq_zero_of_le_one {φ : F} {P : PadicComplexValuation k F} (h : P.1 φ ≤ 1) : (exists_monic_division_degree_bound k φ)⁻ P = 0 := by
  have := (P.valuation_exponent_nonneg φ).2 h
  rw [polarization_eq_sub]; omega

theorem one_le_pole_part_of_not_le_one {φ : F} {P : PadicComplexValuation k F} (h : ¬ P.1 φ ≤ 1) : 1 ≤ (exists_monic_division_degree_bound k φ)⁻ P := by
  have := mt (P.valuation_exponent_nonneg φ).1 h
  rw [polarization_eq_sub]; omega

theorem eventually_mem_theta_translate {φ y : F} (h : ∀ P : PadicComplexValuation k F, P.1 φ ≤ 1 → P.1 y ≤ 1) :
    ∀ᶠ n : ℤ in atTop, y ∈ galois_double_theta_translate (n • (exists_monic_division_degree_bound k φ)⁻) := by
  obtain ⟨E, inverse_matrix_relations, hE⟩ := exists_effective_divisor (k := k) y
  have : ∀ᶠ n : ℤ in atTop, ∀ P ∈ E.support, E P ≤ n :=
    (eventually_all_finset _).2 fun P _ => eventually_ge_atTop _
  filter_upwards [this, eventually_ge_atTop 0] with n hn n0 P
  change P.1 y ≤ WithZero.exp (n * (exists_monic_division_degree_bound k φ)⁻ P)
  by_cases s : P.1 φ ≤ 1
  · simpa [pole_part_eq_zero_of_le_one s] using h P s
  · refine (hE P).trans (WithZero.exp_le_exp.2 (le_trans ?_ (le_mul_of_one_le_right n0 (one_le_pole_part_of_not_le_one s))))
    by_cases z : P ∈ E.support
    · exact hn P z
    · rwa [Finsupp.notMem_support_iff.1 z]

theorem exists_le_degree_pole_part_add_nsmul {φ : F} (h : Transcendental k φ) (a : ℤ) :
    ∀ᶠ n : ℤ in atTop, a ≤ ((exists_monic_division_degree_bound k φ)⁻ + n • (exists_monic_division_degree_bound k φ)⁻).degree := by
  have := finite_dimensional_adjoin_transcendental h
  have : (1 : ℤ) ≤ (exists_monic_division_degree_bound k φ)⁻.degree := by
    rw [degree_eq_finrank h]; exact_mod_cast finrank_pos
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 0] with n hn n0
  have := le_mul_of_one_le_right n0 this
  rw [map_add, map_zsmul, smul_eq_mul]
  omega

theorem exists_section_with_prescribed_valuation [CharZero k] (blo_104 : NormalizedMomentBounds) (D : Isr_100 k F) (A : Finset (PadicComplexValuation k F)) {P : PadicComplexValuation k F} (hP : P ∉ A)
    (hd : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) + 1 + A.card ≤ D.degree) :
    ∃ y ∈ galois_double_theta_translate D, P.1 y = WithZero.exp (D P - 1) ∧ ∀ R ∈ A, R.1 y ≤ WithZero.exp (D R - 1) := by
  have d1 : (D - ∑ R ∈ insert P A, field_range_le_of_ratios_generate R).degree = D.degree - (A.card + 1) := by
    rw [map_sub, degree_sum_points_eq_card, Finset.card_insert_of_notMem hP]; rfl
  have d2 : (D - ∑ R ∈ insert P A, field_range_le_of_ratios_generate R - field_range_le_of_ratios_generate P).degree = D.degree - (A.card + 1) - 1 := by
    rw [map_sub, d1, Finsupp.degree_single]
  have e1 := (blo_104 k F).1 _ (le_of_le_of_eq (by omega) d1.symm)
  have e2 := (blo_104 k F).1 _ (le_of_le_of_eq (by omega) d2.symm)
  obtain ⟨y, h1, h2⟩ := SetLike.not_le_iff_exists.1 fun le : galois_double_theta_translate (D - ∑ R ∈ insert P A, field_range_le_of_ratios_generate R) ≤
      galois_double_theta_translate (D - ∑ R ∈ insert P A, field_range_le_of_ratios_generate R - field_range_le_of_ratios_generate P) => by
    have := Submodule.finrank_mono le
    unfold lie_residual_commutes at e1 e2
    omega
  refine ⟨y, theta_translate_mono (fun R => ?_) h1, ?_, fun R hR => ?_⟩
  · rw [Finsupp.sub_apply, sum_point_divisors_apply]; split_ifs <;> omega
  · rw [valuation_eq_exp_divisor h1 h2, Finsupp.sub_apply, sum_point_divisors_apply, ite_eq_left (Finset.mem_insert_self _ _)]
  · have := mem_divisor_space_iff.1 h1 R
    rwa [Finsupp.sub_apply, sum_point_divisors_apply, ite_eq_left (Finset.mem_insert_of_mem hR)] at this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {U : ValuationSubring L}

theorem mem_of_mem_generated_subring {φ x : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) (hx : x ∈ gen W.toSubring {φ}) :
    x ∈ exists_column_choice_for_det_product W f U := Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
  rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem bounded_constant_belongs_to_localization {a : K} (h : a ∈ W) : algebraMap K L a ∈ exists_column_choice_for_det_product W f U :=
  (U.mem_or_inv_mem f).elim (fun e => mem_of_mem_generated_subring (.inl rfl) e (algebra_map_mem_gen_1 h))
    fun e => mem_of_mem_generated_subring (.inr rfl) e (algebra_map_mem_gen_1 h)

end w_arith.UniformTestBounds.PadicValuationIdentities
