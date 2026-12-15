import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuedLinearIndependence_1
open has_bounded_polynomial_representation.V Module
open scoped Classical

theorem linear_independence_in_kernel {k A I : Type} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A] [Fintype I]
    (δ : A →ₗ[k] (I → k)) (hδ : Function.Surjective δ) {n : ℕ} (r : Fin n → A) (hr : LinearIndependent k r)
    (h0 : ∀ i, δ (r i) = 0) (hn : finrank k A ≤ n + Fintype.card I) {y : A} (hy : δ y = 0) :
    y ∈ Submodule.span k (Set.range r) := by
  have le : Submodule.span k (Set.range r) ≤ LinearMap.ker δ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h0 i
  have e1 := LinearMap.finrank_range_add_finrank_ker δ
  rw [LinearMap.range_eq_top.2 hδ, finrank_top, finrank_fintype_fun_eq_card] at e1
  have e2 := finrank_span_eq_card hr
  rw [Fintype.card_fin] at e2
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact hy

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem height_lower_bound_matrix_log {D : Isr_100 k F} {P : PadicComplexValuation k F} {t y : F} (ht : t ≠ 0) (hD : D P = -P.valuation_pow_degree_le_of_total_degree_le t) (hy : y ∈ galois_double_theta_translate D) :
    P.1 (y / t) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ht), P.valuation_eq_exp_neg_valuation_exponent ht, ← hD]
  exact hy P

omit [IsAlgClosed k] [Mie_100 k F] in
theorem valuation_div_lt_one_of_exp_bound {P : PadicComplexValuation k F} {t y : F} {n : ℤ} (ht : t ≠ 0) (hD : n < -P.valuation_pow_degree_le_of_total_degree_le t) (hy : P.1 y ≤ WithZero.exp n) :
    P.1 (y / t) < 1 := by
  rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 ht), P.valuation_eq_exp_neg_valuation_exponent ht]
  exact hy.trans_lt (WithZero.exp_lt_exp.2 hD)

def value_1 (D : Isr_100 k F) (P : PadicComplexValuation k F) (t : F) (ht : t ≠ 0) (hD : D P = -P.valuation_pow_degree_le_of_total_degree_le t) : galois_double_theta_translate D →ₗ[k] k where
  toFun y := P.ev (y / t)
  map_add' y z := by
    rw [Submodule.coe_add, add_div, P.ev_add (height_lower_bound_matrix_log ht hD y.2) (height_lower_bound_matrix_log ht hD z.2)]
  map_smul' a y := by
    rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc, P.ev_mul_congr (valuation_algebra_map_le_one_3 P a) (height_lower_bound_matrix_log ht hD y.2),
      P.eval_eq_quadratic_remainder (a := a) (by simp)]
    rfl

omit [IsAlgClosed k] [Mie_100 k F] in
theorem sum_point_divisors_apply (A : Finset (PadicComplexValuation k F)) (P : PadicComplexValuation k F) : (∑ R ∈ A, field_range_le_of_ratios_generate R) P = if P ∈ A then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem degree_sum_points_eq_card (A : Finset (PadicComplexValuation k F)) : (∑ R ∈ A, field_range_le_of_ratios_generate R).degree = A.card := by
  simp [map_sum]

theorem analytic_interpolation_of_height_bound [CharZero k] (blo_104 : NormalizedMomentBounds) (D : Isr_100 k F) (A : Finset (PadicComplexValuation k F)) (t : PadicComplexValuation k F → F)
    (ht : ∀ P, t P ≠ 0) (hD : ∀ P, D P = -P.valuation_pow_degree_le_of_total_degree_le (t P)) (hd : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 1 + A.card ≤ D.degree)
    (w : PadicComplexValuation k F → k) : ∃ y ∈ galois_double_theta_translate D, ∀ P ∈ A, P.ev (y / t P) = w P := by
  obtain ⟨y, hy, h⟩ := (blo_104 k F).2 D (D - ∑ R ∈ A, field_range_le_of_ratios_generate R) (fun P => by
      rw [Finsupp.sub_apply, sum_point_divisors_apply]; split_ifs <;> omega) (by rw [map_sub, degree_sum_points_eq_card]; omega)
    (fun P => algebraMap k F (w P) * t P) (fun P => by
      rw [map_mul, P.valuation_eq_exp_neg_valuation_exponent (ht P), ← hD]
      exact mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P _))
  refine ⟨y, hy, fun P hP => P.eval_eq_quadratic_remainder ?_⟩
  have := valuation_div_lt_one_of_exp_bound (P := P) (ht P) (n := (D - ∑ R ∈ A, field_range_le_of_ratios_generate R) P) (by
    rw [Finsupp.sub_apply, sum_point_divisors_apply, ite_eq_left hP, hD]; omega) (h P)
  rw [Valuation.map_sub_swap]
  simpa [sub_div, ht P] using this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem witness_mk_injective (V : ValuationExtensionWithFrame L W) : Function.Injective fun P => (⟨V, P⟩ : PolynomialIdentityWitness L W) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj e).2

def exists_nearby_value_with_bounded_finset (N : Finset (PolynomialIdentityWitness L W)) (V : ValuationExtensionWithFrame L W) : Finset (PadicComplexValuation (IsLocalRing.ResidueField W) V.extended_coordinate_values) :=
  N.preimage (fun P => ⟨V, P⟩) (witness_mk_injective V).injOn

theorem mem_glued_image_iff {N : Finset (PolynomialIdentityWitness L W)} {V : ValuationExtensionWithFrame L W} {P} : P ∈ exists_nearby_value_with_bounded_finset N V ↔ ⟨V, P⟩ ∈ N := Finset.mem_preimage

theorem root_fiber_cardinality {f : L} {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q) (V : ValuationExtensionWithFrame L W) :
    ((exists_nearby_value_with_bounded_finset ν.N V).card : ℤ) ≤ ν.filtration_data_of_injective_cast V :=
  Int.ofNat_le.2 (Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : PolynomialIdentityWitness L W))
    (fun P hP => by simpa using mem_glued_image_iff.1 hP) (witness_mk_injective V).injOn)

theorem residue_sum_smul_2 (V : ValuationExtensionWithFrame L W) {n : ℕ} (e : Fin n → L) (he : ∀ i, e i ∈ V.V) (a : Fin n → W) :
    (∑ i, (a i : K) • e i) ∈ V.V ∧
      V.dist_le_of_rare_residue_error (∑ i, (a i : K) • e i) = ∑ i, IsLocalRing.residue W (a i) • V.dist_le_of_rare_residue_error (e i) := by
  have e1 : (∑ i, (a i : K) • e i) = ((∑ i, V.exists_adjoin_lift (a i) * ⟨e i, he i⟩ : V.V) : L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [e1, V.dist_le_of_rare_residue_error_eq_residue, map_sum]
  refine ⟨Subtype.property _, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [map_mul, V.residue_map_eq_residue_of_mem (he i), Algebra.smul_def]
  rfl

end w_arith.UniformTestBounds.ValuedLinearIndependence_1
