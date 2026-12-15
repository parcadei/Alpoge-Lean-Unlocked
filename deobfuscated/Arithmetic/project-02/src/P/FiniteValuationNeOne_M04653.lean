module
public import P.ProjectiveImageCriterion_M60333
public import P.FinitePlaceLeOneOfIsIntegral_M29416
public import P.DerivationConstraintOfEtale_M99100

@[expose] public section

noncomputable section

namespace w_arith.V.AffineRatioCover.ArithmeticHeights
open AbcStatement_1 NumberField Height IsDedekindDomain Module
open scoped Polynomial

theorem eval_binary_vandermonde {L : Type} [CommRing L] (y : Fin 2 → L) :
    MvPolynomial.aeval y (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
      MvPolynomial (Fin 2) ℤ) = y 0 * y 1 * (y 1 - y 0) := by
  simp

theorem compositum_tower_compatibility :
    IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) = ⊤ := by
  have hX : RatFunc.X ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) :=
    IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hp : ∀ p : ℚ[X],
      algebraMap ℚ[X] (RatFunc ℚ) p ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, algebra_map_ratfunc_constant]
      exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hX n)
  rw [eq_top_iff]
  intro f _
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hp _) (hp _)

def number_field_pair : Pair where
  K := RatFunc ℚ
  charZero := charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  integral_comparison_eq := compositum_tower_compatibility
  n := 1
  aev_100 := rat_func_derivation_basis
  r := 1
  g _ := MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)
  deg _ := 3
  homogeneous _ := ((MvPolynomial.isHomogeneous_X ℤ 0).mul (MvPolynomial.isHomogeneous_X ℤ 1)).mul
    ((MvPolynomial.isHomogeneous_X ℤ 1).sub (MvPolynomial.isHomogeneous_X ℤ 0))
  proper := ⟨0, by
    rw [eval_binary_vandermonde]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact mul_ne_zero RatFunc.X_ne_zero rat_func_var_sub_one_ne_zero⟩

def rational_field_element : number_field_pair.K := RatFunc.X

theorem rational_element_ne_zero : rational_field_element ≠ 0 := RatFunc.X_ne_zero

theorem rational_element_sub_one_ne_zero : rational_field_element - 1 ≠ 0 := rat_func_var_sub_one_ne_zero

theorem derivation_eq_sum_pderiv_2 : number_field_pair.aev_100 ⟨0, Nat.one_pos⟩ = rat_func_derivation := rat_mod_eq_rat_func_derivation _

theorem rational_generator_eq_one : number_field_pair.aev_100 ⟨0, Nat.one_pos⟩ rational_field_element = (1 : number_field_pair.K) := by
  rw [derivation_eq_sum_pderiv_2]
  exact rat_func_derivation_x

theorem deriv_coordinate_sub_one :
    number_field_pair.aev_100 ⟨0, Nat.one_pos⟩ (rational_field_element - 1) = (1 : number_field_pair.K) := by
  rw [map_sub, rational_generator_eq_one, Derivation.map_one_eq_zero, sub_zero]

def coordinate_minor_polynomial_1 : Fin 2 → number_field_pair.K := ![(rational_field_element - 1)⁻¹, (rational_field_element * (rational_field_element - 1))⁻¹]

theorem chart_condition_of_mem (P : Pair) {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b)} {y : P.K}
    (hy : y ∈ P.exists_chart_for_parameter_fiber b) : P.chart_fiber_condition b q y :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hy⟩

theorem aeval_normalized_coordinates (b : Fin (number_field_pair.M + 1)) (j : Fin number_field_pair.r) :
    MvPolynomial.aeval (fun i => number_field_pair.x i / number_field_pair.x b) (number_field_pair.g j) =
      1 / number_field_pair.x b * (rational_field_element / number_field_pair.x b) *
        (rational_field_element / number_field_pair.x b - 1 / number_field_pair.x b) :=
  eval_binary_vandermonde _

theorem inv_coordinate_mem_chart (b : Fin (number_field_pair.M + 1)) :
    1 / number_field_pair.x b ∈ number_field_pair.exists_chart_for_parameter_fiber b :=
  Algebra.subset_adjoin ⟨0, rfl⟩

theorem div_coordinate_mem_chart_2 (b : Fin (number_field_pair.M + 1)) :
    rational_field_element / number_field_pair.x b ∈ number_field_pair.exists_chart_for_parameter_fiber b :=
  Algebra.subset_adjoin ⟨1, rfl⟩

theorem coordinate_at_chart_prime (b : Fin (number_field_pair.M + 1)) (q : PrimeSpectrum (number_field_pair.exists_chart_for_parameter_fiber b)) :
    number_field_pair.chart_height_condition b q rational_field_element := by
  have hb : number_field_pair.x b ≠ 0 := number_field_pair.x_ne b
  have hX : rational_field_element ≠ 0 := rational_element_ne_zero
  have h0 := inv_coordinate_mem_chart b
  have h1 := div_coordinate_mem_chart_2 b
  refine ⟨hX, fun j => ⟨1, chart_condition_of_mem _ ?_, chart_condition_of_mem _ ?_⟩⟩ <;> rw [pow_one, aeval_normalized_coordinates]
  · convert mul_mem (mul_mem h1 h1) (sub_mem h1 h0) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) (sub_mem h1 h0) using 1
    field_simp

theorem coordinate_sub_one_at_chart_prime (b : Fin (number_field_pair.M + 1)) (q : PrimeSpectrum (number_field_pair.exists_chart_for_parameter_fiber b)) :
    number_field_pair.chart_height_condition b q (rational_field_element - 1) := by
  have hb : number_field_pair.x b ≠ 0 := number_field_pair.x_ne b
  have hX : rational_field_element ≠ 0 := rational_element_ne_zero
  have hX1 : rational_field_element - 1 ≠ 0 := rational_element_sub_one_ne_zero
  have h0 := inv_coordinate_mem_chart b
  have h1 := div_coordinate_mem_chart_2 b
  refine ⟨hX1, fun j => ⟨1, chart_condition_of_mem _ ?_, chart_condition_of_mem _ ?_⟩⟩ <;> rw [pow_one, aeval_normalized_coordinates]
  · convert mul_mem h1 (mul_mem (sub_mem h1 h0) (sub_mem h1 h0)) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) h1 using 1
    field_simp

theorem jacobian_eq_log_deriv_first (v : Fin number_field_pair.n → number_field_pair.K) :
    number_field_pair.der_117 v =
      number_field_pair.aev_100 ⟨0, Nat.one_pos⟩ (v ⟨0, Nat.one_pos⟩) / v ⟨0, Nat.one_pos⟩ :=
  Matrix.det_fin_one _

theorem regular_coordinate_minor_differential (i : Fin 2) : number_field_pair.is_regular_differential 1 0 (coordinate_minor_polynomial_1 i) := by
  intro b q
  refine ⟨2, ![1, if i = 0 then 0 else -1], fun a _ _ => ![rational_field_element - 1, rational_field_element] a, ?_, ?_, ?_⟩
  · intro a
    apply chart_condition_of_mem
    fin_cases a <;> fin_cases i <;> simp
  · intro a e k
    fin_cases a
    exacts [coordinate_sub_one_at_chart_prime b q, coordinate_at_chart_prime b q]
  · have hX : rational_field_element ≠ 0 := rational_element_ne_zero
    have hX1 : rational_field_element - 1 ≠ 0 := rational_element_sub_one_ne_zero
    rw [pow_zero, div_one, Fin.sum_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, jacobian_eq_log_deriv_first,
      jacobian_eq_log_deriv_first]
    fin_cases i <;> simp [coordinate_minor_polynomial_1, rational_generator_eq_one, deriv_coordinate_sub_one]
    field_simp
    ring

def regular_at_subalgebra {F : Type} [Field F] [Algebra ℚ F] (x : F) : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0}
  mul_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a * b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  add_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a + b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_add_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  algebraMap_mem' r := by
    show Polynomial.eval₂ (algebraMap ℚ F) x (RatFunc.denom _) ≠ 0
    rw [← algebra_map_ratfunc_constant, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero

def eval_nested_mv_polynomial {F : Type} [Field F] [Algebra ℚ F] (x : F) : regular_at_subalgebra x →ₐ[ℚ] F where
  toFun f := RatFunc.eval (algebraMap ℚ F) x f
  map_one' := by
    show RatFunc.eval (algebraMap ℚ F) x 1 = 1
    simp
  map_mul' f g := RatFunc.eval_mul _ _ f.2 g.2
  map_zero' := by
    show RatFunc.eval (algebraMap ℚ F) x 0 = 0
    simp
  map_add' f g := RatFunc.eval_add _ _ f.2 g.2
  commutes' r := by
    show RatFunc.eval (algebraMap ℚ F) x (algebraMap ℚ (RatFunc ℚ) r) = algebraMap ℚ F r
    rw [← algebra_map_ratfunc_constant, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_C]

theorem exists_specialization_away_from_polynomial (U : number_field_pair.CoordinateSubalgebra coordinate_minor_polynomial_1) :
    ∃ h : ℚ[X], h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F), Polynomial.aeval x h ≠ 0 →
      ∃ φ : U.A →ₐ[ℚ] F, φ ⟨RatFunc.X, U.coordinate_mem_linear_filtration 1⟩ = x := by
  classical
  obtain ⟨s, hs⟩ := U.fg
  change Finset (RatFunc ℚ) at s
  refine ⟨∏ f ∈ s, f.denom, Finset.prod_ne_zero_iff.mpr fun f _ => RatFunc.denom_ne_zero f, ?_⟩
  intro F _ _ x hx
  have hle : U.A ≤ regular_at_subalgebra x := by
    rw [← hs]
    refine Algebra.adjoin_le fun f hf => ?_
    show Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_finsetProd] at hx
    exact Finset.prod_ne_zero_iff.mp hx f hf
  refine ⟨(eval_nested_mv_polynomial x).comp (Subalgebra.inclusion hle), ?_⟩
  show RatFunc.eval (algebraMap ℚ F) x RatFunc.X = x
  exact RatFunc.eval_X _ _

variable {F : Type} [Field F] [NumberField F]

theorem one_lt_valuation_inv_1 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

theorem finite_valuation_ne_one_2 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v wed_100
  simp only [Set.mem_ofPred_eq] at wed_100
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne wed_100 with h | h
  · exact Or.inr (one_lt_valuation_inv_1 hx h)
  · exact Or.inl h

theorem finsum_le_of_predicate_imp {α : Type} {p q : α → Prop} {g : α → ℝ} (hq : {a | q a}.Finite)
    (hpq : ∀ a, p a → q a) (hg : ∀ a, 0 ≤ g a) : (∑ᶠ (a) (_ : p a), g a) ≤ ∑ᶠ (a) (_ : q a), g a := by
  have hp : {a | p a}.Finite := hq.subset hpq
  change (∑ᶠ a ∈ {a | p a}, g a) ≤ ∑ᶠ a ∈ {a | q a}, g a
  rw [finsum_mem_eq_finite_toFinset_sum _ hp, finsum_mem_eq_finite_toFinset_sum _ hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => by simpa using hpq a (by simpa using ha)) (fun a _ _ => hg a)

theorem projective_height_le_log_radical {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (y : Fin (number_field_pair.M + 1) → F)
    (hy0 : y 0 = 1) (hy1 : y 1 = x) : number_field_pair.projective_height_1 y ≤ logarithmicRadical_1 x := by
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    ((finite_valuation_ne_one_2 hx0).union (finite_valuation_ne_one_2 (sub_ne_zero.mpr hx1))).subset
      (fun v wed_100 => wed_100)
  have hg : MvPolynomial.aeval y (number_field_pair.g ⟨0, Nat.one_pos⟩) = y 0 * y 1 * (y 1 - y 0) :=
    eval_binary_vandermonde _
  unfold Pair.projective_height_1 logarithmicRadical_1
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast Module.finrank_pos)]
  refine finsum_le_of_predicate_imp hS ?_ (fun v => Real.log_natCast_nonneg _)
  intro v wed_100
  by_contra eva_108
  simp only [ne_eq, not_or, not_not] at eva_108
  have hyb : ∀ b : Fin (number_field_pair.M + 1), v.valuation F (y b) = 1 := by
    intro b
    have hM : number_field_pair.M = 1 := rfl
    rcases b with ⟨_ | _ | k, hk⟩
    · have e : y ⟨0, hk⟩ = 1 := hy0
      rw [e, map_one]
    · have e : y ⟨1, hk⟩ = x := hy1
      rw [e, eva_108.1]
    · omega
  obtain ⟨b, hb⟩ := wed_100 ⟨0, Nat.one_pos⟩
  rw [hg, hy0, hy1, hyb b] at hb
  simp [eva_108.1, eva_108.2] at hb

end w_arith.V.AffineRatioCover.ArithmeticHeights

namespace w_arith.V.AffineRatioCover
open AbcStatement_1 NumberField Height Module ArithmeticHeights

theorem number_field_height_condition_9 : number_field_moment_condition := by
  refine ⟨number_field_pair, coordinate_minor_polynomial_1, regular_coordinate_minor_differential, fun U => ?_⟩
  obtain ⟨h, hh, hφ⟩ := exists_specialization_away_from_polynomial U
  obtain ⟨B, hB⟩ := exists_height_bound_of_root hh
  refine ⟨B, ?_⟩
  intro d ε err hU F _ _ hd x hx0 hx1
  by_cases hxh : Polynomial.aeval x h = 0
  · exact Or.inl (hB F x hxh)
  right
  obtain ⟨φ, h_loc_20884⟩ := hφ F x hxh
  have h_loc_3325 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hX : rational_field_element ≠ 0 := rational_element_ne_zero
  have hX1 : rational_field_element - 1 ≠ 0 := rational_element_sub_one_ne_zero
  have h_le_170 : φ ⟨number_field_pair.x 0, U.coordinate_mem_linear_filtration 0⟩ = 1 := by
    have e : (⟨number_field_pair.x 0, U.coordinate_mem_linear_filtration 0⟩ : U.A) = 1 := Subtype.ext rfl
    rw [e, map_one]
  have hφ1 : φ ⟨number_field_pair.x 1, U.coordinate_mem_linear_filtration 1⟩ = x := h_loc_20884
  have eq_zero_of_rat_mul_integral : φ ⟨coordinate_minor_polynomial_1 0, U.coeff_mem_ring 0⟩ = (x - 1)⁻¹ := by
    have e : (⟨coordinate_minor_polynomial_1 0, U.coeff_mem_ring 0⟩ : U.A) * (⟨number_field_pair.x 1, U.coordinate_mem_linear_filtration 1⟩ - 1) = 1 :=
      Subtype.ext (show (rational_field_element - 1)⁻¹ * (rational_field_element - 1) = (1 : number_field_pair.K) from inv_mul_cancel₀ hX1)
    have e' := congrArg φ e
    rw [map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have hf1 : φ ⟨coordinate_minor_polynomial_1 1, U.coeff_mem_ring 1⟩ = (x * (x - 1))⁻¹ := by
    have e : (⟨coordinate_minor_polynomial_1 1, U.coeff_mem_ring 1⟩ : U.A) *
        (⟨number_field_pair.x 1, U.coordinate_mem_linear_filtration 1⟩ * (⟨number_field_pair.x 1, U.coordinate_mem_linear_filtration 1⟩ - 1)) = 1 :=
      Subtype.ext (show (rational_field_element * (rational_field_element - 1))⁻¹ * (rational_field_element * (rational_field_element - 1)) = (1 : number_field_pair.K) from
        inv_mul_cancel₀ (mul_ne_zero hX hX1))
    have e' := congrArg φ e
    rw [map_mul, map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun i => φ ⟨number_field_pair.x i, U.coordinate_mem_linear_filtration i⟩) = (![1, x] : Fin 2 → F) := by
    funext i
    change Fin 2 at i
    fin_cases i
    exacts [h_le_170, hφ1]
  have com_102 : (fun i => φ ⟨coordinate_minor_polynomial_1 i, U.coeff_mem_ring i⟩) = (x * (x - 1))⁻¹ • ![x, 1] := by
    funext i
    fin_cases i
    · show φ ⟨coordinate_minor_polynomial_1 0, U.coeff_mem_ring 0⟩ = (x * (x - 1))⁻¹ * x
      rw [eq_zero_of_rat_mul_integral]
      field_simp
    · show φ ⟨coordinate_minor_polynomial_1 1, U.coeff_mem_ring 1⟩ = (x * (x - 1))⁻¹ * 1
      rw [hf1, mul_one]
  have h_loc_14615 : ![1, x] = x • ![x⁻¹, 1] := by
    funext i
    fin_cases i
    · show (1 : F) = x * x⁻¹
      rw [mul_inv_cancel₀ hx0]
    · show x = x * 1
      rw [mul_one]
  have coefficient_norm_4 : logHeight ((x * (x - 1))⁻¹ • ![x, 1]) = logHeight₁ x := by
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (mul_ne_zero hx0 h_loc_3325)), logHeight₁_eq_logHeight]
  have hL2 : logHeight ![1, x] = logHeight₁ x := by
    rw [h_loc_14615, logHeight_smul_eq_logHeight _ hx0, ← logHeight₁_eq_logHeight, logHeight₁_inv]
  have h_loc_12180 : logHeight (fun i => φ ⟨number_field_pair.x i, U.coordinate_mem_linear_filtration i⟩) = logHeight₁ x := by
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact hL2
  have key := hU F hd φ
  rw [com_102, coefficient_norm_4, h_loc_12180] at key
  have hT := projective_height_le_log_radical hx0 hx1 (fun i => φ ⟨number_field_pair.x i, U.coordinate_mem_linear_filtration i⟩) h_le_170 hφ1
  have h_loc_19600 : ht x = logHeight₁ x / d := by rw [ht, hd]
  rw [h_loc_19600]
  push_cast at key
  have e : (1 - ε) * (logHeight₁ x / d) = logHeight₁ x / d - ε * (logHeight₁ x / d) := by ring
  rw [e]
  linarith

end w_arith.V.AffineRatioCover
