module
public import P.PrimitiveElementPresentation_M09767
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
open MvPolynomial w_arith.V.EffectiveForm_1
open scoped Nat

theorem prime_zero_locus_root {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (exists_nearby_value_with_bounded_finset w u ω).IsPrime) (ω : ℂ)
    (hω : Polynomial.aeval ω Φ = 0) (r : Polynomial ℤ) (hr : Polynomial.aeval (aeval w u) r = 0) :
    Polynomial.aeval ω r = 0 := by
  by_contra eva_108
  have hmem : map_int_coefficients ℂ (Polynomial.aeval u r) ∈ exists_nearby_value_with_bounded_finset w u ω := by
    refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker]
    rw [← Polynomial.aeval_algHom_apply]
    exact hr
  have h_mem_1440 : map_int_coefficients ℂ (Polynomial.aeval u r) = Polynomial.aeval (map_int_coefficients ℂ u) r :=
    (Polynomial.aeval_algHom_apply (map_int_coefficients ℂ (σ := ι)).toIntAlgHom u r).symm
  have hconst : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) = Polynomial.aeval (C ω : MvPolynomial ι ℂ) r :=
    (Polynomial.aeval_algHom_apply (C : ℂ →+* MvPolynomial ι ℂ).toIntAlgHom ω r).symm
  have hsub : map_int_coefficients ℂ (Polynomial.aeval u r) - C (Polynomial.aeval ω r) ∈ exists_nearby_value_with_bounded_finset w u ω := by
    refine Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ?_)
    rw [h_mem_1440, hconst, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  have hunit : IsUnit (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) := (Ne.isUnit eva_108).map C
  have h_loc_1858 : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) ∈ exists_nearby_value_with_bounded_finset w u ω := by
    simpa using (exists_nearby_value_with_bounded_finset w u ω).sub_mem hmem hsub
  exact (hC ω hω).ne_top (Ideal.eq_top_of_isUnit_mem _ h_loc_1858 hunit)

theorem specialization_of_prime_zero_loci {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hΦ : Φ.Monic) (h_arg_8078 : Polynomial.aeval u Φ ∈ witt_constraint_polynomials w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (exists_nearby_value_with_bounded_finset w u ω).IsPrime) (k : Type) [Field k] (ω : k)
    (hω : Polynomial.aeval ω Φ = 0) : compatible_ring_elements (aeval w u) ω := by
  intro r hr
  set f : ℤ →+* ℂ := algebraMap ℤ ℂ
  have hsplit := (IsAlgClosed.splits (Φ.map f)).eq_prod_roots_of_monic (hΦ.map f)
  have hdvd : Φ ∣ r ^ (Φ.map f).roots.card := by
    rw [← Polynomial.map_dvd_map f f.injective_int hΦ]
    have h1 : ((Φ.map f).roots.map fun a => Polynomial.X - Polynomial.C a).prod ∣
        ((Φ.map f).roots.map fun _ => r.map f).prod := by
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun a ha => ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      refine prime_zero_locus_root w u Φ hC a ?_ r hr
      rw [Polynomial.mem_roots (hΦ.map f).ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at ha
      exact ha
    rw [Multiset.map_const', Multiset.prod_replicate, ← hsplit] at h1
    rwa [Polynomial.map_pow]
  have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hω
  rw [map_pow] at h0
  exact eq_zero_of_pow_eq_zero h0

def univariate_to_mv_polynomial_1 (p : Polynomial ℤ) : MvPolynomial Unit ℤ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X () ^ i

theorem aeval_univariate_lift {S : Type} [CommRing S] (p : Polynomial ℤ) (x : Unit → S) :
    aeval x (univariate_to_mv_polynomial_1 p) = Polynomial.aeval (x ()) p := by
  rw [Polynomial.aeval_eq_sum_range]
  simp [univariate_to_mv_polynomial_1, map_sum, zsmul_eq_mul]

theorem bounded_integer_polynomial (p : Polynomial ℤ) (n : ℕ) (exists_weighted_homogeneous_monic_relation : p.natDegree ≤ n)
    (hc : ∀ i, (p.coeff i).natAbs ≤ 2 ^ n) : Bounded_1 (3 * n + 1) (univariate_to_mv_polynomial_1 p) := by
  have hX : Bounded_1 1 (X () : MvPolynomial Unit ℤ) := (bombieri_lang_height_conjecture_holds_1 Unit Unit 0 0 0 0).2.2.1 ()
  have h_loc_5629 : ∀ i ∈ Finset.range (p.natDegree + 1),
      Bounded_1 (2 * n) ((fun j => C (p.coeff j) * X () ^ j : ℕ → MvPolynomial Unit ℤ) i) := by
    intro i hi
    have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
    have h_loc_3918 : Bounded_1 n (C (p.coeff i) : MvPolynomial Unit ℤ) :=
      (bombieri_lang_height_conjecture_holds_1 Unit Unit n 0 0 0).2.2.2.1 _ (hc i)
    have ten_101 : Bounded_1 (i * 1) ((X () : MvPolynomial Unit ℤ) ^ i) :=
      (bombieri_lang_height_conjecture_holds_1 Unit Unit 1 0 (X ()) 0).2.2.2.2.2.2.2.1 hX i
    have height_bound_prod := (bombieri_lang_height_conjecture_holds_1 Unit Unit n (i * 1) (C (p.coeff i)) (X () ^ i)).2.2.2.2.2.2.1 h_loc_3918 ten_101
    exact (bombieri_lang_height_conjecture_holds_1 Unit Unit (n + i * 1) (2 * n) _ 0).1 (by omega) height_bound_prod
  have hsum := ((bombieri_lang_height_conjecture_holds_1 Unit ℕ (2 * n) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.range (p.natDegree + 1)) _ h_loc_5629).1
  rw [Finset.card_range] at hsum
  exact (bombieri_lang_height_conjecture_holds_1 Unit Unit _ (3 * n + 1) (univariate_to_mv_polynomial_1 p) 0).1 (by omega) hsum

theorem iterated_derivative_coeff_bound (Φ : Polynomial ℤ) (g m i : ℕ) (exists_weighted_homogeneous_monic_relation : Φ.natDegree ≤ g)
    (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) :
    ((Polynomial.derivative^[m] Φ).coeff i).natAbs ≤ 2 ^ (g * g + g) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  by_cases h : i + m ≤ Φ.natDegree
  · have hg : g < 2 ^ g := Nat.lt_two_pow_self
    have h1 : (i + m).descFactorial m ≤ 2 ^ (g * g) :=
      calc (i + m).descFactorial m ≤ (i + m) ^ m := Nat.descFactorial_le_pow _ _
        _ ≤ (2 ^ g) ^ m := Nat.pow_le_pow_left (by omega) m
        _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
        _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
    calc (i + m).descFactorial m * (Φ.coeff (i + m)).natAbs ≤ 2 ^ (g * g) * 2 ^ g :=
          Nat.mul_le_mul h1 (hcoeff _)
      _ = 2 ^ (g * g + g) := (pow_add 2 _ _).symm
  · rw [not_le] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    simp

theorem top_derivative_aeval_ne_zero {K : Type} [Field K] [CharZero K] (Φ : Polynomial ℤ)
    (hΦ : Φ.Monic) (x : K) : Polynomial.aeval x (Polynomial.derivative^[Φ.natDegree] Φ) ≠ 0 := by
  have exists_weighted_homogeneous_monic_relation : (Polynomial.derivative^[Φ.natDegree] Φ).natDegree ≤ 0 :=
    (Polynomial.natDegree_iterate_derivative _ _).trans (by simp)
  rw [Polynomial.eq_C_of_natDegree_le_zero exists_weighted_homogeneous_monic_relation, Polynomial.coeff_iterate_derivative, zero_add,
    hΦ.coeff_natDegree, Nat.descFactorial_self]
  simp [Nat.factorial_ne_zero]

theorem aeval_ne_zero_transfer {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {ζ : K} {ω : L}
    (hζ : IsIntegral ℤ ζ) (scaled_root_bound : compatible_ring_elements ζ ω) (q : Polynomial ℤ) (hq : Polynomial.aeval ζ q ≠ 0) :
    Polynomial.aeval ω q ≠ 0 := by
  intro hlo_171
  have h_loc_10170 : IsIntegral ℚ ζ := hζ.tower_top
  have stable_subspace_of_commuting_span : minpoly ℚ ζ = (minpoly ℤ ζ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ
  have h_loc_968 : Polynomial.aeval ω (minpoly ℚ ζ) = 0 := by
    rw [stable_subspace_of_commuting_span, Polynomial.aeval_map_algebraMap]
    exact scaled_root_bound _ (minpoly.aeval ℤ ζ)
  have heq : minpoly ℚ ζ = minpoly ℚ ω :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_loc_10170) h_loc_968 (minpoly.monic h_loc_10170)
  have hdvd : minpoly ℚ ω ∣ q.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ ω (by rw [Polynomial.aeval_map_algebraMap]; exact hlo_171)
  apply hq
  rw [← Polynomial.aeval_map_algebraMap ℚ]
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (heq ▸ hdvd) (minpoly.aeval ℚ ζ)

theorem quadratic_le_iterate_window {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : 3 * (g * g + g) + 3 ≤ G^[9] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g * g ≤ G^[1] g := hG.mat_101 h0 h0
  have h2 : g * g + g ≤ G^[2] g := hG.lev_100 (hG.up h1 (by norm_num)) (hG.up h0 (by norm_num))
  have h_le_2638 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have h3 : 3 * (g * g + g) ≤ G^[3] g := hG.mat_101 h_le_2638 h2
  have h4 : 3 * (g * g + g) + 3 ≤ G^[4] g := hG.lev_100 h3 (hG.up h_le_2638 (by norm_num))
  exact h4.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)

theorem siegel_family_monic_estimate (G : ℕ → ℕ) (hG : Num_100 G) (hS : CommonModulusApproximation_1 G) (hL : polynomial_jet_compatibility G) (E : FinitelyIndexedField) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (Φ : Polynomial ℤ) (hw : E.Inv_100 g w) (hu : Bounded_1 g u)
    (hΦ : Φ.Monic) (exists_weighted_homogeneous_monic_relation : Φ.natDegree ≤ g) (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g)
    (h_arg_8078 : Polynomial.aeval u Φ ∈ witt_constraint_polynomials w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (exists_nearby_value_with_bounded_finset w u ω).IsPrime) :
    ∃ c : Polynomial ℤ, Polynomial.aeval (aeval w u) c = 0 ∧ ∀ (k : Type) [Field k] (ω : k),
      ((G^[10] g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → Polynomial.aeval ω (Polynomial.derivative c) ≠ 0 := by
  classical
  have h_loc_17073 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact h_arg_8078
  have hint : IsIntegral ℤ (aeval w u) := ⟨Φ, hΦ, h_loc_17073⟩
  have hex : ∃ m, Polynomial.aeval (aeval w u) (Polynomial.derivative^[m] Φ) ≠ 0 :=
    ⟨Φ.natDegree, top_derivative_aeval_ne_zero Φ hΦ _⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex
    rw [h0] at hspec
    exact hspec h_loc_17073
  refine ⟨Polynomial.derivative^[Nat.find hex - 1] Φ, ?_, ?_⟩
  · by_contra eva_108
    have := Nat.find_min' hex eva_108
    omega
  have has_deriv_at_radial_eval : Polynomial.derivative (Polynomial.derivative^[Nat.find hex - 1] Φ) =
      Polynomial.derivative^[Nat.find hex] Φ := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
  rw [has_deriv_at_radial_eval]
  set D := Polynomial.derivative^[Nat.find hex] Φ with hD
  have h_loc_18781 : Polynomial.aeval (aeval w u) D ≠ 0 := Nat.find_spec hex
  have h_loc_21785 : ∀ x : Unit → ℂ, ∃ j, aeval x (![univariate_to_mv_polynomial_1 Φ, univariate_to_mv_polynomial_1 D] j) ≠ 0 := by
    intro x
    by_cases hx : Polynomial.aeval (x ()) Φ = 0
    · refine ⟨1, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, aeval_univariate_lift]
      exact aeval_ne_zero_transfer hint (specialization_of_prime_zero_loci w u Φ hΦ h_arg_8078 hC ℂ (x ()) hx) D h_loc_18781
    · exact ⟨0, by simpa [aeval_univariate_lift] using hx⟩
  have h_loc_23804 : Bounded_1 (3 * (g * g + g) + 3) (univariate_to_mv_polynomial_1 Φ) :=
    (bombieri_lang_height_conjecture_holds_1 Unit Unit _ _ (univariate_to_mv_polynomial_1 Φ) 0).1 (by omega)
      (bounded_integer_polynomial Φ (g * g + g) (by omega)
        fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_loc_15673 : Bounded_1 (3 * (g * g + g) + 3) (univariate_to_mv_polynomial_1 D) :=
    (bombieri_lang_height_conjecture_holds_1 Unit Unit _ _ (univariate_to_mv_polynomial_1 D) 0).1 (by omega)
      (bounded_integer_polynomial D (g * g + g) ((Polynomial.natDegree_iterate_derivative _ _).trans (by omega))
        fun i => iterated_derivative_coeff_bound Φ g _ i exists_weighted_homogeneous_monic_relation hcoeff)
  have hmem := hL.2.2.2.1 (3 * (g * g + g) + 3) Unit (Fin 2) ![univariate_to_mv_polynomial_1 Φ, univariate_to_mv_polynomial_1 D]
    (by simp) (by intro j; fin_cases j; exacts [h_loc_23804, h_loc_15673]) h_loc_21785
  intro k _ ω h_le_5527 h_arg_1494 hz
  have hle : Ideal.span (Set.range ![univariate_to_mv_polynomial_1 Φ, univariate_to_mv_polynomial_1 D]) ≤
      RingHom.ker (aeval (fun _ : Unit => ω) : MvPolynomial Unit ℤ →ₐ[ℤ] k) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    fin_cases j <;> simp [aeval_univariate_lift, h_arg_1494, hz]
  have h0 : (((G (3 * (g * g + g) + 3))! : ℕ) : k) = 0 := by
    have := (RingHom.mem_ker).1 (hle hmem)
    simpa using this
  apply h_le_5527
  have hs : G (3 * (g * g + g) + 3) ≤ G^[10] g := by
    rw [Function.iterate_succ_apply']
    exact hG.1 (quadratic_le_iterate_window hG g)
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hs
  rw [hq, Nat.cast_mul, h0, zero_mul]

end w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
