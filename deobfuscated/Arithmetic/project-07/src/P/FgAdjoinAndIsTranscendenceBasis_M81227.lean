module
public import P.Value_M15303
public import P.DedekindNumberFieldConditionHolds_M73496
public import P.PolynomialSizeSumLe_M49920

public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open NumberField Height Real Module Polynomial w_arith.V.EffectiveForm_1 w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1

namespace ArithmeticPolynomial_1

abbrev bid_100 (d n : ℕ) : Type :=
  (Fin d × Fin (n + 1)) ⊕ (Fin d × Fin (n + 1)) ⊕ Fin (n + 1) ⊕ Fin 3 ⊕ Unit

variable {d n : ℕ}

def compare_local_measure_profiles (c : Fin d × Fin (n + 1) → bid_100 d n) (z : Fin 2 → ℤ) : MvPolynomial (bid_100 d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) * MvPolynomial.X (c p)

def interpolation_coefficient_polynomial (j : Fin (n + 1)) : MvPolynomial (bid_100 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))

def eventually_plane_integral_estimate (x : ℤ) : MvPolynomial (bid_100 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (x ^ (j : ℕ)) * interpolation_coefficient_polynomial j

def coordinate_derivative_of_simple_root (a : Fin 3) : MvPolynomial (bid_100 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def rational_shadow_estimate (z : Fin 2 → ℤ) : MvPolynomial (bid_100 d n) ℤ :=
  compare_local_measure_profiles (fun p => Sum.inr (Sum.inl p)) z ^ 2 * eventually_plane_integral_estimate (z 0) - ∏ a : Fin 3, (compare_local_measure_profiles Sum.inl z - coordinate_derivative_of_simple_root a * eventually_plane_integral_estimate (z 0))

def row_100 (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (bid_100 d n) ℤ :=
  MvPolynomial.X (Sum.inl (i, j)) * interpolation_coefficient_polynomial l - if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * interpolation_coefficient_polynomial j else 0

def inverse (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (bid_100 d n) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
    (interpolation_coefficient_polynomial l * row_100 i j l * ((coordinate_derivative_of_simple_root 0 - coordinate_derivative_of_simple_root 1) * (coordinate_derivative_of_simple_root 0 - coordinate_derivative_of_simple_root 2) * (coordinate_derivative_of_simple_root 1 - coordinate_derivative_of_simple_root 2))) - 1

def presentation_relation (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (bid_100 d n) ℤ) :=
  {f | (∃ z ∈ T, z 0 ∉ E ∧ f = rational_shadow_estimate z) ∨ f = inverse i j l}

theorem aeval_bivariate_profile {Ω : Type} [CommRing Ω] (u : bid_100 d n → Ω) (c : Fin d × Fin (n + 1) → bid_100 d n)
    (z : Fin 2 → ℤ) : MvPolynomial.aeval u (compare_local_measure_profiles c z) =
      ∑ p : Fin d × Fin (n + 1), u (c p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ)) := by
  simp only [compare_local_measure_profiles, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem aeval_univariate_profile {Ω : Type} [CommRing Ω] (u : bid_100 d n → Ω) (x : ℤ) : MvPolynomial.aeval u (eventually_plane_integral_estimate x) =
    ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (x : Ω) ^ (j : ℕ) := by
  simp only [eventually_plane_integral_estimate, interpolation_coefficient_polynomial, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem linear_substitution_eval_1 {Ω : Type} [CommRing Ω] (u : bid_100 d n → Ω) (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (rational_shadow_estimate z) =
      (∑ p : Fin d × Fin (n + 1), u (Sum.inr (Sum.inl p)) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) ^ 2 *
          (∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) -
        ∏ a : Fin 3, ((∑ p : Fin d × Fin (n + 1), u (Sum.inl p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) := by
  simp only [rational_shadow_estimate, map_sub, map_mul, map_pow, map_prod, aeval_bivariate_profile, aeval_univariate_profile, coordinate_derivative_of_simple_root, MvPolynomial.aeval_X]

theorem eval_interpolation_minor {Ω : Type} [CommRing Ω] (u : bid_100 d n → Ω) (i : Fin d) (j l : Fin (n + 1)) :
    MvPolynomial.aeval u (inverse i j l) = u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
      (u (Sum.inr (Sum.inr (Sum.inl l))) * (u (Sum.inl (i, j)) * u (Sum.inr (Sum.inr (Sum.inl l))) -
        if (i : ℕ) = 0 then u (Sum.inl (i, l)) * u (Sum.inr (Sum.inr (Sum.inl j))) else 0) *
        ((u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))))) - 1 := by
  by_cases hi : (i : ℕ) = 0 <;> simp [inverse, row_100, interpolation_coefficient_polynomial, coordinate_derivative_of_simple_root, hi]


section valuation_extension_property_5
variable {k : Type} [Field k]

def equivariant_addition_criterion (a : Fin d × Fin (n + 1) → k) : k[X][X] :=
  ∑ p : Fin d × Fin (n + 1), C (C (a p) * X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)

def polynomial_of_coeffs (b : Fin (n + 1) → k) : k[X] := ∑ j : Fin (n + 1), C (b j) * X ^ (j : ℕ)

theorem coeff_coeff_eq_sum_ite (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((equivariant_addition_criterion a).coeff i).coeff j = ∑ p : Fin d × Fin (n + 1), if (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j then a p else 0 := by
  rw [equivariant_addition_criterion, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h1 : i = (p.1 : ℕ)
  · rw [ite_eq_left h1, coeff_C_mul_X_pow]
    by_cases h2 : j = (p.2 : ℕ)
    · rw [ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.symm]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1.symm, coeff_zero]

theorem coeff_polynomial_of_coeffs_1 (b : Fin (n + 1) → k) (j : ℕ) :
    (polynomial_of_coeffs b).coeff j = ∑ q : Fin (n + 1), if (q : ℕ) = j then b q else 0 := by
  rw [polynomial_of_coeffs, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : j = (q : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

theorem coeff_binary_polynomial_of_coeffs (a : Fin d × Fin (n + 1) → k) (p : Fin d × Fin (n + 1)) :
    ((equivariant_addition_criterion a).coeff p.1).coeff p.2 = a p := by
  rw [coeff_coeff_eq_sum_ite, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · simp

theorem coeff_polynomial_of_coeffs (b : Fin (n + 1) → k) (j : Fin (n + 1)) : (polynomial_of_coeffs b).coeff j = b j := by
  rw [coeff_polynomial_of_coeffs_1, Finset.sum_eq_single j]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Fin.ext h)
  · simp

theorem interpolation_coeff_eq_zero_or_entry (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((equivariant_addition_criterion a).coeff i).coeff j = 0 ∨ ∃ p, ((equivariant_addition_criterion a).coeff i).coeff j = a p := by
  by_cases h : ∃ p : Fin d × Fin (n + 1), (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j
  · obtain ⟨p, rfl, rfl⟩ := h
    exact Or.inr ⟨p, coeff_binary_polynomial_of_coeffs a p⟩
  · refine Or.inl ?_
    rw [coeff_coeff_eq_sum_ite]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => h ⟨q, hq⟩

theorem coeff_eq_zero_or_entry (b : Fin (n + 1) → k) (j : ℕ) :
    (polynomial_of_coeffs b).coeff j = 0 ∨ ∃ q, (polynomial_of_coeffs b).coeff j = b q := by
  by_cases h : j < n + 1
  · exact Or.inr ⟨⟨j, h⟩, coeff_polynomial_of_coeffs b ⟨j, h⟩⟩
  · refine Or.inl ?_
    rw [coeff_polynomial_of_coeffs_1]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q : ℕ) = j) => h (hq ▸ q.2)

theorem interpolation_nat_degree_lt (hd : 0 < d) (a : Fin d × Fin (n + 1) → k) : (equivariant_addition_criterion a).natDegree < d := by
  have : (equivariant_addition_criterion a).natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    ext j
    rw [coeff_coeff_eq_sum_ite, coeff_zero]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.1.2; omega
  omega

theorem interpolation_coeff_nat_degree_le (a : Fin d × Fin (n + 1) → k) (i : ℕ) : ((equivariant_addition_criterion a).coeff i).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [coeff_coeff_eq_sum_ite]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2.2; omega

theorem nat_degree_polynomial_of_coeffs_le (b : Fin (n + 1) → k) : (polynomial_of_coeffs b).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [coeff_polynomial_of_coeffs_1]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2; omega

theorem eval_bivariate_coefficients (a : Fin d × Fin (n + 1) → k) (x y : k) :
    (equivariant_addition_criterion a).evalEval x y = ∑ p : Fin d × Fin (n + 1), a p * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  simp only [equivariant_addition_criterion, evalEval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem eval_polynomial_of_coefficients (b : Fin (n + 1) → k) (x : k) :
    (polynomial_of_coeffs b).eval x = ∑ j : Fin (n + 1), b j * x ^ (j : ℕ) := by
  simp [polynomial_of_coeffs, eval_finsetSum]

theorem reconstruct_bivariate_coefficients {A : k[X][X]} (hA : A.natDegree < d) (hA' : ∀ i, (A.coeff i).natDegree ≤ n) :
    equivariant_addition_criterion (fun p : Fin d × Fin (n + 1) => (A.coeff p.1).coeff p.2) = A := by
  ext i j
  by_cases h : i < d ∧ j < n + 1
  · exact coeff_binary_polynomial_of_coeffs _ (⟨i, h.1⟩, ⟨j, h.2⟩)
  · rw [coeff_coeff_eq_sum_ite, Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q.1 : ℕ) = i ∧ (q.2 : ℕ) = j) =>
      h ⟨hq.1 ▸ q.1.2, hq.2 ▸ q.2.2⟩]
    by_cases hi : i < d
    · exact (coeff_eq_zero_of_natDegree_lt (by have := hA' i; omega)).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]

theorem polynomial_of_coeffs_recover {B : k[X]} (hB : B.natDegree ≤ n) :
    polynomial_of_coeffs (fun j : Fin (n + 1) => B.coeff j) = B := by
  ext j
  by_cases h : j < n + 1
  · exact coeff_polynomial_of_coeffs _ ⟨j, h⟩
  · rw [coeff_polynomial_of_coeffs_1, coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_eq_zero fun (q : Fin (n + 1)) _ => ite_eq_right fun hq => h (by have := q.2; omega)

end valuation_extension_property_5

theorem interpolation_system_criterion {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ}
    {i : Fin d} {j l : Fin (n + 1)} (hE : E.card ≤ n) (u : bid_100 d n → k) (hu : polynomial_system_at_point (presentation_relation T E i j l) u)
    (h_loc_5334 : S 0) (hS : ∀ s, S (u s)) : rational_pair_condition S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [eval_interpolation_minor] at hinv
  have height_bound_prod : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at height_bound_prod
  obtain ⟨⟨hbl, hm⟩, ⟨hei_103, h_ne_143⟩, h12⟩ := height_bound_prod
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : polynomial_of_coeffs b ≠ 0 := fun h => hbl (by rw [← coeff_polynomial_of_coeffs b l, h, coeff_zero])
  have h_loc_19293 : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → represents_fraction S d (2 * n) (equivariant_addition_criterion c) (polynomial_of_coeffs b) :=
    fun c hc => ⟨interpolation_nat_degree_lt hd c, fun i => (interpolation_coeff_nat_degree_le c i).trans (by omega), hB,
      (nat_degree_polynomial_of_coeffs_le b).trans (by omega),
      fun i j => (interpolation_coeff_eq_zero_or_entry c i j).elim (fun h => h ▸ h_loc_5334) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (coeff_eq_zero_or_entry b j).elim (fun h => h ▸ h_loc_5334) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℤ := (T.image fun z => z 0).filter fun x => (polynomial_of_coeffs b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (polynomial_of_coeffs b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℤ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Int.cast_injective h
      _ ≤ (polynomial_of_coeffs b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (polynomial_of_coeffs b).natDegree := card_roots' _
      _ ≤ n := nat_degree_polynomial_of_coeffs_le b
  refine ⟨equivariant_addition_criterion a, equivariant_addition_criterion a', polynomial_of_coeffs b, e, E ∪ R, h_loc_19293 a fun p => hS _, h_loc_19293 a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [coeff_binary_polynomial_of_coeffs a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, coeff_polynomial_of_coeffs]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy hei_103
      | exact absurd hxy.symm hei_103
      | exact absurd hxy h_ne_143
      | exact absurd hxy.symm h_ne_143
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz h_loc_8389
    simp only [Finset.mem_union, not_or] at h_loc_8389
    have hB0 : (polynomial_of_coeffs b).eval (z 0 : k) ≠ 0 := fun h =>
      h_loc_8389.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, h_loc_8389.1, rfl⟩)
    rw [linear_substitution_eval_1] at hr
    simp only [value_1, eval_bivariate_coefficients, eval_polynomial_of_coefficients] at hB0 ⊢
    rw [Fin.prod_univ_three] at hr ⊢
    rw [← sub_eq_zero]
    have finite_module_eq : (∑ q : Fin (n + 1), b q * (z 0 : k) ^ (q : ℕ)) ^ 3 ≠ 0 := pow_ne_zero _ hB0
    rw [← mul_eq_zero_iff_right finite_module_eq]
    rw [← hr]
    field_simp
    ring

theorem eval_eval_eq_double_sum {k : Type} [Field k] {A : k[X][X]} (hA : A.natDegree < d)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ n) (x y : k) :
    A.evalEval x y = ∑ p : Fin d × Fin (n + 1), (A.coeff p.1).coeff p.2 * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  conv_lhs => rw [← reconstruct_bivariate_coefficients hA hA']
  exact eval_bivariate_coefficients _ x y

theorem binary_eval_eq_bounded_double_sum {k : Type} [Field k] {B : k[X]} (hB : B.natDegree ≤ n) (x : k) :
    B.eval x = ∑ q : Fin (n + 1), B.coeff q * x ^ (q : ℕ) := by
  conv_lhs => rw [← polynomial_of_coeffs_recover hB]
  exact eval_polynomial_of_coefficients _ x

theorem exists_nonzero_homogeneous_solution {k : Type} [Field k] {S : k → Prop} {T : Finset (Fin 2 → ℤ)} (h : rational_pair_condition S d n T) :
    ∃ E : Finset ℤ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : bid_100 d n → k),
      polynomial_system_at_point (presentation_relation T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hA.1
  set l : Fin (n + 1) := ⟨B.natDegree, Nat.lt_succ_of_le hA.2.2.2.1⟩
  have hl : B.coeff l ≠ 0 := leadingCoeff_ne_zero.2 hA.2.2.1
  set m : Fin d → Fin (n + 1) → k := fun i j =>
    (A.coeff i).coeff j * B.coeff l - if (i : ℕ) = 0 then (A.coeff i).coeff l * B.coeff j else 0
  have hm : ∃ i j, m i j ≠ 0 := by
    by_contra hm
    simp only [not_exists, ne_eq, not_not] at hm
    apply hc ((A.coeff 0).coeff l / B.coeff l)
    ext i j
    rw [coeff_C]
    have hA1 := hA.1
    have hB1 := hA.2.2.2.1
    by_cases hij : i < d ∧ j < n + 1
    · have := hm ⟨i, hij.1⟩ ⟨j, hij.2⟩
      simp only [m] at this
      split_ifs at this ⊢ with hi
      · subst hi
        rw [coeff_C_mul]
        field_simp
        linear_combination this
      · rw [coeff_zero]
        rw [sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hl
    · rw [not_and_or, not_lt, not_lt] at hij
      have hz : (A.coeff i).coeff j = 0 := by
        by_cases hi : i < d
        · exact coeff_eq_zero_of_natDegree_lt (by have := hA.2.1 i; omega)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]
      rw [hz]
      split_ifs with hi
      · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (by omega), mul_zero]
      · rw [coeff_zero]
  obtain ⟨i, j, hij⟩ := hm
  have hΔ : (e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    exact ⟨⟨fun h => by simpa using he h, fun h => by simpa using he h⟩, fun h => by simpa using he h⟩
  refine ⟨E, hE, i, j, l, Sum.elim (fun p => (A.coeff p.1).coeff p.2) (Sum.elim (fun p => (A'.coeff p.1).coeff p.2)
    (Sum.elim (fun q => B.coeff q) (Sum.elim e fun _ => (B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) *
      (e 1 - e 2)))⁻¹))), ?_⟩
  rintro f (⟨z, hz, h_loc_8389, rfl⟩ | rfl)
  · rw [linear_substitution_eval_1]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← eval_eval_eq_double_sum hA.1 hA.2.1, ← eval_eval_eq_double_sum hA'.1 hA'.2.1, ← binary_eval_eq_bounded_double_sum hA.2.2.2.1]
    obtain ⟨hB0, wed_100⟩ := hT z hz h_loc_8389
    simp only [value_1] at wed_100
    rw [Fin.prod_univ_three] at wed_100 ⊢
    set x := B.eval (z 0 : k)
    set y := A.evalEval (z 0 : k) (z 1 : k)
    set y' := A'.evalEval (z 0 : k) (z 1 : k)
    have key : y' ^ 2 * x - (y - e 0 * x) * (y - e 1 * x) * (y - e 2 * x) =
        x ^ 3 * ((y' / x) ^ 2 - (y / x - e 0) * (y / x - e 1) * (y / x - e 2)) := by
      field_simp
    rw [key, wed_100, sub_self, mul_zero]
  · rw [eval_interpolation_minor]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have eva_108 : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at eva_108
    rw [inv_mul_cancel₀ eva_108, sub_self]

def projective_point_field_condition {σ : Type} (m : ℕ) (r : ℝ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ m ∧ (iterated_polynomial_size P : ℝ) ≤ r

section Small
variable {σ : Type} {m m' : ℕ} {r s : ℝ} {P Q : MvPolynomial σ ℤ}

theorem projective_point_field_condition.mono (h : projective_point_field_condition m r P) (hm : m ≤ m') (hr : r ≤ s) : projective_point_field_condition m' s P := ⟨h.1.trans hm, h.2.trans hr⟩

theorem projective_point_field_condition.add (hP : projective_point_field_condition m r P) (hQ : projective_point_field_condition m s Q) : projective_point_field_condition m (r + s) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hP.1 hQ.1),
    (Nat.cast_le.2 (dedekind_number_field_condition_holds_2 P Q)).trans (by push_cast; linarith [hP.2, hQ.2])⟩

theorem projective_point_field_condition.fg_adjoin_and_is_transcendence_basis (hP : projective_point_field_condition m r P) (hQ : projective_point_field_condition m s Q) : projective_point_field_condition m (r + s) (P - Q) := by
  have hQ' : projective_point_field_condition m s (-Q) := ⟨by rw [MvPolynomial.totalDegree_neg]; exact hQ.1, by
    have : iterated_polynomial_size (-Q) = iterated_polynomial_size Q := by simp [iterated_polynomial_size]
    rw [this]; exact hQ.2⟩
  rw [sub_eq_add_neg]
  exact hP.add hQ'

theorem projective_point_field_condition.mul (hP : projective_point_field_condition m r P) (hQ : projective_point_field_condition m' s Q) : projective_point_field_condition (m + m') (r * s) (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (Nat.cast_le.2 (polynomial_size_mul_le_1 P Q)).trans (by
      push_cast
      exact mul_le_mul hP.2 hQ.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hP.2))⟩

theorem projective_bound_const_mul_var (c : ℤ) (v : σ) : projective_point_field_condition 1 |(c : ℝ)| (MvPolynomial.C c * MvPolynomial.X v) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]), ?_⟩
  rw [MvPolynomial.C_mul_X_eq_monomial]
  by_cases hc : c = 0
  · simp [iterated_polynomial_size, hc]
  · rw [iterated_polynomial_size, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

theorem projective_condition_variable_1 (v : σ) : projective_point_field_condition 1 1 (MvPolynomial.X v : MvPolynomial σ ℤ) := by
  simpa using projective_bound_const_mul_var 1 v

theorem projective_point_field_condition.pol_100 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} {r : ι → ℝ}
    (h : ∀ x ∈ t, projective_point_field_condition m (r x) (f x)) : projective_point_field_condition m (∑ x ∈ t, r x) (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [projective_point_field_condition, iterated_polynomial_size]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x t)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem linear_form_size_bound {ι : Type} (t : Finset ι) (c : ι → ℤ) (v : ι → σ) {M : ℝ} (hc : ∀ x ∈ t, |(c x : ℝ)| ≤ M) :
    projective_point_field_condition 1 (t.card * M) (∑ x ∈ t, MvPolynomial.C (c x) * MvPolynomial.X (v x)) := by
  refine (projective_point_field_condition.pol_100 t fun x _ => projective_bound_const_mul_var (c x) (v x)).mono le_rfl ?_
  simpa using Finset.sum_le_card_nsmul t _ M hc

theorem projective_point_field_condition.sized_of_auxiliary_bounds (h : projective_point_field_condition m r P) {t : ℝ} (hr : r ≤ exp t) : Sized_1 m t P := by
  refine ⟨h.1, le_trans (le_of_eq ?_) (h.2.trans hr)⟩
  simp [iterated_polynomial_size, Nat.cast_sum]

end Small

theorem abs_monomial_le_pow {x y : ℤ} {K : ℝ} (hK : 1 ≤ K) (hx : |(x : ℝ)| ≤ K) (hy : |(y : ℝ)| ≤ K) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) : |((x ^ i * y ^ j : ℤ) : ℝ)| ≤ K ^ (2 * n) := by
  push_cast
  rw [abs_mul, abs_pow, abs_pow]
  calc |(x : ℝ)| ^ i * |(y : ℝ)| ^ j ≤ K ^ n * K ^ n :=
        mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans (pow_le_pow_right₀ hK hi))
          ((pow_le_pow_left₀ (abs_nonneg _) hy j).trans (pow_le_pow_right₀ hK hj)) (by positivity) (by positivity)
    _ = K ^ (2 * n) := by ring

theorem projective_bound_measure_profile (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K)
    (c : Fin d × Fin (n + 1) → bid_100 d n) : projective_point_field_condition 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (compare_local_measure_profiles c z) := by
  refine (linear_form_size_bound Finset.univ (fun p : Fin d × Fin (n + 1) => z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) c
    fun p _ => abs_monomial_le_pow (n := n) hK (hz 1) (hz 0) (by have := p.1.2; omega) (by have := p.2.2; omega)).mono le_rfl ?_
  have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have : (d : ℝ) ≤ n := by exact_mod_cast hdn
    nlinarith
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem plane_evaluation_size_bound {K : ℝ} (hK : 1 ≤ K) {x : ℤ} (hx : |(x : ℝ)| ≤ K) :
    projective_point_field_condition 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (eventually_plane_integral_estimate (d := d) (n := n) x) := by
  refine (linear_form_size_bound (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => x ^ (q : ℕ))
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : bid_100 d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hK (by have := q.2; omega))
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem rational_shadow_size_bound (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K) :
    projective_point_field_condition 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (rational_shadow_estimate (d := d) (n := n) z) := by
  have hA := projective_bound_measure_profile hdn hK hz Sum.inl
  have hA' := projective_bound_measure_profile hdn hK hz fun p => Sum.inr (Sum.inl p)
  have hB := plane_evaluation_size_bound (d := d) (n := n) hK (hz 0)
  have h2 : ∀ a : Fin 3, projective_point_field_condition 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (compare_local_measure_profiles Sum.inl z - coordinate_derivative_of_simple_root a * eventually_plane_integral_estimate (z 0)) :=
    fun a => (hA.mono (by norm_num) le_rfl).fg_adjoin_and_is_transcendence_basis ((projective_condition_variable_1 _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [rational_shadow_estimate, Fin.prod_univ_three, sq (compare_local_measure_profiles (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).fg_adjoin_and_is_transcendence_basis (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

theorem inverse_coordinate_height_bound (i : Fin d) (j l : Fin (n + 1)) : projective_point_field_condition 7 17 (inverse i j l) := by
  have house_zero_2 : projective_point_field_condition 2 1 (0 : MvPolynomial (bid_100 d n) ℤ) := ⟨by simp, by simp [iterated_polynomial_size]⟩
  have h_loc_23221 : projective_point_field_condition 2 1 (if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * interpolation_coefficient_polynomial j else 0 :
      MvPolynomial (bid_100 d n) ℤ) := by
    split_ifs
    · exact ((projective_condition_variable_1 _).mul (projective_condition_variable_1 _)).mono le_rfl (by norm_num)
    · exact house_zero_2
  have hm : projective_point_field_condition 2 (1 * 1 + 1) (row_100 i j l) := ((projective_condition_variable_1 _).mul (projective_condition_variable_1 _)).fg_adjoin_and_is_transcendence_basis h_loc_23221
  have weight_difference_bound : ∀ a b : Fin 3, projective_point_field_condition 1 (1 + 1) (coordinate_derivative_of_simple_root (d := d) (n := n) a - coordinate_derivative_of_simple_root b) :=
    fun a b => (projective_condition_variable_1 _).fg_adjoin_and_is_transcendence_basis (projective_condition_variable_1 _)
  have bounded_field_representation_one : projective_point_field_condition 7 1 (1 : MvPolynomial (bid_100 d n) ℤ) := ⟨by simp, by simp [iterated_polynomial_size]⟩
  have hb : projective_point_field_condition 1 1 (interpolation_coefficient_polynomial (d := d) l) := projective_condition_variable_1 _
  have h := (projective_condition_variable_1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).mul
    ((hb.mul hm).mul (((weight_difference_bound 0 1).mul (weight_difference_bound 0 2)).mul (weight_difference_bound 1 2)))
  exact ((h.mono (by norm_num) le_rfl).fg_adjoin_and_is_transcendence_basis bounded_field_representation_one).mono le_rfl (by norm_num)

theorem logarithmic_constraint_bound (n : ℕ) {J : ℝ} (blo_104 : 1 ≤ J) :
    17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp (12 * ((n : ℝ) + 1) * J) := by
  have h1 : (n : ℝ) + 1 ≤ exp n := by linarith [add_one_le_exp (n : ℝ)]
  have h2 : exp J ^ (2 * n) = exp (2 * n * J) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have abv_100 : (17 : ℝ) ≤ exp 6 := by
    have := add_one_le_exp (2 : ℝ)
    have h : exp 6 = exp 2 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := pow_le_pow_left₀ (by norm_num) this 3
    norm_num at this
    linarith
  have e1 : exp (n : ℝ) ^ 2 * exp (2 * n * J) = exp (2 * n + 2 * n * J) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have e2 : exp (2 * n + 2 * n * J) ^ 3 = exp (3 * (2 * n + 2 * n * J)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc 17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp 6 * (exp (n : ℝ) ^ 2 * exp (2 * n * J)) ^ 3 := by
        rw [h2]
        gcongr
    _ = exp (6 + 3 * (2 * n + 2 * n * J)) := by rw [e1, e2, ← exp_add]
    _ ≤ exp (12 * ((n : ℝ) + 1) * J) := by
        apply exp_le_exp.2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

end ArithmeticPolynomial_1

open ArithmeticPolynomial_1 in
theorem effective_lift_polynomial_bound : ∀ (G G' : ℕ → ℕ), w_arith.V.EffectiveForm_1.Lift G G' → bombieri_lang_growth_condition G → binary_lattice_criterion G' rational_pair_condition := by
  intro G G' hG zero d n J T hdn blo_104 hT hlo_122
  obtain ⟨E, hE, i, j, l, u₀, h_mem_1062⟩ := exists_nonzero_homogeneous_solution hlo_122
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have h_loc_17504 : ∀ f ∈ presentation_relation T E i j l, Sized_1 (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((rational_shadow_size_bound hdn hK (hT z hz)).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).sized_of_auxiliary_bounds
        (logarithmic_constraint_bound n blo_104)
    · exact ((inverse_coordinate_height_bound i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).sized_of_auxiliary_bounds
        (logarithmic_constraint_bound n blo_104)
  have hcard : Fintype.card (bid_100 d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, arithmetic_parameter_bound_3, h_loc_20774, u, hF, hu, h_loc_19600⟩ := zero _ _ (bid_100 d n) _ hcard (by positivity) h_loc_17504 ⟨u₀, h_mem_1062⟩
  have h_le_7775 : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.add_le_iterate_succ_of_le_iterate_2 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.thousand_le_majorant n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.mat_101 h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.mat_101 (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.lev_100 h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.mat_101 (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.mat_101 (g.apply_le_iterate_succ hg) hc) (by norm_num)
  have h_loc_21509 : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast h_le_7775
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, arithmetic_parameter_bound_3, h_loc_20774, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_le_7775), hF.2.trans h_loc_21509⟩,
    interpolation_system_criterion _ hE u hu ?_ fun s => (h_loc_19600 s).trans h_loc_21509⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end Corollaries_1.PolynomialAdjoin
