import P.ValuationOperatorBounds_M03121

noncomputable section

namespace w_arith.LevelSeven_1.Field

open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1.ExplicitInequalities_1 IntermediateField NumberField Height Module
open IsDedekindDomain ValueGroupArithmetic

namespace modular_generator_bound_holds

def bivariate_to_iterated_2 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial (Polynomial ℤ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Ψ

def specialize_binary_polynomial_1 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  (bivariate_to_iterated_2 Ψ).resultant (Polynomial.derivative (bivariate_to_iterated_2 Ψ))

def specialized_curve_polynomial (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) : Polynomial ℤ :=
  if c i 2 = 0 then Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X
  else ∑ m ∈ Ψ.support, Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
    (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
    Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)

def specialize_binary_polynomial (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) : Polynomial ℤ :=
  specialize_binary_polynomial_1 Ψ * ∏ i, specialized_curve_polynomial Ψ c i

def exists_quartic_decomposition (p : Polynomial ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

theorem rational_family_bound_nonneg (p : Polynomial ℤ) : 0 ≤ exists_quartic_decomposition p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_abs_sum_of_support_subset (p : Polynomial ℤ) (s : Finset ℕ) (h : p.support ⊆ s) :
    exists_quartic_decomposition p = ∑ i ∈ s, |p.coeff i| :=
  Finset.sum_subset h fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem quartic_complexity_add_le (p q : Polynomial ℤ) : exists_quartic_decomposition (p + q) ≤ exists_quartic_decomposition p + exists_quartic_decomposition q := by
  rw [coeff_abs_sum_of_support_subset (p + q) _ Polynomial.support_add,
    coeff_abs_sum_of_support_subset p (p.support ∪ q.support) Finset.subset_union_left,
    coeff_abs_sum_of_support_subset q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _

theorem coeff_norm_monomial_1 (n : ℕ) (a : ℤ) : exists_quartic_decomposition (Polynomial.monomial n a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp [exists_quartic_decomposition]
  · simp [exists_quartic_decomposition, Polynomial.support_monomial n ha]

theorem quartic_complexity_sum_le {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ) :
    exists_quartic_decomposition (∑ i ∈ s, g i) ≤ ∑ i ∈ s, exists_quartic_decomposition (g i) :=
  Finset.le_sum_of_subadditive exists_quartic_decomposition (by simp [exists_quartic_decomposition]) quartic_complexity_add_le s g

theorem quartic_invariant_mul_and_neg (p q : Polynomial ℤ) :
    exists_quartic_decomposition (p + q) ≤ exists_quartic_decomposition p + exists_quartic_decomposition q ∧ exists_quartic_decomposition (p * q) ≤ exists_quartic_decomposition p * exists_quartic_decomposition q ∧ exists_quartic_decomposition (-p) = exists_quartic_decomposition p := by
  refine ⟨quartic_complexity_add_le p q, ?_, ?_⟩
  · rw [Polynomial.mul_eq_sum_sum]
    refine (quartic_complexity_sum_le _ _).trans ?_
    simp_rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum fun i _ => quartic_complexity_sum_le _ _).trans ?_
    simp_rw [coeff_norm_monomial_1, abs_mul]
    rw [exists_quartic_decomposition, exists_quartic_decomposition, Finset.sum_mul_sum]
  · simp [exists_quartic_decomposition, Polynomial.support_neg, Polynomial.coeff_neg, abs_neg]

theorem coeff_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) :
    exists_quartic_decomposition (∑ i ∈ s, f i) ≤ ∑ i ∈ s, exists_quartic_decomposition (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [exists_quartic_decomposition]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := (quartic_invariant_mul_and_neg (f a) (∑ i ∈ s, f i)).1
    linarith

theorem coeff_norm_prod_le_pow {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) (B : ℤ)
    (h : ∀ i ∈ s, exists_quartic_decomposition (f i) ≤ B) : exists_quartic_decomposition (∏ i ∈ s, f i) ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [exists_quartic_decomposition, ← Polynomial.C_1, Polynomial.support_C one_ne_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := (quartic_invariant_mul_and_neg (f a) (∏ i ∈ s, f i)).2.1
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := rational_family_bound_nonneg (f a)
    have h2 := rational_family_bound_nonneg (∏ i ∈ s, f i)
    have hB : 0 ≤ B := h0.trans ha'
    calc exists_quartic_decomposition (f a * ∏ i ∈ s, f i) ≤ exists_quartic_decomposition (f a) * exists_quartic_decomposition (∏ i ∈ s, f i) := h1
      _ ≤ B * B ^ s.card := mul_le_mul ha' ih' h2 hB
      _ = B ^ s.card * B := mul_comm _ _

theorem coeff_norm_unit_smul (u : ℤˣ) (p : Polynomial ℤ) : exists_quartic_decomposition (u • p) = exists_quartic_decomposition p := by
  rcases Int.units_eq_one_or u with hu | hu <;> subst hu
  · simp
  · rw [Units.neg_smul, one_smul]
    exact (quartic_invariant_mul_and_neg p p).2.2

theorem det_norm_degree_bounds (k B e : ℕ) (M : Matrix (Fin k) (Fin k) (Polynomial ℤ))
    (h : ∀ i j, exists_quartic_decomposition (M i j) ≤ B ∧ (M i j).natDegree ≤ e) :
    exists_quartic_decomposition M.det ≤ ((k.factorial * B ^ k : ℕ) : ℤ) ∧ M.det.natDegree ≤ k * e := by
  constructor
  · rw [Matrix.det_apply]
    refine (coeff_norm_sum_le _ _).trans ?_
    have h_loc_5629 : ∀ σ : Equiv.Perm (Fin k),
        exists_quartic_decomposition (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ (B : ℤ) ^ k := by
      intro σ
      rw [coeff_norm_unit_smul]
      have := coeff_norm_prod_le_pow Finset.univ (fun i => M (σ i) i) (B : ℤ)
        (fun i _ => (h (σ i) i).1)
      simpa using this
    refine (Finset.sum_le_sum fun σ _ => h_loc_5629 σ).trans ?_
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (h (σ i) i).2).trans ?_
    simp

theorem abs_coeff_le_of_dvd (f H : Polynomial ℤ) (hd : f ∣ H) (hH : H ≠ 0) (i : ℕ) :
    |f.coeff i| ≤ 2 ^ f.natDegree * exists_quartic_decomposition H := by
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := right_ne_zero_of_mul hH
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (f.map (Int.castRingHom ℂ)) (q.map (Int.castRingHom ℂ))
    (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  rw [← Polynomial.map_mul, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.coeff_map] at h1
  have h2 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((f * q).map (Int.castRingHom ℂ))
  have h3 : ((f * q).map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) =
      ((exists_quartic_decomposition (f * q) : ℤ) : ℝ) := by
    rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ hinj, exists_quartic_decomposition]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
  have hch : ((f.natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ f.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have first_period_eq := Polynomial.mahlerMeasure_nonneg ((f * q).map (Int.castRingHom ℂ))
  have hc : ‖(Int.castRingHom ℂ) (f.coeff i)‖ = ((|f.coeff i| : ℤ) : ℝ) := by
    rw [eq_intCast, Complex.norm_intCast, Int.cast_abs]
  have key : ((|f.coeff i| : ℤ) : ℝ) ≤ ((2 ^ f.natDegree * exists_quartic_decomposition (f * q) : ℤ) : ℝ) := by
    calc ((|f.coeff i| : ℤ) : ℝ) = ‖(Int.castRingHom ℂ) (f.coeff i)‖ := hc.symm
      _ ≤ _ := h1
      _ ≤ 2 ^ f.natDegree * ((f * q).map (Int.castRingHom ℂ)).mahlerMeasure :=
        mul_le_mul_of_nonneg_right hch first_period_eq
      _ ≤ 2 ^ f.natDegree * ((exists_quartic_decomposition (f * q) : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
      _ = ((2 ^ f.natDegree * exists_quartic_decomposition (f * q) : ℤ) : ℝ) := by push_cast; ring
  exact_mod_cast key

theorem exists_separable_divisor_same_roots (H : Polynomial ℤ) (hH : H ≠ 0) : ∃ f : Polynomial ℤ,
    (f.map (Int.castRingHom ℚ)).Separable ∧ f ∣ H ∧
      ∀ x : ℂ, Polynomial.aeval x H = 0 → Polynomial.aeval x f = 0 := by
  have e : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
  have h_le_2500 : H.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).mpr hH
  have hrs : (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))).Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  have h_loc_25084 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ∣
      H.map (Int.castRingHom ℚ) := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))
  have analytic_polynomial_condition_of_special_linear : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have h_loc_20745 : (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).map (Int.castRingHom ℚ) =
      Polynomial.C (b : ℚ) * UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) := by
    rw [e] at hg
    rw [hg, Algebra.smul_def, Polynomial.algebraMap_apply, e]
    rfl
  have hr0 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at h_loc_25084
    exact h_le_2500 h_loc_25084
  have hg0 : IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at h_loc_20745
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr analytic_polynomial_condition_of_special_linear) hr0 h_loc_20745.symm
  refine ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).primPart, ?_, ?_, ?_⟩
  · refine Polynomial.Separable.of_dvd ?_ (Polynomial.map_dvd _ (Polynomial.primPart_dvd _))
    rw [h_loc_20745]
    exact Polynomial.Separable.unit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ analytic_polynomial_condition_of_special_linear)) hrs
  · refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (Polynomial.isPrimitive_primPart _)).mpr ?_
    have hu : Polynomial.C (b : ℚ) * H.map (Int.castRingHom ℚ) ∣ H.map (Int.castRingHom ℚ) :=
      ⟨Polynomial.C (b : ℚ)⁻¹, by
        rw [mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear, Polynomial.C_1, one_mul]⟩
    refine ((Polynomial.map_dvd _ (Polynomial.primPart_dvd _)).trans ?_).trans hu
    rw [h_loc_20745]
    exact mul_dvd_mul_left _ h_loc_25084
  · intro x hx
    have hxq : Polynomial.aeval x (H.map (Int.castRingHom ℚ)) = 0 := by
      rw [← e, Polynomial.aeval_map_algebraMap]
      exact hx
    have hint : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨_, h_le_2500, hxq⟩).isIntegral
    have hm : minpoly ℚ x ∣ UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) :=
      (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible (minpoly.irreducible hint)
        h_le_2500).mpr (minpoly.dvd ℚ x hxq)
    have hrx : Polynomial.aeval x
        (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) = 0 := by
      obtain ⟨q, hq⟩ := hm
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    have hgx := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) _ hrx
    rw [Polynomial.eq_C_content_mul_primPart (IsLocalization.integerNormalization
      (nonZeroDivisors ℤ) (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))),
      map_mul, Polynomial.aeval_C] at hgx
    have hc0 := (Polynomial.content_eq_zero_iff).not.mpr hg0
    rcases mul_eq_zero.mp hgx with h | h
    · exact absurd (by simpa using h) hc0
    · exact h

theorem iterated_polynomial_partial_derivative (K : Type) [CommRing K] (Φ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    MvPolynomial.aeval ![x, y] Φ =
        (bivariate_to_iterated_2 Φ).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y ∧
      bivariate_to_iterated_2 (pderiv 1 Φ) = Polynomial.derivative (bivariate_to_iterated_2 Φ) := by
  refine ⟨?_, ?_⟩
  · induction Φ using MvPolynomial.induction_on with
    | C a =>
      simp only [bivariate_to_iterated_2, eq_intCast]
      rw [map_intCast, map_intCast]
      exact (map_intCast
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) x) y) a).symm
    | add p q hp hq => simp only [map_add, bivariate_to_iterated_2, Polynomial.eval₂_add] at *; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, bivariate_to_iterated_2, Polynomial.eval₂_mul] at *
      rw [hp]
      fin_cases i <;> simp
  · induction Φ using MvPolynomial.induction_on with
    | C a => simp [bivariate_to_iterated_2]
    | add p q hp hq => simp only [map_add, bivariate_to_iterated_2] at *; rw [hp, hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz]
      simp only [map_add, map_mul, smul_eq_mul, bivariate_to_iterated_2, Polynomial.derivative_mul] at *
      rw [hp]
      fin_cases i <;> simp [pderiv_X] <;> ring

theorem coeff_bivariate_to_iterated (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (bivariate_to_iterated_2 P).coeff k = ∑ m ∈ P.support,
      if m 1 = k then Polynomial.monomial (m 0) (P.coeff m) else 0 := by
  conv_lhs => rw [bivariate_to_iterated_2, P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
  rw [← Polynomial.C_eq_intCast, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow, ← Polynomial.C_eq_intCast, Int.cast_id,
    Polynomial.C_mul_X_pow_eq_monomial]
  simp only [eq_comm]

theorem coeff_specialize_first_one (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X] P).coeff k =
      ∑ m ∈ P.support, if m 1 = k then (P.coeff m : ℚ) else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast]
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem support_exponent_sum_le_total_degree_1 (P : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) :
    m 0 + m 1 ≤ P.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem eq_single_of_degree_saturated (m : Fin 2 →₀ ℕ) (D : ℕ) (h1 : m 1 = D) (h : m 0 + m 1 ≤ D) :
    m = Finsupp.single 1 D := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.single_apply, Fin.one_eq_zero_iff]
    simp
    omega
  · simp [h1]

theorem bivariate_degree_bounds (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w_arith.LevelSeven_1.Field.Frame n Ψ c s b x₀ y₀) :
    1 ≤ Ψ.totalDegree ∧ Ψ.totalDegree ≤ n ∧ (bivariate_to_iterated_2 Ψ).natDegree = Ψ.totalDegree ∧
      Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 ∧
      (bivariate_to_iterated_2 Ψ).leadingCoeff = Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
  have hirr := h.minimal_relation_of_independent_eval
  have hinf := h.inf.1
  have hD1 : 1 ≤ Ψ.totalDegree := by
    rcases Nat.eq_zero_or_pos Ψ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, MvPolynomial.map_C] at hirr
      by_cases hq : (Int.castRingHom ℚ) (Ψ.coeff 0) = 0
      · rw [hq, map_zero] at hirr
        exact hirr.ne_zero rfl
      · exact hirr.not_isUnit ((Ne.isUnit hq).map MvPolynomial.C)
    · exact h0
  have htop : (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
    unfold top
    rw [coeff_specialize_first_one, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
    · intro m hm eva_108
      rw [if_neg]
      intro h1
      apply eva_108
      apply eq_single_of_degree_saturated m _ h1
      apply support_exponent_sum_le_total_degree_1
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_homogeneousComponent] at hm
      intro h0
      apply hm
      simp [h0]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have h_loc_4405 : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) ≠ 0 := by
    rw [← htop]
    have eva_108 : top Ψ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hinf
      omega
    have := Polynomial.leadingCoeff_ne_zero.mpr eva_108
    rwa [Polynomial.leadingCoeff, hinf] at this
  have hc : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by exact_mod_cast h_loc_4405
  have h_mem_1263 : (bivariate_to_iterated_2 Ψ).coeff Ψ.totalDegree =
      Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
    rw [coeff_bivariate_to_iterated, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp)]
      simp
    · intro m hm eva_108
      rw [if_neg]
      intro h1
      exact eva_108 (eq_single_of_degree_saturated m _ h1 (support_exponent_sum_le_total_degree_1 Ψ m hm))
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have hyk : ∀ k, Ψ.totalDegree < k → (bivariate_to_iterated_2 Ψ).coeff k = 0 := by
    intro k hk
    rw [coeff_bivariate_to_iterated]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    have := support_exponent_sum_le_total_degree_1 Ψ m hm
    omega
  have log_height_nat_cast_le_finrank_mul : (bivariate_to_iterated_2 Ψ).natDegree = Ψ.totalDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hyk
    · rw [h_mem_1263]
      exact Polynomial.C_ne_zero.mpr hc
  refine ⟨hD1, h.size.1.1, log_height_nat_cast_le_finrank_mul, hc, ?_⟩
  rw [Polynomial.leadingCoeff, log_height_nat_cast_le_finrank_mul, h_mem_1263]

theorem eval_eliminant_eq_zero (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (x y : ℂ) (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0) (hl : polynomial_expression_bound_map_of_monomials c 1 x y i = 0) :
    Polynomial.aeval x (specialized_curve_polynomial Ψ c i) = 0 := by
  have hl' : ((c i 0 : ℤ) : ℂ) + (c i 1 : ℂ) * x +
      (c i 2 : ℂ) * y = 0 := by
    simpa [polynomial_expression_bound_map_of_monomials] using hl
  unfold specialized_curve_polynomial
  split_ifs with h2
  · simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
    simpa [h2] using hl'
  · have hy : -((c i 0 : ℂ) + (c i 1 : ℂ) * x) =
        (c i 2 : ℂ) * y := by linear_combination -hl'
    rw [map_sum]
    have key : ∀ m ∈ Ψ.support, Polynomial.aeval x (Polynomial.C (Ψ.coeff m) *
        Polynomial.X ^ (m 0) * (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^
          (m 1) * Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) =
        (c i 2 : ℂ) ^ Ψ.totalDegree *
          ((Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1))) := by
      intro m hm
      have hle : m 1 ≤ Ψ.totalDegree := by
        have := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
        omega
      simp only [map_mul, map_pow, map_neg, map_add, Polynomial.aeval_X, eq_intCast,
        map_intCast]
      rw [hy, mul_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    have he : MvPolynomial.aeval ![x, y] Ψ = ∑ m ∈ Ψ.support,
        (Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [← he, hΨ, mul_zero]

theorem aeval_bivariate_to_iterated : ∃ e : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ),
    ∀ p, e p = (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)) p := by
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 0)) (X 1)
  have hgf : g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f, g, Polynomial.eval₂_C]
    · intro i; fin_cases i <;> simp [f, g]
  have hfg : f.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_rat _ _
      · simp [f, g]
    · simp [f, g]
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, fun p => rfl⟩

theorem resultant_ne_zero_of_frame (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w_arith.LevelSeven_1.Field.Frame n Ψ c s b x₀ y₀) : specialize_binary_polynomial_1 Ψ ≠ 0 := by
  obtain ⟨-, -, -, hc0, hlc⟩ := bivariate_degree_bounds n Ψ c s b x₀ y₀ h
  obtain ⟨e, he⟩ := aeval_bivariate_to_iterated
  let φ : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hφ : Function.Injective φ := Polynomial.map_injective _ Int.cast_injective
  have hPQ : (bivariate_to_iterated_2 Ψ).map φ = e (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [he]
    have key : (Polynomial.mapRingHom φ).comp
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial (Polynomial ℤ)).toRingHom =
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; fin_cases i <;> simp [φ]
    exact congrArg (fun F => F Ψ) key
  have hirr : Irreducible ((bivariate_to_iterated_2 Ψ).map φ) := by
    rw [hPQ]; exact (MulEquiv.irreducible_iff e).2 h.minimal_relation_of_independent_eval
  have hprim : ((bivariate_to_iterated_2 Ψ).map φ).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h1 := (Polynomial.C_dvd_iff_dvd_coeff r _).1 hr ((bivariate_to_iterated_2 Ψ).map φ).natDegree
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_map_of_injective hφ, hlc] at h1
    refine isUnit_of_dvd_unit h1 ?_
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have hq : ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc0
    exact Polynomial.isUnit_C.2 hq.isUnit
  have h_irred_41 := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).1 hirr
  let ι : Polynomial ℤ →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp φ
  have hι : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp hφ
  rw [Polynomial.map_map] at h_irred_41
  have hsep : ((bivariate_to_iterated_2 Ψ).map ι).Separable := h_irred_41.separable
  have eva_108 := Polynomial.resultant_ne_zero _ _ hsep
  rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.natDegree_map_eq_of_injective hι, Polynomial.resultant_map_map] at eva_108
  intro h0
  apply eva_108
  unfold specialize_binary_polynomial_1 at h0
  rw [h0, map_zero]

theorem coeff_mul_linear_pow_of_le (u v : ℤ) (a b k : ℕ) (hk : a + b ≤ k) :
    (Polynomial.X ^ a * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ b).coeff k =
      if a + b = k then u ^ b else 0 := by
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
  have hd : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 :=
    Polynomial.natDegree_linear_le
  split_ifs with h
  · have e : k - a = b * 1 := by omega
    rw [e, Polynomial.coeff_pow_of_natDegree_le hd, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc _ ≤ b * 1 := Polynomial.natDegree_pow_le_of_le b hd
      _ < k - a := by omega

theorem exponent_sum_le_total_degree_2 (Ψ : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ Ψ.support) :
    m 0 + m 1 ≤ Ψ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this

theorem coeff_eliminant_top_sum (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (nor_101 : c i 2 ≠ 0) :
    (specialized_curve_polynomial Ψ c i).coeff Ψ.totalDegree = ∑ m ∈ Ψ.support,
      Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1) *
        (if m 0 + m 1 = Ψ.totalDegree then (-c i 1) ^ m 1 else 0) := by
  unfold specialized_curve_polynomial
  rw [if_neg nor_101, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
      (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
      Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1) =
      Polynomial.C (Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1)) *
        (Polynomial.X ^ (m 0) *
          (Polynomial.C (-c i 1) * Polynomial.X + Polynomial.C (-c i 0)) ^ (m 1)) := by
    simp only [map_mul, map_pow, map_neg]; ring
  rw [e, Polynomial.coeff_C_mul, coeff_mul_linear_pow_of_le _ _ _ _ _ (exponent_sum_le_total_degree_2 Ψ m hm)]

theorem coeff_eliminant_top_eq_eval (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (nor_101 : c i 2 ≠ 0) :
    (((specialized_curve_polynomial Ψ c i).coeff Ψ.totalDegree : ℤ) : ℚ) =
      (c i 2 : ℚ) ^ Ψ.totalDegree * (top Ψ).eval (-(c i 1 : ℚ) / c i 2) := by
  have h_loc_5055 : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast nor_101
  rw [coeff_eliminant_top_sum Ψ c i nor_101]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.eval_finsetSum, Finset.sum_filter,
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := exponent_sum_le_total_degree_2 Ψ m hm
  have exists_weighted_homogeneous_monic_relation : m.degree = m 0 + m 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rw [exists_weighted_homogeneous_monic_relation, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  split_ifs with h_le_3673
  · obtain ⟨k, hk⟩ : ∃ k, Ψ.totalDegree = k + m 1 := ⟨Ψ.totalDegree - m 1, by omega⟩
    simp
    rw [hk, Nat.add_sub_cancel, pow_add, div_pow]
    field_simp
  · simp

theorem eliminant_ne_zero_of_frame (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w_arith.LevelSeven_1.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    specialized_curve_polynomial Ψ c i ≠ 0 := by
  obtain ⟨hD1, -, -, -, -⟩ := bivariate_degree_bounds n Ψ c s b x₀ y₀ h
  have hcop := h.inf.2.2 i
  have htop := h.inf.1
  by_cases nor_101 : c i 2 = 0
  · have hc1 : c i 1 ≠ 0 := by
      intro hc1
      have h0 : polynomial_expression_bound_map_of_monomials c (0 : Polynomial ℚ) 1 Polynomial.X i = 0 := by
        simp [polynomial_expression_bound_map_of_monomials, hc1, nor_101]
      rw [h0, isCoprime_zero_right] at hcop
      have := Polynomial.natDegree_eq_zero_of_isUnit hcop
      omega
    unfold specialized_curve_polynomial
    rw [if_pos nor_101]
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
    simp at this
    exact hc1 this
  · have h_loc_5055 : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast nor_101
    have coefficient_linear_map_3 : (polynomial_expression_bound_map_of_monomials c (0 : Polynomial ℚ) 1 Polynomial.X i).eval (-(c i 1 : ℚ) / c i 2) = 0 := by
      simp [polynomial_expression_bound_map_of_monomials]
      field_simp
      ring
    have trace_bound_of_entry_bounds : (top Ψ).eval (-(c i 1 : ℚ) / c i 2) ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.eval   (-(c i 1 : ℚ) / c i 2)) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, h0, coefficient_linear_map_3, mul_zero, add_zero,
        Polynomial.eval_one] at this
      exact zero_ne_one this
    have h_loc_16179 := coeff_eliminant_top_eq_eval Ψ c i         nor_101
    intro h0
    rw [h0, Polynomial.coeff_zero, Int.cast_zero] at h_loc_16179
    exact (mul_ne_zero (pow_ne_zero _ h_loc_5055) trace_bound_of_entry_bounds) h_loc_16179.symm

theorem coeff_norm_eq_sum_of_support_subset_1 (p : Polynomial ℤ) (S : Finset ℕ) (hS : p.support ⊆ S) :
    exists_quartic_decomposition p = ∑ i ∈ S, |p.coeff i| := by
  unfold exists_quartic_decomposition
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem coeff_norm_monomial (k : ℕ) (a : ℤ) : exists_quartic_decomposition (Polynomial.monomial k a) = |a| := by
  rw [coeff_norm_eq_sum_of_support_subset_1 _ {k} (Polynomial.support_monomial_subset k a)]
  simp

theorem bivariate_to_iterated_eq_sum (Ψ : MvPolynomial (Fin 2) ℤ) :
    bivariate_to_iterated_2 Ψ = ∑ m ∈ Ψ.support,
      Polynomial.C (Polynomial.monomial (m 0) (Ψ.coeff m)) * Polynomial.X ^ (m 1) := by
  unfold bivariate_to_iterated_2
  conv_lhs => rw [Ψ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  rw [← mul_assoc]
  congr 2

theorem coeff_bivariate_to_iterated_1 (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) :
    (bivariate_to_iterated_2 Ψ).coeff j = ∑ m ∈ Ψ.support,
      if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0 := by
  rw [bivariate_to_iterated_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]

theorem iterated_coeff_bounds (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : Bounded_1 n Ψ)
    (j : ℕ) : exists_quartic_decomposition ((bivariate_to_iterated_2 Ψ).coeff j) ≤ 2 ^ n ∧ ((bivariate_to_iterated_2 Ψ).coeff j).natDegree ≤ n := by
  rw [coeff_bivariate_to_iterated_1]
  constructor
  · refine (Finset.le_sum_of_subadditive exists_quartic_decomposition (by simp [exists_quartic_decomposition]) (fun p q => (quartic_invariant_mul_and_neg p q).1)
      _ _).trans ?_
    calc ∑ m ∈ Ψ.support,
          exists_quartic_decomposition (if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0)
        ≤ ∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℤ) := Finset.sum_le_sum fun m _ => by
          split_ifs
          · rw [coeff_norm_monomial, Int.abs_eq_natAbs]
          · simp [exists_quartic_decomposition]
      _ ≤ 2 ^ n := by exact_mod_cast hb.2
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · refine (Polynomial.natDegree_monomial_le _).trans (le_trans ?_ hb.1)
      have := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      omega
    · simp

theorem derivative_coeff_norm_degree_bounds (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : Bounded_1 n Ψ)
    (hd : (bivariate_to_iterated_2 Ψ).natDegree ≤ n) (j : ℕ) :
    exists_quartic_decomposition ((Polynomial.derivative (bivariate_to_iterated_2 Ψ)).coeff j) ≤ ((n * 2 ^ n : ℕ) : ℤ) ∧
      ((Polynomial.derivative (bivariate_to_iterated_2 Ψ)).coeff j).natDegree ≤ n := by
  rw [Polynomial.coeff_derivative]
  obtain ⟨h1, h2⟩ := iterated_coeff_bounds n Ψ hb (j + 1)
  by_cases hj : j + 1 ≤ n
  · have e : ((j : Polynomial ℤ) + 1) = Polynomial.monomial 0 ((j + 1 : ℕ) : ℤ) := by
      rw [Polynomial.monomial_zero_left]; simp
    rw [e]
    constructor
    · refine ((quartic_invariant_mul_and_neg _ _).2.1).trans ?_
      rw [coeff_norm_monomial, abs_of_nonneg (by positivity)]
      have : ((j + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hj
      push_cast
      nlinarith [rational_family_bound_nonneg ((bivariate_to_iterated_2 Ψ).coeff (j + 1))]
    · rw [Polynomial.monomial_zero_left]
      exact (Polynomial.natDegree_mul_C_le _ _).trans h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp [exists_quartic_decomposition]

theorem sylvester_entry_eq_coeff (f g : Polynomial (Polynomial ℤ)) (m k : ℕ)
    (i j : Fin (m + k)) :
    Polynomial.sylvester f g m k i j = 0 ∨ (∃ t, Polynomial.sylvester f g m k i j = f.coeff t) ∨
      ∃ t, Polynomial.sylvester f g m k i j = g.coeff t := by
  unfold Polynomial.sylvester
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

theorem factorial_mul_pow_le_two_pow (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    k.factorial * (n * 2 ^ n) ^ k ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  have hn2 : n ≤ 2 ^ n := (Nat.lt_pow_self (by norm_num)).le
  have h1 : k.factorial ≤ (2 * n) ^ (2 * n) :=
    (Nat.factorial_le_pow k).trans
      ((Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk))
  have h2 : (n * 2 ^ n) ^ k ≤ (n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_right (by positivity) hk
  have h3 : (2 * n) ^ (2 * n) ≤ (2 ^ (n + 1)) ^ (2 * n) :=
    Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
  have h4 : (n * 2 ^ n) ^ (2 * n) ≤ (2 ^ n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn2) _
  calc k.factorial * (n * 2 ^ n) ^ k
      ≤ (2 ^ (n + 1)) ^ (2 * n) * (2 ^ n * 2 ^ n) ^ (2 * n) :=
        Nat.mul_le_mul (h1.trans h3) (h2.trans h4)
    _ = 2 ^ (6 * n ^ 2 + 2 * n) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring

theorem resultant_degree_norm_bounds (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w_arith.LevelSeven_1.Field.Frame n Ψ c s b x₀ y₀) :
    (specialize_binary_polynomial_1 Ψ).natDegree ≤ 2 * n ^ 2 ∧ exists_quartic_decomposition (specialize_binary_polynomial_1 Ψ) ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  obtain ⟨hD1, h_exists_127, exists_weighted_homogeneous_monic_relation, -, -⟩ := bivariate_degree_bounds n Ψ c s b x₀ y₀ h
  have hb := h.size.1
  have hn : 1 ≤ n := hD1.trans h_exists_127
  have h_loc_13041 : (bivariate_to_iterated_2 Ψ).natDegree ≤ n := exists_weighted_homogeneous_monic_relation ▸ h_exists_127
  have h_loc_7783 := Polynomial.natDegree_derivative_le (bivariate_to_iterated_2 Ψ)
  have h_loc_576 : ∀ i j, exists_quartic_decomposition (Polynomial.sylvester (bivariate_to_iterated_2 Ψ) (Polynomial.derivative (bivariate_to_iterated_2 Ψ))
      (bivariate_to_iterated_2 Ψ).natDegree (Polynomial.derivative (bivariate_to_iterated_2 Ψ)).natDegree i j) ≤ n * 2 ^ n ∧
      (Polynomial.sylvester (bivariate_to_iterated_2 Ψ) (Polynomial.derivative (bivariate_to_iterated_2 Ψ))
      (bivariate_to_iterated_2 Ψ).natDegree (Polynomial.derivative (bivariate_to_iterated_2 Ψ)).natDegree i j).natDegree ≤ n := by
    intro i j
    rcases sylvester_entry_eq_coeff (bivariate_to_iterated_2 Ψ) (Polynomial.derivative (bivariate_to_iterated_2 Ψ)) _ _ i j
      with e | ⟨t, e⟩ | ⟨t, e⟩ <;> rw [e]
    · simp [exists_quartic_decomposition]
    · obtain ⟨h1, h2⟩ := iterated_coeff_bounds n Ψ hb t
      refine ⟨h1.trans ?_, h2⟩
      exact_mod_cast Nat.le_mul_of_pos_left _ hn
    · exact_mod_cast derivative_coeff_norm_degree_bounds n Ψ hb h_loc_13041 t
  obtain ⟨h_loc_11673, h_loc_6688⟩ := det_norm_degree_bounds _ (n * 2 ^ n) n _ h_loc_576
  have hk : (bivariate_to_iterated_2 Ψ).natDegree + (Polynomial.derivative (bivariate_to_iterated_2 Ψ)).natDegree ≤ 2 * n := by
    omega
  unfold specialize_binary_polynomial_1 Polynomial.resultant
  constructor
  · refine h_loc_6688.trans ?_
    calc _ ≤ 2 * n * n := Nat.mul_le_mul_right _ hk
      _ = 2 * n ^ 2 := by ring
  · refine h_loc_11673.trans ?_
    exact_mod_cast factorial_mul_pow_le_two_pow n _ hn hk

theorem coeff_norm_eq_sum (p : Polynomial ℤ) (t : Finset ℕ) (ht : p.support ⊆ t) :
    exists_quartic_decomposition p = ∑ j ∈ t, |p.coeff j| := by
  unfold exists_quartic_decomposition
  refine Finset.sum_subset ht fun x _ hx => ?_
  rw [Polynomial.notMem_support_iff.mp hx, abs_zero]

theorem polynomial_norm_const (a : ℤ) : exists_quartic_decomposition (Polynomial.C a) = |a| := by
  rw [coeff_norm_eq_sum _ {0} (Polynomial.support_C_subset a)]
  simp

theorem coeff_norm_pow_x (k : ℕ) : exists_quartic_decomposition ((Polynomial.X : Polynomial ℤ) ^ k) = 1 := by
  rw [coeff_norm_eq_sum _ {k} (Polynomial.support_X_pow k).le]
  simp

theorem polynomial_norm_mul_le_1 (p q : Polynomial ℤ) (B C : ℤ) (hp : exists_quartic_decomposition p ≤ B) (hq : exists_quartic_decomposition q ≤ C) :
    exists_quartic_decomposition (p * q) ≤ B * C :=
  (quartic_invariant_mul_and_neg p q).2.1.trans (mul_le_mul hp hq (rational_family_bound_nonneg q) ((rational_family_bound_nonneg p).trans hp))

theorem coeff_norm_pow_le_1 (p : Polynomial ℤ) (k : ℕ) : exists_quartic_decomposition (p ^ k) ≤ exists_quartic_decomposition p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, polynomial_norm_const, abs_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact polynomial_norm_mul_le_1 _ _ _ _ ih le_rfl

theorem weighted_degree_le_sq_add (n D m : ℕ) (hm : m ≤ D) (hD : D ≤ n) :
    (n + 1) * m + n * (D - m) ≤ n ^ 2 + n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have : n * (m + k) ≤ n * n := Nat.mul_le_mul_left n hD
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem eliminant_degree_norm_bounds (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w_arith.LevelSeven_1.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    (specialized_curve_polynomial Ψ c i).natDegree ≤ n ∧ exists_quartic_decomposition (specialized_curve_polynomial Ψ c i) ≤ 2 ^ (n ^ 2 + 2 * n) := by
  obtain ⟨hD1, h_exists_127, -, -, -⟩ := bivariate_degree_bounds n Ψ c s b x₀ y₀ h
  have hc : ∀ j, |c i j| ≤ 2 ^ n := fun j => by
    have := h.size.2 i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have coefficient_linear_map_3 : exists_quartic_decomposition (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X) ≤ 2 ^ (n + 1) := by
    calc _ ≤ exists_quartic_decomposition (Polynomial.C (c i 0)) + exists_quartic_decomposition (Polynomial.C (c i 1) * Polynomial.X) :=
          (quartic_invariant_mul_and_neg _ _).1
      _ ≤ 2 ^ n + 2 ^ n * 1 := by
          refine add_le_add ((polynomial_norm_const _).le.trans (hc 0)) (polynomial_norm_mul_le_1 _ _ _ _
            ((polynomial_norm_const _).le.trans (hc 1)) ?_)
          rw [← pow_one (Polynomial.X : Polynomial ℤ), coeff_norm_pow_x]
      _ = 2 ^ (n + 1) := by ring
  have hdl : (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  unfold specialized_curve_polynomial
  split_ifs with h2
  · refine ⟨hdl.trans hD1 |>.trans h_exists_127, coefficient_linear_map_3.trans ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  · refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_⟩
    · have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [← Polynomial.C_pow, Polynomial.natDegree_C, add_zero]
      refine Polynomial.natDegree_mul_le.trans ?_
      refine (add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le _)))
        (Polynomial.natDegree_pow_le)).trans ?_
      rw [Polynomial.natDegree_neg]
      have := Nat.mul_le_mul_left (m 1) hdl
      omega
    · have log_height_le_of_size_bound : ∑ m ∈ Ψ.support, |Ψ.coeff m| ≤ 2 ^ n := by
        have := h.size.1.2
        simp only [Int.abs_eq_natAbs]
        exact_mod_cast this
      calc _ ≤ ∑ m ∈ Ψ.support, exists_quartic_decomposition (Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
              (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
              Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) :=
            Finset.le_sum_of_subadditive exists_quartic_decomposition (by simp [exists_quartic_decomposition]) (fun p q => (quartic_invariant_mul_and_neg p q).1) _ _
        _ ≤ ∑ m ∈ Ψ.support, |Ψ.coeff m| * 2 ^ (n ^ 2 + n) := Finset.sum_le_sum fun m hm => ?_
        _ = (∑ m ∈ Ψ.support, |Ψ.coeff m|) * 2 ^ (n ^ 2 + n) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 ^ n * 2 ^ (n ^ 2 + n) := mul_le_mul_of_nonneg_right log_height_le_of_size_bound (by positivity)
        _ = 2 ^ (n ^ 2 + 2 * n) := by rw [← pow_add]; ring_nf
      have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      have hL : exists_quartic_decomposition (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ≤
          2 ^ (n + 1) := by
        rw [(quartic_invariant_mul_and_neg _ 0).2.2]
        exact coefficient_linear_map_3
      have ht := polynomial_norm_mul_le_1 _ _ _ _ (polynomial_norm_mul_le_1 _ _ _ _
        (polynomial_norm_mul_le_1 _ _ _ _ (polynomial_norm_const (Ψ.coeff m)).le (coeff_norm_pow_x (m 0)).le)
        ((coeff_norm_pow_le_1 _ (m 1)).trans (pow_le_pow_left₀ (rational_family_bound_nonneg _) hL (m 1))))
        ((coeff_norm_pow_le_1 _ (Ψ.totalDegree - m 1)).trans
          (pow_le_pow_left₀ (rational_family_bound_nonneg _) ((polynomial_norm_const _).le.trans (hc 2)) _))
      refine ht.trans ?_
      rw [mul_one, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by have := weighted_degree_le_sq_add n Ψ.totalDegree (m 1) (by omega) h_exists_127; linarith))
        (abs_nonneg _)

theorem map_resultant_eq_zero_of_common_root {K : Type} [CommRing K] (φ : Polynomial ℤ →+* K) (y : K)
    (P Q : Polynomial (Polynomial ℤ)) (hP0 : P.natDegree ≠ 0) (hP : P.eval₂ φ y = 0)
    (hQ : Q.eval₂ φ y = 0) : φ (P.resultant Q) = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (m := P.natDegree) (n := Q.natDegree) P Q le_rfl le_rfl (Or.inl hP0)
  have := congrArg (Polynomial.eval₂ φ y) hpq
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP, hQ, zero_mul, add_zero,
    Polynomial.eval₂_C] at this
  exact this.symm

theorem frame_exceptional_root (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    {κ : Type} [Field κ] (s : Fin 4 → κ) (b x₀ y₀ : κ)
    (h : w_arith.LevelSeven_1.Field.Frame n Ψ c s b x₀ y₀) (x y : ℂ)
    (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0)
    (hc : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, polynomial_expression_bound_map_of_monomials c 1 x y i = 0) :
    Polynomial.aeval x (specialize_binary_polynomial Ψ c) = 0 := by
  obtain ⟨hD1, -, exists_weighted_homogeneous_monic_relation, -, -⟩ := bivariate_degree_bounds n Ψ c s b x₀ y₀ h
  unfold specialize_binary_polynomial
  rw [map_mul]
  rcases hc with hc | ⟨i, hi⟩
  · have e1 := (iterated_polynomial_partial_derivative _ Ψ x y).1
    have e2 := (iterated_polynomial_partial_derivative _ (pderiv 1 Ψ) x y).1
    rw [(iterated_polynomial_partial_derivative _ Ψ x y).2] at e2
    have h1 := map_resultant_eq_zero_of_common_root (Polynomial.eval₂RingHom (Int.castRingHom (ℂ)) x) y
      (bivariate_to_iterated_2 Ψ) (Polynomial.derivative (bivariate_to_iterated_2 Ψ)) (by rw [exists_weighted_homogeneous_monic_relation]; omega) (by rw [← e1]; exact hΨ)
      (by rw [← e2]; exact hc)
    have h2 : Polynomial.aeval x (specialize_binary_polynomial_1 Ψ) = 0 := by
      have e : algebraMap ℤ (ℂ) = Int.castRingHom _ := RingHom.ext_int _ _
      rw [Polynomial.aeval_def, e]; exact h1
    rw [h2, zero_mul]
  · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (eval_eliminant_eq_zero Ψ c i x y hΨ hi), mul_zero]

theorem exceptional_polynomial_degree_norm_bounds (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w_arith.LevelSeven_1.Field.Frame n Ψ c s b x₀ y₀) :
    (specialize_binary_polynomial Ψ c).natDegree ≤ 2 * n ^ 2 + 4 * n ∧ exists_quartic_decomposition (specialize_binary_polynomial Ψ c) ≤ 2 ^ (10 * n ^ 2 + 10 * n) := by
  obtain ⟨hd, hl⟩ := resultant_degree_norm_bounds n Ψ c s b x₀ y₀ h
  have hk := fun i => eliminant_degree_norm_bounds n Ψ c s b x₀ y₀ h i
  have m := fun p q => (quartic_invariant_mul_and_neg p q).2.1
  unfold specialize_binary_polynomial
  rw [Fin.prod_univ_four]
  constructor
  · have e0 := Polynomial.natDegree_mul_le (p := specialize_binary_polynomial_1 Ψ)
      (q := specialized_curve_polynomial Ψ c 0 * specialized_curve_polynomial Ψ c 1 * specialized_curve_polynomial Ψ c 2 * specialized_curve_polynomial Ψ c 3)
    have e1 := Polynomial.natDegree_mul_le
      (p := specialized_curve_polynomial Ψ c 0 * specialized_curve_polynomial Ψ c 1 * specialized_curve_polynomial Ψ c 2) (q := specialized_curve_polynomial Ψ c 3)
    have e2 := Polynomial.natDegree_mul_le
      (p := specialized_curve_polynomial Ψ c 0 * specialized_curve_polynomial Ψ c 1) (q := specialized_curve_polynomial Ψ c 2)
    have spe_100 := Polynomial.natDegree_mul_le (p := specialized_curve_polynomial Ψ c 0) (q := specialized_curve_polynomial Ψ c 1)
    have := (hk 0).1; have := (hk 1).1; have := (hk 2).1; have := (hk 3).1
    omega
  · have ad_mul_vec_mem := (m _ _).trans (mul_le_mul (hk 0).2 (hk 1).2 (rational_family_bound_nonneg _) (by positivity))
    have h_loc_5551 := (m _ _).trans (mul_le_mul ad_mul_vec_mem (hk 2).2 (rational_family_bound_nonneg _) (by positivity))
    have h_loc_18671 := (m _ _).trans (mul_le_mul h_loc_5551 (hk 3).2 (rational_family_bound_nonneg _) (by positivity))
    refine ((m _ _).trans (mul_le_mul hl h_loc_18671 (rational_family_bound_nonneg _) (by positivity))).trans (le_of_eq ?_)
    simp only [← pow_add]
    ring_nf

end modular_generator_bound_holds
theorem modular_generator_bound_holds : PolynomialIdentityWitness := by
  intro F _ _ n Ψ c s b x₀ y₀ h
  obtain ⟨hD1, h_exists_127, -, -, -⟩ := modular_generator_bound_holds.bivariate_degree_bounds n Ψ c s b x₀ y₀ h
  have h_ne_zero_173 : modular_generator_bound_holds.specialize_binary_polynomial Ψ c ≠ 0 := by
    unfold modular_generator_bound_holds.specialize_binary_polynomial
    refine mul_ne_zero (modular_generator_bound_holds.resultant_ne_zero_of_frame n Ψ c s b x₀ y₀ h) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => modular_generator_bound_holds.eliminant_ne_zero_of_frame n Ψ c s b x₀ y₀ h i
  obtain ⟨exists_weighted_homogeneous_monic_relation, level_ne_one⟩ := modular_generator_bound_holds.exceptional_polynomial_degree_norm_bounds n Ψ c s b x₀ y₀ h
  obtain ⟨f, hsep, hdvd, scaled_root_bound⟩ := modular_generator_bound_holds.exists_separable_divisor_same_roots _ h_ne_zero_173
  have h_loc_13924 : f.natDegree ≤ 2 * n ^ 2 + 4 * n :=
    (Polynomial.natDegree_le_of_dvd hdvd h_ne_zero_173).trans exists_weighted_homogeneous_monic_relation
  have hn : 1 ≤ n := hD1.trans h_exists_127
  refine ⟨f, ⟨hsep, ?_, ?_⟩, ?_⟩
  · nlinarith
  · intro i
    have h1 := modular_generator_bound_holds.abs_coeff_le_of_dvd f _ hdvd h_ne_zero_173 i
    have h2 : (2 : ℤ) ^ f.natDegree ≤ 2 ^ (2 * n ^ 2 + 4 * n) :=
      pow_le_pow_right₀ (by norm_num) h_loc_13924
    calc |f.coeff i| ≤ 2 ^ f.natDegree * modular_generator_bound_holds.exists_quartic_decomposition (modular_generator_bound_holds.specialize_binary_polynomial Ψ c) := h1
      _ ≤ 2 ^ (2 * n ^ 2 + 4 * n) * 2 ^ (10 * n ^ 2 + 10 * n) :=
        mul_le_mul h2 level_ne_one (modular_generator_bound_holds.rational_family_bound_nonneg _) (by positivity)
      _ = 2 ^ (12 * n ^ 2 + 14 * n) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ ((5 * n + 5) ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((exponential_growth_index n : ℕ) : ℤ) := by simp [exponential_growth_index]
  · intro x y hΨ hc
    have e : algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
    have h_loc_20096 : MvPolynomial.aeval ![x, y] Ψ = 0 := by
      rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map]; exact hΨ
    have hc' : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, polynomial_expression_bound_map_of_monomials c 1 x y i = 0 := by
      rcases hc with hc | hc
      · left
        rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map, ← MvPolynomial.pderiv_map]
        exact hc
      · exact Or.inr hc
    exact scaled_root_bound x (modular_generator_bound_holds.frame_exceptional_root n Ψ c s b x₀ y₀ h x y h_loc_20096 hc')

end w_arith.LevelSeven_1.Field
