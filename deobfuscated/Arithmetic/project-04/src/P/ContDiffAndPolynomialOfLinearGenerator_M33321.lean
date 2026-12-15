import P.WedgeDerivativePullbackSmul_M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.M
open Polynomial

section DifferentialExactness
variable {E : Type} [Field E]

def gram_form_eq_quadratic_of_sum (de : ℕ) (a : Fin (de + 1) → E) : MvPolynomial (Fin 2) E :=
  ∑ k : Fin (de + 1), MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (de - k)

theorem binary_form_is_homogeneous (de : ℕ) (a : Fin (de + 1) → E) : (gram_form_eq_quadratic_of_sum de a).IsHomogeneous de := by
  unfold gram_form_eq_quadratic_of_sum
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  have hk := k.isLt
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (a k)).mul
    ((MvPolynomial.isHomogeneous_X E (0 : Fin 2)).pow (k : ℕ))).mul
    ((MvPolynomial.isHomogeneous_X E (1 : Fin 2)).pow (de - k))
  convert h using 1
  omega

theorem combined_theta_values_eval {A : Type} [CommRing A] [Algebra E A] (de : ℕ) (a : Fin (de + 1) → E)
    (v : Fin 2 → A) : MvPolynomial.aeval v (gram_form_eq_quadratic_of_sum de a) =
      ∑ k : Fin (de + 1), algebraMap E A (a k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [gram_form_eq_quadratic_of_sum, map_sum, mul_assoc]

theorem eval_binary_form (de : ℕ) (a : Fin (de + 1) → E) (v : Fin 2 → E) :
    MvPolynomial.eval v (gram_form_eq_quadratic_of_sum de a) = ∑ k : Fin (de + 1), a k * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [gram_form_eq_quadratic_of_sum, map_sum, mul_assoc]

theorem ramification_form_expansion {E' : Type} [Field E'] (s : E →+* E') (de : ℕ) (a : Fin (de + 1) → E) :
    MvPolynomial.map s (gram_form_eq_quadratic_of_sum de a) = gram_form_eq_quadratic_of_sum de (fun k => s (a k)) := by
  simp [gram_form_eq_quadratic_of_sum, map_sum]

theorem gram_form_smul (de : ℕ) (μ : E) (a : Fin (de + 1) → E) :
    gram_form_eq_quadratic_of_sum de (fun k => μ * a k) = MvPolynomial.C μ * gram_form_eq_quadratic_of_sum de a := by
  simp only [gram_form_eq_quadratic_of_sum, Finset.mul_sum, MvPolynomial.C_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem form_eq_coefficient_expansion (m0 : RationalBoxApproximation.integer_exponent_data) {K : Type} [Field K] [Infinite K] {de : ℕ} (g : HomogeneousBinaryMap K de) (i : Fin 2) :
    ![g.F, g.G] i = gram_form_eq_quadratic_of_sum de (fun k => indexed_coefficients de ![g.F, g.G] (i, k)) := by
  obtain ⟨-, -, -, -, -, hact, -⟩ := m0 K de g
  apply MvPolynomial.funext
  intro v
  have e1 : MvPolynomial.eval v (![g.F, g.G] i) = g.arithmeticAction_1 v i := by fin_cases i <;> rfl
  rw [e1, hact v i, eval_binary_form]

def cont_diff_and_polynomial_of_linear_generators (de : ℕ) (a : Fin (de + 1) → E) : E[X] := ∑ k : Fin (de + 1), C (a k) * X ^ (k : ℕ)

theorem line_coefficient_degree_bound (de : ℕ) (a : Fin (de + 1) → E) (k : Fin (de + 1)) : (cont_diff_and_polynomial_of_linear_generators de a).coeff k = a k := by
  simp [cont_diff_and_polynomial_of_linear_generators, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

theorem constructed_polynomial_degree_le_1 (de : ℕ) (a : Fin (de + 1) → E) : (cont_diff_and_polynomial_of_linear_generators de a).natDegree ≤ de := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := k.isLt
  omega

theorem bivariate_eval_sum (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    (cont_diff_and_polynomial_of_linear_generators de a).eval x = ∑ k : Fin (de + 1), a k * x ^ (k : ℕ) := by
  simp [cont_diff_and_polynomial_of_linear_generators, eval_finsetSum]

theorem eq_of_coeffs_of_nat_degree_le (de : ℕ) (p : E[X]) (hp : p.natDegree ≤ de) : p = cont_diff_and_polynomial_of_linear_generators de (fun k => p.coeff k) := by
  ext n
  simp only [cont_diff_and_polynomial_of_linear_generators, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hn : n ≤ de
  · rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    have := b.isLt
    omega

def Com_101 (de : ℕ) (c : Fin 2 × Fin (de + 1) → E) (v y : Fin 2 → E) : Prop :=
  (∑ k : Fin (de + 1), c (0, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 1 =
    (∑ k : Fin (de + 1), c (1, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 0

theorem homogeneous_sum_at_infinity (de : ℕ) (a : Fin (de + 1) → E) :
    ∑ k : Fin (de + 1), a k * ((1 : E) ^ (k : ℕ) * (0 : E) ^ (de - k)) = a (Fin.last de) := by
  rw [Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have : (b : ℕ) < de := Fin.val_lt_last hb
    rw [zero_pow (by omega), mul_zero, mul_zero]
  · simp

theorem homogeneous_sum_at_one (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    ∑ k : Fin (de + 1), a k * (x ^ (k : ℕ) * (1 : E) ^ (de - k)) = (cont_diff_and_polynomial_of_linear_generators de a).eval x := by
  simp [bivariate_eval_sum]

theorem product_expansion_of_local_factors (α β γ δ : E) (w : Fin 2 → E) (hw : w ≠ 0) (h1 : α * w 1 = β * w 0)
    (h2 : γ * w 1 = δ * w 0) : α * δ = β * γ := by
  have e1 : w 1 * (α * δ - β * γ) = 0 := by linear_combination δ * h1 - β * h2
  have e0 : w 0 * (α * δ - β * γ) = 0 := by linear_combination γ * h1 - α * h2
  by_contra eva_108
  have hd : α * δ - β * γ ≠ 0 := sub_ne_zero.mpr eva_108
  apply hw
  funext i
  fin_cases i
  · simpa using (mul_eq_zero.mp e0).resolve_right hd
  · simpa using (mul_eq_zero.mp e1).resolve_right hd

theorem proportional_of_cross_mul_eq (P Q p q : E[X]) (hcop : IsCoprime P Q) (hP : P ≠ 0) (hd : p.natDegree ≤ P.natDegree)
    (h : p * Q = q * P) : ∃ μ : E, p = C μ * P ∧ q = C μ * Q := by
  obtain ⟨r, hr⟩ : P ∣ p := hcop.dvd_of_dvd_mul_right ⟨q, by rw [h, mul_comm]⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, r = C μ := by
    by_cases hr' : r = 0
    · exact ⟨0, by simp [hr']⟩
    · refine ⟨r.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
      have := natDegree_mul hP hr'
      rw [← hr] at this
      omega
  subst hr
  refine ⟨μ, mul_comm _ _, ?_⟩
  apply mul_right_cancel₀ hP
  rw [← h]
  ring

end DifferentialExactness

theorem lift_coordinates_proportional {E : Type} [Field E] (w : Fin 2 → E) (z : Option E) (h : RationalBoxApproximation.adapted_coordinate_lift w = z) :
    w 0 * derivation_embedding_entry_1 z 1 = w 1 * derivation_embedding_entry_1 z 0 := by
  unfold RationalBoxApproximation.adapted_coordinate_lift at h
  split_ifs at h with h1
  · subst h
    simp [derivation_embedding_entry_1, h1]
  · subst h
    simp only [derivation_embedding_entry_1, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, mul_one]
    field_simp

theorem derivation_entry_map {A B : Type} [Field A] [Field B] (s : A →+* B) (x : Option A) :
    derivation_embedding_entry_1 (x.map s) = fun i => s (derivation_embedding_entry_1 x i) := by
  cases x <;> funext i <;> fin_cases i <;> simp [derivation_embedding_entry_1]

theorem derivation_embedding_entry_ne_zero {A : Type} [Field A] (x : Option A) : derivation_embedding_entry_1 x ≠ 0 := by
  cases x with
  | none => intro h; simpa [derivation_embedding_entry_1] using congrFun h 0
  | some a => intro h; simpa [derivation_embedding_entry_1] using congrFun h 1

theorem integer_constraints_of_many_points (m0 : RationalBoxApproximation.integer_exponent_data) {K ι : Type} [Field K] {de : ℕ} (g : HomogeneousBinaryMap K de) (T : Finset ι)
    (p : ι → Option K) (hp : Function.Injective p) (integer_constraint_entry : ι → Fin 2 → K) (hy0 : ∀ x ∈ T, integer_constraint_entry x ≠ 0)
    (hT : 2 * de < T.card) (hg : ∀ x ∈ T, Com_101 de (indexed_coefficients de ![g.F, g.G]) (derivation_embedding_entry_1 (p x)) (integer_constraint_entry x))
    (c : Fin 2 × Fin (de + 1) → K) (hc : ∀ x ∈ T, Com_101 de c (derivation_embedding_entry_1 (p x)) (integer_constraint_entry x)) :
    ∃ μ : K, c = μ • indexed_coefficients de ![g.F, g.G] := by
  classical
  obtain ⟨h_loc_13041, h_loc_7783, hcop, htop, h_loc_16179, -⟩ := m0 K de g
  set commuting_span_involution_bound := indexed_coefficients de ![g.F, g.G] with h_le_1258
  set P := RationalBoxApproximation.vanishing_of_homogeneous_saturation g.F
  set Q := RationalBoxApproximation.vanishing_of_homogeneous_saturation g.G
  have hP : P = cont_diff_and_polynomial_of_linear_generators de (fun k => commuting_span_involution_bound (0, k)) := by
    rw [eq_of_coeffs_of_nat_degree_le de P h_loc_13041]; congr 1; funext k; exact (h_loc_16179 k).1.symm
  have hQ : Q = cont_diff_and_polynomial_of_linear_generators de (fun k => commuting_span_involution_bound (1, k)) := by
    rw [eq_of_coeffs_of_nat_degree_le de Q h_loc_7783]; congr 1; funext k; exact (h_loc_16179 k).2.symm
  set pc := cont_diff_and_polynomial_of_linear_generators de (fun k => c (0, k))
  set qc := cont_diff_and_polynomial_of_linear_generators de (fun k => c (1, k))
  set R := pc * Q - qc * P with hR
  have h_loc_23105 : R.natDegree ≤ 2 * de := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : pc.natDegree ≤ de := constructed_polynomial_degree_le_1 de _
      exact natDegree_mul_le.trans (by omega)
    · have h1 : qc.natDegree ≤ de := constructed_polynomial_degree_le_1 de _
      exact natDegree_mul_le.trans (by omega)
  set ArithmeticProjectorData : Finset K := (T.image p).eraseNone
  have hroots : ∀ a ∈ ArithmeticProjectorData, R.eval a = 0 := by
    intro a ha
    rw [Finset.mem_eraseNone, Finset.mem_image] at ha
    obtain ⟨x, hx, hpx⟩ := ha
    have h1 := hc x hx
    have h2 := hg x hx
    unfold Com_101 at h1 h2
    rw [hpx] at h1 h2
    simp only [derivation_embedding_entry_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    rw [homogeneous_sum_at_one, homogeneous_sum_at_one] at h1 h2
    rw [← hP, ← hQ] at h2
    have := product_expansion_of_local_factors _ _ _ _ (integer_constraint_entry x) (hy0 x hx) h1 h2
    simp only [hR, eval_sub, eval_mul]
    rw [this]; ring
  have h_le_1608 : R = 0 := by
    by_cases hn : none ∈ T.image p
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hn
      have h1 := hc x hx
      have h2 := hg x hx
      unfold Com_101 at h1 h2
      rw [hpx] at h1 h2
      simp only [derivation_embedding_entry_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
      rw [homogeneous_sum_at_infinity, homogeneous_sum_at_infinity] at h1 h2
      have hx' := product_expansion_of_local_factors _ _ _ _ (integer_constraint_entry x) (hy0 x hx) h1 h2
      have h_loc_1479 : R.coeff (2 * de) = 0 := by
        rw [hR, coeff_sub, two_mul,
          coeff_mul_add_eq_of_natDegree_le (constructed_polynomial_degree_le_1 de _) (by rw [hQ]; exact constructed_polynomial_degree_le_1 de _),
          coeff_mul_add_eq_of_natDegree_le (constructed_polynomial_degree_le_1 de _) (by rw [hP]; exact constructed_polynomial_degree_le_1 de _)]
        have e0 := line_coefficient_degree_bound de (fun k => c (0, k)) (Fin.last de)
        have e1 := line_coefficient_degree_bound de (fun k => c (1, k)) (Fin.last de)
        have e2 := line_coefficient_degree_bound de (fun k => commuting_span_involution_bound (0, k)) (Fin.last de)
        have spe_100 := line_coefficient_degree_bound de (fun k => commuting_span_involution_bound (1, k)) (Fin.last de)
        simp only [Fin.val_last] at e0 e1 e2 spe_100
        rw [hP, hQ, e0, e1, e2, spe_100, hx']
        ring
      have hcard : 2 * de ≤ ArithmeticProjectorData.card := by
        rw [Finset.card_eraseNone_of_mem hn, Finset.card_image_of_injective _ hp]
        omega
      by_contra hlo_118
      have eva_108 : R.natDegree ≠ 2 * de := fun h =>
        hlo_118 (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h]; exact h_loc_1479))
      exact hlo_118 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R ArithmeticProjectorData hroots (by omega))
    · have hcard : T.card = ArithmeticProjectorData.card := by
        rw [Finset.card_eraseNone_of_not_mem hn, Finset.card_image_of_injective _ hp]
      exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R ArithmeticProjectorData hroots (by omega)
  have heq : pc * Q = qc * P := sub_eq_zero.mp h_le_1608
  obtain ⟨μ, hμ0, hμ1⟩ : ∃ μ : K, pc = C μ * P ∧ qc = C μ * Q := by
    rcases htop with h | h
    · have h_mem_1963 : P.natDegree = de := le_antisymm h_loc_13041 (le_natDegree_of_ne_zero h)
      have hP0 : P ≠ 0 := fun h' => h (by simp [h'])
      exact proportional_of_cross_mul_eq P Q pc qc hcop hP0 (by rw [h_mem_1963]; exact constructed_polynomial_degree_le_1 de _) heq
    · have h_loc_10099 : Q.natDegree = de := le_antisymm h_loc_7783 (le_natDegree_of_ne_zero h)
      have h_ne_zero_368 : Q ≠ 0 := fun h' => h (by simp [h'])
      obtain ⟨μ, h1, h2⟩ := proportional_of_cross_mul_eq Q P qc pc hcop.symm h_ne_zero_368 (by rw [h_loc_10099]; exact constructed_polynomial_degree_le_1 de _)
        heq.symm
      exact ⟨μ, h2, h1⟩
  refine ⟨μ, ?_⟩
  funext integrable_fderiv_smul
  obtain ⟨i, k⟩ := integrable_fderiv_smul
  fin_cases i
  · have := congrArg (fun p => p.coeff k) hμ0
    simp only [coeff_C_mul] at this
    rw [line_coefficient_degree_bound, hP, line_coefficient_degree_bound] at this
    simpa using this
  · have := congrArg (fun p => p.coeff k) hμ1
    simp only [coeff_C_mul] at this
    rw [line_coefficient_degree_bound, hQ, line_coefficient_degree_bound] at this
    simpa using this

theorem finite_box_bound_of_integer_exponents (m0 : RationalBoxApproximation.integer_exponent_data) : RationalBoxApproximation.binary_map_lift_of_many_reductions := by
  intro K' K _ _ _ _ s de g T hT is_unit_of_matrix_base_change
  letI : Algebra K' K := s.toAlgebra
  obtain ⟨-, -, -, htop, h_loc_16179, hact, -, -, -⟩ := m0 K de g
  set commuting_span_involution_bound := indexed_coefficients de ![g.F, g.G] with h_le_1258
  have h_loc_4719 : ∀ x : Option K', ∃ y : Option K', x ∈ T → RationalBoxApproximation.prime_degree_bounds_map_cast_int_matrix g (x.map s) = y.map s := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy⟩ := is_unit_of_matrix_base_change x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose y hy using h_loc_4719
  have h_mem_528 : ∀ x ∈ T, Com_101 de commuting_span_involution_bound (derivation_embedding_entry_1 (x.map s)) (fun i => s (derivation_embedding_entry_1 (y x) i)) := by
    intro x hx
    have h1 := lift_coordinates_proportional (g.arithmeticAction_1 (derivation_embedding_entry_1 (x.map s))) _ (hy x hx)
    rw [derivation_entry_map s (y x)] at h1
    unfold Com_101
    rw [← hact (derivation_embedding_entry_1 (x.map s)) 0, ← hact (derivation_embedding_entry_1 (x.map s)) 1]
    exact h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, commuting_span_involution_bound (i₀, Fin.last de) ≠ 0 := by
    rcases htop with h | h
    · exact ⟨0, by rw [(h_loc_16179 (Fin.last de)).1]; simpa [Fin.val_last] using h⟩
    · exact ⟨1, by rw [(h_loc_16179 (Fin.last de)).2]; simpa [Fin.val_last] using h⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K' K, φ (commuting_span_involution_bound (i₀, Fin.last de)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₀ ((Module.forall_dual_apply_eq_zero_iff K' _).mp h)
  have key : ∀ (a : K) (b : K'), φ (a * s b) = φ a * b := fun a b => by
    have e : a * s b = b • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have grading_compatibility_of_conjugation : ∀ (i : Fin 2) (v : Fin 2 → K') (z : K'),
      φ ((∑ k : Fin (de + 1), commuting_span_involution_bound (i, k) * (s (v 0) ^ (k : ℕ) * s (v 1) ^ (de - k))) * s z) =
        (∑ k : Fin (de + 1), φ (commuting_span_involution_bound (i, k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * z := by
    intro i v z
    rw [Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_pow, ← map_mul, mul_assoc, ← map_mul, key]
    ring
  have h_mem_1681 : ∀ x ∈ T, Com_101 de (fun integrable_fderiv_smul => φ (commuting_span_involution_bound integrable_fderiv_smul)) (derivation_embedding_entry_1 x) (derivation_embedding_entry_1 (y x)) := by
    intro x hx
    have h := congrArg φ (h_mem_528 x hx)
    unfold Com_101 at h ⊢
    rw [derivation_entry_map] at h
    rw [grading_compatibility_of_conjugation, grading_compatibility_of_conjugation] at h
    exact h
  have lie_weight_generator : ∀ x ∈ T, Com_101 de (fun integrable_fderiv_smul => s (φ (commuting_span_involution_bound integrable_fderiv_smul))) (derivation_embedding_entry_1 (x.map s))
      (fun i => s (derivation_embedding_entry_1 (y x) i)) := by
    intro x hx
    have h := congrArg s (h_mem_1681 x hx)
    unfold Com_101 at h ⊢
    rw [derivation_entry_map]
    simpa only [map_mul, map_sum, map_pow] using h
  have hy0 : ∀ x ∈ T, (fun i => s (derivation_embedding_entry_1 (y x) i)) ≠ 0 := by
    intro x _
    rw [← derivation_entry_map]
    exact derivation_embedding_entry_ne_zero _
  obtain ⟨μ, h_loc_13972⟩ := integer_constraints_of_many_points m0 g T (fun x => x.map s) (Option.map_injective s.injective)
    (fun x i => s (derivation_embedding_entry_1 (y x) i)) hy0 (by omega) h_mem_528 _ lie_weight_generator
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h := congrFun h_loc_13972 (i₀, Fin.last de)
    simp only [zero_smul, Pi.zero_apply] at h
    exact hφ ((map_eq_zero_iff s s.injective).mp h)
  have hcomp : ∀ i : Fin 2, (fun k => s (φ (commuting_span_involution_bound (i, k)))) = fun k => μ * commuting_span_involution_bound (i, k) := fun i =>
    funext fun k => by simpa using congrFun h_loc_13972 (i, k)
  have hF : g.F = gram_form_eq_quadratic_of_sum de (fun k => commuting_span_involution_bound (0, k)) := form_eq_coefficient_expansion m0 g 0
  have hG : g.G = gram_form_eq_quadratic_of_sum de (fun k => commuting_span_involution_bound (1, k)) := form_eq_coefficient_expansion m0 g 1
  refine ⟨⟨gram_form_eq_quadratic_of_sum de (fun k => φ (commuting_span_involution_bound (0, k))), gram_form_eq_quadratic_of_sum de (fun k => φ (commuting_span_involution_bound (1, k))), binary_form_is_homogeneous _ _,
    binary_form_is_homogeneous _ _, ?_⟩, μ⁻¹, inv_ne_zero hμ, ?_, ?_⟩
  · intro v wed_100
    by_contra hcon
    push Not at hcon
    let ψ : AlgebraicClosure K' →ₐ[K'] AlgebraicClosure K := IsAlgClosed.lift
    have com_102 : ∀ i : Fin 2, ψ (MvPolynomial.aeval v (gram_form_eq_quadratic_of_sum de (fun k => φ (commuting_span_involution_bound (i, k))))) =
        algebraMap K (AlgebraicClosure K) μ *
          MvPolynomial.aeval (fun j => ψ (v j)) (gram_form_eq_quadratic_of_sum de (fun k => commuting_span_involution_bound (i, k))) := by
      intro i
      rw [combined_theta_values_eval, combined_theta_values_eval, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K' K (AlgebraicClosure K)]
      have h : s (φ (commuting_span_involution_bound (i, k))) = μ * commuting_span_involution_bound (i, k) := congrFun (hcomp i) k
      rw [show algebraMap K' K (φ (commuting_span_involution_bound (i, k))) = s (φ (commuting_span_involution_bound (i, k))) from rfl, h, map_mul]
      ring
    have hv' : (fun j => ψ (v j)) ≠ 0 := by
      intro h
      apply wed_100
      funext j
      have := congrFun h j
      simpa using this
    have hμ' : algebraMap K (AlgebraicClosure K) μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
    rcases g.eq_zero_of_residue_pairings _ hv' with h | h
    · apply h
      have := com_102 0
      rw [hcon.1, map_zero] at this
      rw [hF]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
    · apply h
      have := com_102 1
      rw [hcon.2, map_zero] at this
      rw [hG]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
  · show g.F = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (gram_form_eq_quadratic_of_sum de (fun k => φ (commuting_span_involution_bound (0, k))))
    rw [ramification_form_expansion, hcomp 0, gram_form_smul, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hF
  · show g.G = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (gram_form_eq_quadratic_of_sum de (fun k => φ (commuting_span_involution_bound (1, k))))
    rw [ramification_form_expansion, hcomp 1, gram_form_smul, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hG

end NumberFieldPolynomials_1.M
