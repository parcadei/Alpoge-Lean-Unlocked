module
public import P.Bounded_M51105
public import P.MapEvalNestedMvPolynomial_M31305

@[expose] public section

namespace w_arith.V.EffectiveForm_1.FiniteIndexData.IntegralPolynomialModels
open MvPolynomial w_arith.V.is_adapted_family w_arith.V.is_adapted_family.ArithmeticSpecialization_2

section h_arg_12637

variable {G : ℕ → ℕ}

theorem lt_prime_power_window_2 (hG : Num_100 G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem maj_100 (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (lt_prime_power_window_2 hG b).le) h b

theorem le_iterate_of_growth (hG : Num_100 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (lt_prime_power_window_2 hG _))

theorem le_iterate_of_le_of_le (hG : Num_100 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (maj_100 hG h b)

theorem iterate_bounds_add_mul_pow (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem lev_100 (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (iterate_bounds_add_mul_pow hG (le_iterate_of_le_of_le hG hx (le_max_left i j))
    (le_iterate_of_le_of_le hG hy (le_max_right i j))).1

theorem mat_101 (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (iterate_bounds_add_mul_pow hG (le_iterate_of_le_of_le hG hx (le_max_left i j))
    (le_iterate_of_le_of_le hG hy (le_max_right i j))).2.1

theorem pow_le_span_bounded_monomials (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (iterate_bounds_add_mul_pow hG (le_iterate_of_le_of_le hG hx (le_max_left i j))
    (le_iterate_of_le_of_le hG hy (le_max_right i j))).2.2

theorem factorial_mul_exp_pow_le (hG : Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (iterate_bounds_add_mul_pow hG hx hx).2.2

theorem apply_le_iterate_succ (hG : Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem iterate_le_jump_2 (hG : Num_100 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ jump_1 G b :=
  maj_100 hG (hi.trans (le_iterate_of_growth hG 99 b)) b

end h_arg_12637

section Norms

variable {σ τ : Type*}

def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem polynomial_size_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : iterated_polynomial_size P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem nested_polynomial_size_add_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset support_add,
    polynomial_size_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem polynomial_size_neg_1 (P : MvPolynomial σ ℤ) : iterated_polynomial_size (-P) = iterated_polynomial_size P := by
  simp [iterated_polynomial_size, support_neg]

theorem polynomial_size_sub_le_1 (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P - Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  rw [sub_eq_add_neg, ← polynomial_size_neg_1 Q]
  exact nested_polynomial_size_add_le P (-Q)

theorem polynomial_size_sum_le_1 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, iterated_polynomial_size (f i) :=
  Finset.le_sum_of_subadditive iterated_polynomial_size (by simp [iterated_polynomial_size]) nested_polynomial_size_add_le s f

theorem polynomial_size_monomial_le_1 (a : σ →₀ ℕ) (c : ℤ) : iterated_polynomial_size (monomial a c) ≤ c.natAbs := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset support_monomial_subset]
  simp [coeff_monomial]

theorem polynomial_size_monomial_mul_le (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (monomial a c * Q) ≤ c.natAbs * iterated_polynomial_size Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (polynomial_size_sum_le_1 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact polynomial_size_monomial_le_1 _ _

theorem nested_polynomial_size_mul_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (polynomial_size_sum_le_1 _ _).trans ((Finset.sum_le_sum fun a _ =>
    polynomial_size_monomial_mul_le _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem polynomial_size_rename_le_1 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    iterated_polynomial_size (rename f P) ≤ iterated_polynomial_size P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact polynomial_size_monomial_le_1 _ _

theorem polynomial_size_variable_pow_le (i : σ) (m : ℕ) : iterated_polynomial_size (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact polynomial_size_monomial_le_1 _ _

theorem polynomial_size_variable_le_one (i : σ) : iterated_polynomial_size (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using polynomial_size_variable_pow_le i 1

end Norms

section Relations

variable {γ α β σ μ : Type}

theorem bounded_rational_substitution_1 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (h_mem_2379 : a + E ≤ g)
    (hκ : κ ≤ g) (h_monic_17 : ∀ i, (mon i).degree = κ) (hden : Bounded_1 g den)
    (hnum : ∀ l, Bounded_1 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    Bounded_1 (g + 1) (auxiliary_relation_polynomials den num e u a E mon q) := by
  have ten_101 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hpos : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h_mem_1673 : ∀ v, (X v : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ).totalDegree = 1 := totalDegree_X
  have h_loc_22134 : ∀ v, iterated_polynomial_size (X v : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ) ≤ 1 := polynomial_size_variable_le_one
  have hrd : ∀ P : MvPolynomial (γ ⊕ α) ℤ, Bounded_1 g P →
      (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ parameter_index_type α β μ) P).totalDegree ≤ g ∧
      iterated_polynomial_size (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ parameter_index_type α β μ) P) ≤ 2 ^ g :=
    fun P hP => ⟨(totalDegree_rename_le _ _).trans hP.1, (polynomial_size_rename_le_1 _ _).trans hP.2⟩
  obtain ⟨d1, n1⟩ := hrd den hden
  have hX : ∀ v : γ ⊕ parameter_index_type α β μ, (X v : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ).totalDegree = 1 ∧
      iterated_polynomial_size (X v : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ) ≤ 1 := fun v => ⟨h_mem_1673 v, h_loc_22134 v⟩
  rcases q with l | b | ⟨b, i⟩
  · simp only [auxiliary_relation_polynomials]
    obtain ⟨d2, power_growth_estimate_of_le_pow⟩ := hrd (num l) (hnum l)
    obtain ⟨has_deriv_at_linear_exp_action, mem_succ_of_bounded_iteration⟩ := hX (.inr (.inl (.inr l)))
    refine ⟨(totalDegree_sub _ _).trans ?_, (polynomial_size_sub_le_1 _ _).trans ?_⟩
    · have := totalDegree_mul (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ)
      omega
    · have h1 := (nested_polynomial_size_mul_le (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ)).trans
        (Nat.mul_le_mul n1 mem_succ_of_bounded_iteration)
      omega
  · obtain ⟨d0, n0⟩ := hX (.inr (.inr (.inl 0)))
    obtain ⟨h_loc_7169, h_loc_8981⟩ := hX (.inr (.inr (.inl 1)))
    obtain ⟨d2, power_growth_estimate_of_le_pow⟩ := hX (.inr (.inr (.inl 2)))
    cases b
    · simp only [auxiliary_relation_polynomials]
      refine ⟨(totalDegree_sub _ _).trans ?_, (polynomial_size_sub_le_1 _ _).trans ?_⟩
      · have := totalDegree_mul (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        omega
      · have h1 := (nested_polynomial_size_mul_le
          (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)).trans (Nat.mul_le_mul n0 n1)
        omega
    · simp only [auxiliary_relation_polynomials]
      refine ⟨(totalDegree_sub _ _).trans ?_, (polynomial_size_sub_le_1 _ _).trans ?_⟩
      · have := totalDegree_mul
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inl (Sum.inl u)) :
          γ ⊕ parameter_index_type α β μ) a
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inr (Sum.inl 1)) :
          γ ⊕ parameter_index_type α β μ) E
        omega
      · have h1 := (nested_polynomial_size_mul_le
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)).trans
          (Nat.mul_le_mul (polynomial_size_variable_pow_le _ a) (polynomial_size_variable_pow_le _ E))
        omega
  · simp only [auxiliary_relation_polynomials]
    set local_congruence_of_intertwining : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ :=
      rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1)
    have mollify_support_and_fderiv : local_congruence_of_intertwining.totalDegree ≤ κ := by
      refine (totalDegree_rename_le _ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact (h_monic_17 i).le
    have nm : iterated_polynomial_size local_congruence_of_intertwining ≤ 1 := (polynomial_size_rename_le_1 _ _).trans (polynomial_size_monomial_le_1 _ _)
    set x₁ : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, true)))))
    set x₂ : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ := X (.inr (.inr (.inr (.inl b))))
    set x₃ : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ := X (.inr (.inr (.inl 3)))
    set x₄ : MvPolynomial (γ ⊕ parameter_index_type α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, false)))))
    have e1 : x₁.totalDegree = 1 := h_mem_1673 _
    have e2 : x₂.totalDegree = 1 := h_mem_1673 _
    have spe_100 : x₃.totalDegree = 1 := h_mem_1673 _
    have finite_prime_condition_of_max_valuation_diff : x₄.totalDegree = 1 := h_mem_1673 _
    have f1 : iterated_polynomial_size x₁ ≤ 1 := h_loc_22134 _
    have f2 : iterated_polynomial_size x₂ ≤ 1 := h_loc_22134 _
    have map_ring_bifiltration_exp_mul_exp : iterated_polynomial_size x₃ ≤ 1 := h_loc_22134 _
    have lie_bracket_matrix_intertwine : iterated_polynomial_size x₄ ≤ 1 := h_loc_22134 _
    refine ⟨(totalDegree_sub x₁ (x₂ * local_congruence_of_intertwining + x₃ * x₄)).trans ?_,
      (polynomial_size_sub_le_1 x₁ (x₂ * local_congruence_of_intertwining + x₃ * x₄)).trans ?_⟩
    · have := totalDegree_add (x₂ * local_congruence_of_intertwining) (x₃ * x₄)
      have := totalDegree_mul x₂ local_congruence_of_intertwining
      have := totalDegree_mul x₃ x₄
      omega
    · have := nested_polynomial_size_add_le (x₂ * local_congruence_of_intertwining) (x₃ * x₄)
      have h1 := (nested_polynomial_size_mul_le x₂ local_congruence_of_intertwining).trans (Nat.mul_le_mul f2 nm)
      have h2 := (nested_polynomial_size_mul_le x₃ x₄).trans (Nat.mul_le_mul map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine)
      omega

end Relations

abbrev indexed_polynomial_ring (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem card_fixed_degree_le (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem geometric_sum_le_quarter_term (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have h_loc_999 : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have h_loc_24468 : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, h_loc_24468]
        ring

end w_arith.V.EffectiveForm_1.FiniteIndexData.IntegralPolynomialModels
