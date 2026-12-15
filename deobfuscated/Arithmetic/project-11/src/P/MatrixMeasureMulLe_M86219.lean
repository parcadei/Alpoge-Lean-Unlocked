import P.MapEvalNestedMvPolynomial_M31305
import P.IntegerInvariantNonneg_M95934
import P.Bounded_M51105
import P.IntegerWeightMulLe_M93981

namespace ExplicitBounds_1.ArithmeticPolynomials.IntegralPolynomialModels

open w_arith w_arith.V
open MvPolynomial w_arith.V.is_adapted_family w_arith.V.is_adapted_family.ArithmeticSpecialization_2

section h_arg_12637

variable {G : ℕ → ℕ}

theorem lt_prime_power_window_2 (hG : EffectiveForm_1.Num_100 G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem maj_100 (hG : EffectiveForm_1.Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (lt_prime_power_window_2 hG b).le) h b

theorem le_iterate_of_growth (hG : EffectiveForm_1.Num_100 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (lt_prime_power_window_2 hG _))

theorem le_iterate_of_le_of_le (hG : EffectiveForm_1.Num_100 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (maj_100 hG h b)

theorem iterate_bounds_add_mul_pow (hG : EffectiveForm_1.Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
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

theorem lev_100 (hG : EffectiveForm_1.Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (iterate_bounds_add_mul_pow hG (le_iterate_of_le_of_le hG hx (le_max_left i j))
    (le_iterate_of_le_of_le hG hy (le_max_right i j))).1

theorem mat_101 (hG : EffectiveForm_1.Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (iterate_bounds_add_mul_pow hG (le_iterate_of_le_of_le hG hx (le_max_left i j))
    (le_iterate_of_le_of_le hG hy (le_max_right i j))).2.1

theorem pow_le_span_bounded_monomials (hG : EffectiveForm_1.Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (iterate_bounds_add_mul_pow hG (le_iterate_of_le_of_le hG hx (le_max_left i j))
    (le_iterate_of_le_of_le hG hy (le_max_right i j))).2.2

theorem factorial_mul_exp_pow_le (hG : EffectiveForm_1.Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (iterate_bounds_add_mul_pow hG hx hx).2.2

theorem apply_le_iterate_succ (hG : EffectiveForm_1.Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem iterate_le_jump_2 (hG : EffectiveForm_1.Num_100 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ EffectiveForm_1.jump_1 G b :=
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

section CommonModulusApproximation_1

variable {ν : Type*}

private theorem polynomial_mul_bounds {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ iterated_polynomial_size P ≤ m) (hQ : Q.totalDegree ≤ e ∧ iterated_polynomial_size Q ≤ n) :
    (P * Q).totalDegree ≤ d + e ∧ iterated_polynomial_size (P * Q) ≤ m * n :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (nested_polynomial_size_mul_le P Q).trans (Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem total_degree_and_size_add_le {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ iterated_polynomial_size P ≤ m) (hQ : Q.totalDegree ≤ e ∧ iterated_polynomial_size Q ≤ n) :
    (P + Q).totalDegree ≤ max d e ∧ iterated_polynomial_size (P + Q) ≤ m + n :=
  ⟨(totalDegree_add P Q).trans (max_le_max hP.1 hQ.1),
    (nested_polynomial_size_add_le P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem degree_size_sub {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ iterated_polynomial_size P ≤ m) (hQ : Q.totalDegree ≤ e ∧ iterated_polynomial_size Q ≤ n) :
    (P - Q).totalDegree ≤ max d e ∧ iterated_polynomial_size (P - Q) ≤ m + n :=
  ⟨(totalDegree_sub P Q).trans (max_le_max hP.1 hQ.1),
    (polynomial_size_sub_le_1 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem degree_size_variable_pow (i : ν) (m : ℕ) :
    (X i ^ m : MvPolynomial ν ℤ).totalDegree ≤ m ∧ iterated_polynomial_size (X i ^ m : MvPolynomial ν ℤ) ≤ 1 :=
  ⟨(totalDegree_X_pow i m).le, polynomial_size_variable_pow_le i m⟩

private theorem variable_degree_and_size_le_one (i : ν) :
    (X i : MvPolynomial ν ℤ).totalDegree ≤ 1 ∧ iterated_polynomial_size (X i : MvPolynomial ν ℤ) ≤ 1 := by
  simpa using degree_size_variable_pow i 1

private theorem degree_size_rename {P : MvPolynomial σ ℤ} {d m : ℕ} (f : σ → ν)
    (hP : P.totalDegree ≤ d ∧ iterated_polynomial_size P ≤ m) :
    (rename f P).totalDegree ≤ d ∧ iterated_polynomial_size (rename f P) ≤ m :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (polynomial_size_rename_le_1 f P).trans hP.2⟩

end CommonModulusApproximation_1

end Norms

section Relations

variable {γ α β σ μ : Type}

private theorem bounded_of_degree_size {ν : Type} {P : MvPolynomial ν ℤ} {d m g : ℕ}
    (hP : P.totalDegree ≤ d ∧ iterated_polynomial_size P ≤ m) (hd : d ≤ g) (hm : m ≤ 2 ^ g) : EffectiveForm_1.Bounded_1 g P :=
  ⟨hP.1.trans hd, hP.2.trans hm⟩

theorem bounded_rational_substitution_1 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (h_mem_2379 : a + E ≤ g)
    (hκ : κ ≤ g) (h_monic_17 : ∀ i, (mon i).degree = κ) (hden : EffectiveForm_1.Bounded_1 g den)
    (hnum : ∀ l, EffectiveForm_1.Bounded_1 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    EffectiveForm_1.Bounded_1 (g + 1) (auxiliary_relation_polynomials den num e u a E mon q) := by
  have h2 : 2 ≤ 2 ^ g := Nat.le_self_pow (by omega) 2
  have ten_101 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hmo (i : μ) : (monomial (mon i) (1 : ℤ)).totalDegree ≤ κ ∧
      iterated_polynomial_size (monomial (mon i) (1 : ℤ)) ≤ 1 :=
    ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (h_monic_17 i).le, polynomial_size_monomial_le_1 _ _⟩
  rcases q with l | b | ⟨b, i⟩
  · exact bounded_of_degree_size (degree_size_sub (polynomial_mul_bounds (degree_size_rename _ hden) (variable_degree_and_size_le_one _))
      (degree_size_rename _ (hnum l))) (by omega) (by omega)
  · cases b
    · exact bounded_of_degree_size (degree_size_sub (variable_degree_and_size_le_one _) (polynomial_mul_bounds (variable_degree_and_size_le_one _)
        (degree_size_rename _ hden))) (by omega) (by omega)
    · exact bounded_of_degree_size (degree_size_sub (variable_degree_and_size_le_one _) (polynomial_mul_bounds (degree_size_variable_pow _ a)
        (degree_size_variable_pow _ E))) (by omega) (by omega)
  · exact bounded_of_degree_size (degree_size_sub (variable_degree_and_size_le_one _) (total_degree_and_size_add_le
      (polynomial_mul_bounds (variable_degree_and_size_le_one _) (degree_size_rename _ (hmo i))) (polynomial_mul_bounds (variable_degree_and_size_le_one _) (variable_degree_and_size_le_one _))))
      (by omega) (by omega)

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

section Balancing

open _root_.NumberField Module

theorem exists_bounded_principal_multiple (witt_variable_renaming_of_polynomial_bounds : height_bound_with_error.is_adapted_family.ideal_element_log_approximation) {F : Type} [Field F]
    [NumberField F] (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ ζ : 𝓞 F, ζ ≠ 0 ∧
      translated_modular_norm.lie_hom_of_commutator (ζ * D) ≤ translated_modular_norm.lie_hom_of_commutator D + 2 * finrank ℚ F * translated_modular_norm.number_field_log_bound F ∧
      finrank ℚ F * (translated_modular_norm.lie_hom_of_commutator D - 2 * finrank ℚ F * translated_modular_norm.number_field_log_bound F) ≤
        w_arith.derivation_finset_prod (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with h_arg_11332
  have h_loc_2456 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [h_arg_11332, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => translated_modular_norm.lie_hom_of_commutator D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤
      ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456,
      ← height_bound_with_error.is_adapted_family.log_norm_eq_sum_infinite_places D hD]
    have := height_bound_with_error.is_adapted_family.norm_height_le_finrank_mul D
    linarith
  obtain ⟨ζ, -, prime_measure_eq_1, hζ⟩ := witt_variable_renaming_of_polynomial_bounds F ⊤ top_ne_bot t hsum
  have h_le_8600 : 1 ≤ translated_modular_norm.number_field_log_bound F := one_le_field_log_bound F
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast prime_measure_eq_1
  have exh_100 : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) =
      Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F,
      translated_modular_norm.lie_hom_of_commutator D - 2 * d * translated_modular_norm.number_field_log_bound F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ translated_modular_norm.lie_hom_of_commutator D + 2 * d * translated_modular_norm.number_field_log_bound F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [exh_100]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have h_loc_18781 : ζ * D ≠ 0 := mul_ne_zero prime_measure_eq_1 hD
  refine ⟨ζ, prime_measure_eq_1, ?_, ?_⟩
  · have hL : 0 ≤ translated_modular_norm.lie_hom_of_commutator D + 2 * d * translated_modular_norm.number_field_log_bound F := by
      have := modular_norm_nonneg D
      positivity
    refine (height_bound_with_error.is_adapted_family.log_bound_iff _ hL).mpr fun w => ?_
    have h_loc_4895 : ((ζ * D : 𝓞 F) : F) ≠ 0 := by exact_mod_cast h_loc_18781
    rw [← Real.exp_log (InfinitePlace.pos_iff.mpr h_loc_4895)]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [height_bound_with_error.is_adapted_family.log_norm_eq_sum_infinite_places _ h_loc_18781]
    calc d * (translated_modular_norm.lie_hom_of_commutator D - 2 * d * translated_modular_norm.number_field_log_bound F) =
          ∑ w : InfinitePlace F,
            (w.mult : ℝ) * (translated_modular_norm.lie_hom_of_commutator D - 2 * d * translated_modular_norm.number_field_log_bound F) := by
          rw [← Finset.sum_mul, h_loc_2456]
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem exists_nat_log_in_unit_interval (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

end Balancing

end ExplicitBounds_1.ArithmeticPolynomials.IntegralPolynomialModels
