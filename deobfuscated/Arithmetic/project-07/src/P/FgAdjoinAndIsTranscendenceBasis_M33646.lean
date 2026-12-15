module
public import P.Value_M15303
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
namespace NumberFieldPolynomialSpecialization
open Polynomial w_arith.V.EffectiveForm_1 NumberField Height Real

abbrev bid_100 (d n : ℕ) : Type := (Fin d × Fin (n + 1)) ⊕ (Fin 3 × Fin (n + 1)) ⊕ Fin 3

variable {d n : ℕ}

section Field
variable {k : Type} [Field k]

def exists_cleared_numerator (u : bid_100 d n → k) : k[X][X] :=
  ∑ i : Fin d, monomial i (∑ j : Fin (n + 1), monomial j (u (.inl (i, j))))

def coeff_auxiliary_monomial (u : bid_100 d n → k) (c : Fin 3) : k[X] :=
  ∑ j : Fin (n + 1), monomial j (u (.inr (.inl (c, j))))

private theorem sum_fin_ite_val {R : Type} [AddCommMonoid R] {m : ℕ} (f : Fin m → R) (i : ℕ) :
    ∑ t : Fin m, (if (t : ℕ) = i then f t else 0) = if h : i < m then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h' => hb (Fin.ext h')
    · simp
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun (h' : (t : ℕ) = i) => h (by have := t.isLt; omega)

theorem coeff_auxiliary_monomial_eq (u : bid_100 d n → k) (c : Fin 3) (j : ℕ) :
    (coeff_auxiliary_monomial u c).coeff j = if h : j < n + 1 then u (.inr (.inl (c, ⟨j, h⟩))) else 0 := by
  simp only [coeff_auxiliary_monomial, finsetSum_coeff, coeff_monomial]
  exact sum_fin_ite_val (fun t : Fin (n + 1) => u (.inr (.inl (c, t)))) j

theorem auxiliary_generator_coeff_coeff (u : bid_100 d n → k) (i j : ℕ) : ((exists_cleared_numerator u).coeff i).coeff j =
    if h : i < d then (if h' : j < n + 1 then u (.inl (⟨i, h⟩, ⟨j, h'⟩)) else 0) else 0 := by
  have hi : (exists_cleared_numerator u).coeff i = if h : i < d then
      ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (⟨i, h⟩, j))) else 0 := by
    simp only [exists_cleared_numerator, finsetSum_coeff, coeff_monomial]
    exact sum_fin_ite_val (fun t : Fin d => ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (t, j)))) i
  rw [hi]
  by_cases h : i < d
  · simp only [dite_eq_left h, finsetSum_coeff, coeff_monomial]
    exact sum_fin_ite_val (fun t : Fin (n + 1) => u (.inl (⟨i, h⟩, t))) j
  · simp [dite_eq_right h]

theorem nat_degree_auxiliary_coeff_le (u : bid_100 d n → k) (c : Fin 3) : (coeff_auxiliary_monomial u c).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by rw [coeff_auxiliary_monomial_eq, dite_eq_right (by omega)]

theorem numerator_degree_lt (u : bid_100 d n → k) (hd : 0 < d) : (exists_cleared_numerator u).natDegree < d := by
  have : (exists_cleared_numerator u).natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    ext j
    rw [auxiliary_generator_coeff_coeff, dite_eq_right (by omega)]
    simp
  omega

theorem numerator_coeff_degree_le (u : bid_100 d n → k) (i : ℕ) : ((exists_cleared_numerator u).coeff i).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [auxiliary_generator_coeff_coeff]
    split_ifs <;> first | omega | rfl

theorem eval_auxiliary_coefficient (u : bid_100 d n → k) (c : Fin 3) (v : k) :
    (coeff_auxiliary_monomial u c).eval v = ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * v ^ (j : ℕ) := by
  simp [coeff_auxiliary_monomial, eval_finsetSum]

theorem eval_eval_numerator (u : bid_100 d n → k) (x y : k) : (exists_cleared_numerator u).evalEval x y =
    ∑ i : Fin d, ∑ j : Fin (n + 1), u (.inl (i, j)) * (x ^ (j : ℕ) * y ^ (i : ℕ)) := by
  simp [exists_cleared_numerator, Polynomial.evalEval, eval_finsetSum, mul_assoc]

end Field

section System

abbrev interpolation_variable (x : bid_100 d n) : MvPolynomial (bid_100 d n) ℤ := MvPolynomial.X x

def interpolation_point_polynomial (z : Fin 2 → ℤ) : MvPolynomial (bid_100 d n) ℤ :=
  ∑ i : Fin d, ∑ j : Fin (n + 1), MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * interpolation_variable (.inl (i, j))

def interpolation_coefficient_polynomial_1 (c : Fin 3) (a b : MvPolynomial (bid_100 d n) ℤ) (e : ℕ) : MvPolynomial (bid_100 d n) ℤ :=
  ∑ j : Fin (n + 1), interpolation_variable (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)

def interpolation_parameter_polynomial (t : ℤ) : MvPolynomial (bid_100 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (t ^ (j : ℕ)) * interpolation_variable (.inr (.inl (0, j)))

def rational_shadow_estimate (z : Fin 2 → ℤ) : MvPolynomial (bid_100 d n) ℤ :=
  MvPolynomial.C (z 0) * (interpolation_point_polynomial z - interpolation_variable (.inr (.inr 0)) * interpolation_parameter_polynomial (z 0)) *
    (interpolation_point_polynomial z - interpolation_variable (.inr (.inr 1)) * interpolation_parameter_polynomial (z 0)) *
      interpolation_coefficient_polynomial_1 2 (interpolation_point_polynomial z) (interpolation_parameter_polynomial (z 0)) n - interpolation_coefficient_polynomial_1 1 (interpolation_point_polynomial z) (interpolation_parameter_polynomial (z 0)) (n + 2)

def row_100 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (bid_100 d n) ℤ :=
  interpolation_variable (.inl (i₀, j₀)) * interpolation_variable (.inr (.inl (0, e))) -
    interpolation_variable (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then interpolation_variable (.inr (.inl (0, j₀))) else 0)

def interpolation_polynomial (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (bid_100 d n) ℤ :=
  interpolation_variable (.inr (.inr 2)) * (interpolation_variable (.inr (.inr 0)) - interpolation_variable (.inr (.inr 1))) *
    interpolation_coefficient_polynomial_1 1 (interpolation_variable (.inr (.inr 0))) 1 n * interpolation_coefficient_polynomial_1 1 (interpolation_variable (.inr (.inr 1))) 1 n *
      interpolation_variable (.inr (.inl (0, e))) * row_100 i₀ i₁ j₀ e - 1

def presentation_relation (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    Set (MvPolynomial (bid_100 d n) ℤ) :=
  insert (interpolation_polynomial i₀ i₁ j₀ e) (rational_shadow_estimate '' {z | z ∈ T ∧ z 0 ∉ E})

end System

section Values
variable {k : Type} [Field k] (u : bid_100 d n → k)

theorem eval_homogeneous_auxiliary_sum (c : Fin 3) (a b : MvPolynomial (bid_100 d n) ℤ) (e : ℕ) :
    MvPolynomial.aeval u (interpolation_coefficient_polynomial_1 c a b e) =
      ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * MvPolynomial.aeval u a ^ (j : ℕ) * MvPolynomial.aeval u b ^ (e - j) := by
  simp [interpolation_coefficient_polynomial_1]

theorem homogeneous_sum_eq_scaled_eval (c : Fin 3) {a b : k} (hb : b ≠ 0) {e : ℕ} (he : n ≤ e) :
    ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j) = b ^ e * (coeff_auxiliary_monomial u c).eval (a / b) := by
  rw [eval_auxiliary_coefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  rw [hm, Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

theorem aeval_auxiliary_constant_row (t : ℤ) : MvPolynomial.aeval u (interpolation_parameter_polynomial t) = (coeff_auxiliary_monomial u 0).eval (t : k) := by
  rw [eval_auxiliary_coefficient]
  simp [interpolation_parameter_polynomial, mul_comm]

theorem aeval_auxiliary_point (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (interpolation_point_polynomial z) = (exists_cleared_numerator u).evalEval (z 0 : k) (z 1 : k) := by
  rw [eval_eval_numerator]
  simp [interpolation_point_polynomial, mul_comm]

theorem linear_substitution_eval_1 (z : Fin 2 → ℤ) (hb : (coeff_auxiliary_monomial u 0).eval (z 0 : k) ≠ 0) :
    MvPolynomial.aeval u (rational_shadow_estimate z) = (coeff_auxiliary_monomial u 0).eval (z 0 : k) ^ (n + 2) *
      (z 0 * (value_1 (exists_cleared_numerator u) (coeff_auxiliary_monomial u 0) z - u (.inr (.inr 0))) *
        (value_1 (exists_cleared_numerator u) (coeff_auxiliary_monomial u 0) z - u (.inr (.inr 1))) *
          (coeff_auxiliary_monomial u 2).eval (value_1 (exists_cleared_numerator u) (coeff_auxiliary_monomial u 0) z) -
        (coeff_auxiliary_monomial u 1).eval (value_1 (exists_cleared_numerator u) (coeff_auxiliary_monomial u 0) z)) := by
  simp only [rational_shadow_estimate, map_sub, map_mul, eval_homogeneous_auxiliary_sum, aeval_auxiliary_constant_row, aeval_auxiliary_point,
    MvPolynomial.aeval_X, eq_intCast, map_intCast]
  rw [homogeneous_sum_eq_scaled_eval u 2 hb le_rfl, homogeneous_sum_eq_scaled_eval u 1 hb (by omega)]
  have wed_100 : (exists_cleared_numerator u).evalEval (z 0 : k) (z 1 : k) =
      value_1 (exists_cleared_numerator u) (coeff_auxiliary_monomial u 0) z * (coeff_auxiliary_monomial u 0).eval (z 0 : k) := by
    rw [value_1, div_mul_cancel₀ _ hb]
  rw [show (exists_cleared_numerator u).evalEval (z 0 : k) (z 1 : k) / (coeff_auxiliary_monomial u 0).eval (z 0 : k) =
    value_1 (exists_cleared_numerator u) (coeff_auxiliary_monomial u 0) z from rfl, wed_100]
  ring

theorem coordinate_minor_expansion (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial.aeval u (row_100 i₀ i₁ j₀ e) =
    u (.inl (i₀, j₀)) * u (.inr (.inl (0, e))) -
      u (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then u (.inr (.inl (0, j₀))) else 0) := by
  simp only [row_100, map_sub, map_mul, MvPolynomial.aeval_X]
  split_ifs <;> simp

theorem auxiliary_evaluation_product (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    MvPolynomial.aeval u (interpolation_polynomial i₀ i₁ j₀ e) = u (.inr (.inr 2)) * (u (.inr (.inr 0)) - u (.inr (.inr 1))) *
      (coeff_auxiliary_monomial u 1).eval (u (.inr (.inr 0))) * (coeff_auxiliary_monomial u 1).eval (u (.inr (.inr 1))) *
        u (.inr (.inl (0, e))) * MvPolynomial.aeval u (row_100 i₀ i₁ j₀ e) - 1 := by
  simp only [interpolation_polynomial, map_sub, map_mul, map_one, eval_homogeneous_auxiliary_sum, MvPolynomial.aeval_X]
  rw [homogeneous_sum_eq_scaled_eval u 1 one_ne_zero le_rfl, homogeneous_sum_eq_scaled_eval u 1 one_ne_zero le_rfl]
  simp

end Values

section Data

theorem interpolation_relation_of_coefficients {F : Type} [Field F] [CharZero F] (S : F → Prop) (h_loc_5334 : S 0) {T : Finset (Fin 2 → ℤ)}
    {E : Finset ℤ} (hE : E.card ≤ n) {i₀ i₁ : Fin d} (hi₁ : (i₁ : ℕ) = 0) {j₀ e : Fin (n + 1)}
    (u : bid_100 d n → F) (hS : ∀ x, S (u x)) (hu : polynomial_system_at_point (presentation_relation T E i₀ i₁ j₀ e) u) :
    admissible_lattice_points S d (2 * n) T := by
  classical
  have hinv := hu _ (Set.mem_insert _ _)
  rw [auxiliary_evaluation_product, sub_eq_zero] at hinv
  have eva_108 := one_ne_zero (α := F)
  rw [← hinv] at eva_108
  simp only [mul_ne_zero_iff] at eva_108
  obtain ⟨⟨⟨⟨⟨-, hαβ⟩, hpα⟩, h_loc_7549⟩, hbe⟩, hm⟩ := eva_108
  have hcoeff : ∀ c : Fin 3, ∀ j, S ((coeff_auxiliary_monomial u c).coeff j) := fun c j => by
    rw [coeff_auxiliary_monomial_eq]
    split_ifs
    exacts [hS _, h_loc_5334]
  have hB : coeff_auxiliary_monomial u 0 ≠ 0 := fun h => hbe (by
    have := congrArg (fun q : F[X] => q.coeff e) h
    simp only [coeff_auxiliary_monomial_eq, dite_eq_left e.isLt, coeff_zero] at this
    exact this)
  refine ⟨exists_cleared_numerator u, coeff_auxiliary_monomial u 0, coeff_auxiliary_monomial u 1, coeff_auxiliary_monomial u 2, u (.inr (.inr 0)), u (.inr (.inr 1)),
    E ∪ ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (coeff_auxiliary_monomial u 0).eval (t : F) = 0),
    ⟨numerator_degree_lt u (Nat.zero_lt_of_lt i₀.isLt), fun i => (numerator_coeff_degree_le u i).trans
      (by omega), hB, (nat_degree_auxiliary_coeff_le u 0).trans (by omega), fun i j => ?_, hcoeff 0⟩, ?_, sub_ne_zero.1 hαβ,
    hpα, h_loc_7549, (nat_degree_auxiliary_coeff_le u 1).trans (by omega), (nat_degree_auxiliary_coeff_le u 2).trans (by omega), hS _, hS _,
    fun j => ⟨hcoeff 1 j, hcoeff 2 j⟩, ?_, ?_⟩
  · rw [auxiliary_generator_coeff_coeff]
    split_ifs
    exacts [hS _, h_loc_5334, h_loc_5334]
  · intro c hc
    have key : ∀ (i : Fin d) (j : Fin (n + 1)),
        u (.inl (i, j)) = if (i : ℕ) = 0 then c * u (.inr (.inl (0, j))) else 0 := by
      intro i j
      have h := congrArg (fun A : F[X][X] => (A.coeff i).coeff j) hc
      simp only [auxiliary_generator_coeff_coeff, coeff_C] at h
      rw [dite_eq_left i.isLt, dite_eq_left j.isLt] at h
      rw [h]
      split_ifs <;> simp [coeff_auxiliary_monomial_eq, not_lt.2 (Fin.is_le j)]
    refine hm ?_
    rw [coordinate_minor_expansion, key i₀ j₀, key i₁ e, hi₁]
    split_ifs <;> simp_all
    ring
  · refine (Finset.card_union_le _ _).trans ?_
    have : ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (coeff_auxiliary_monomial u 0).eval (t : F) = 0).card ≤ n := by
      refine (Finset.card_le_card_of_injOn (fun t : ℤ => (t : F)) (t := (coeff_auxiliary_monomial u 0).roots.toFinset) ?_
        (Int.cast_injective.injOn)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (nat_degree_auxiliary_coeff_le u 0)))
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      simp [Multiset.mem_toFinset, mem_roots hB, ht.2]
    omega
  · intro z hz h_loc_8389
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or, not_and] at h_loc_8389
    have hb : (coeff_auxiliary_monomial u 0).eval (z 0 : F) ≠ 0 := h_loc_8389.2 ⟨z, hz, rfl⟩
    refine ⟨hb, ?_⟩
    have h := hu _ (Set.mem_insert_of_mem _ ⟨z, ⟨hz, h_loc_8389.1⟩, rfl⟩)
    rw [linear_substitution_eval_1 u z hb, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_left (pow_ne_zero _ hb))

end Data

section Zero
variable {k : Type} [Field k]

theorem exists_interpolation_data {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {A : k[X][X]} {B p r : k[X]} {α β : k}
    (hA : A.natDegree < d) (h_le_8091 : ∀ i, (A.coeff i).natDegree ≤ n) (hB : B.natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hr : r.natDegree ≤ n) (hαβ : α ≠ β) (hpα : p.eval α ≠ 0) (h_loc_7549 : p.eval β ≠ 0)
    (hT : ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧
      z 0 * (value_1 A B z - α) * (value_1 A B z - β) * r.eval (value_1 A B z) = p.eval (value_1 A B z))
    {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hbe : B.coeff e ≠ 0)
    (hm : (A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0) ≠ 0) :
    ∃ u : bid_100 d n → k, polynomial_system_at_point (presentation_relation T E i₀ i₁ j₀ e) u := by
  have eva_108 : (α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hαβ) hpα) h_loc_7549) hbe) hm
  obtain ⟨w, hw⟩ : ∃ w : k, 1 = w * ((α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0))) :=
    ⟨_, (inv_mul_cancel₀ eva_108).symm⟩
  set u : bid_100 d n → k := Sum.elim (fun x => (A.coeff x.1).coeff x.2)
    (Sum.elim (fun x => (![B, p, r] x.1).coeff x.2) ![α, β, w])
  have exists_mvpolynomial_of_bivariate : ∀ c : Fin 3, coeff_auxiliary_monomial u c = ![B, p, r] c := by
    intro c
    ext j
    rw [coeff_auxiliary_monomial_eq]
    split_ifs with h
    · rfl
    · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
      fin_cases c <;> simp <;> omega
  have hnum : exists_cleared_numerator u = A := by
    ext i j
    rw [auxiliary_generator_coeff_coeff]
    split_ifs with h h'
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt ((h_le_8091 i).trans_lt (by omega))).symm
    · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega)]
      simp
  have h0 : coeff_auxiliary_monomial u 0 = B := exists_mvpolynomial_of_bivariate 0
  have h1 : coeff_auxiliary_monomial u 1 = p := exists_mvpolynomial_of_bivariate 1
  have h2 : coeff_auxiliary_monomial u 2 = r := exists_mvpolynomial_of_bivariate 2
  refine ⟨u, fun f hf => ?_⟩
  rcases hf with rfl | ⟨z, ⟨hz, h_loc_8389⟩, rfl⟩
  · rw [auxiliary_evaluation_product, coordinate_minor_expansion, h1]
    simp only [u, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [sub_eq_zero, hw]
    split_ifs <;> simp <;> ring
  · obtain ⟨hb, hz'⟩ := hT z hz h_loc_8389
    rw [← h0] at hb
    rw [linear_substitution_eval_1 u z hb, hnum, h0, h1, h2]
    simp [u, hz']
end Zero

section CommonModulusApproximation_1
variable {σ : Type}

def AuxiliarySizeBounds (e s : ℕ) (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ e ∧ Bounded_1 s P

theorem AuxiliarySizeBounds.mono {e e' s s' : ℕ} {P : MvPolynomial σ ℤ} (h : AuxiliarySizeBounds e s P) (he : e ≤ e') (hs : s ≤ s') :
    AuxiliarySizeBounds e' s' P :=
  ⟨h.1.trans he, (bombieri_lang_height_conjecture_holds_1 σ σ s s' P 0).1 hs h.2⟩

theorem auxiliary_size_variable (x : σ) : AuxiliarySizeBounds 1 1 (MvPolynomial.X x : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_X x).le, (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 x⟩

theorem auxiliary_size_bounds_zero (e s : ℕ) : AuxiliarySizeBounds e s (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, (bombieri_lang_height_conjecture_holds_1 σ σ s 0 0 0).2.1⟩

theorem auxiliary_size_integer {s : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ s) : AuxiliarySizeBounds 0 s (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_C m).le, (bombieri_lang_height_conjecture_holds_1 σ σ s 0 0 0).2.2.2.1 m h⟩

theorem auxiliary_size_one (e s : ℕ) : AuxiliarySizeBounds e s (1 : MvPolynomial σ ℤ) := by
  simpa using (auxiliary_size_integer (σ := σ) (s := s) (m := 1) (by simp [Nat.one_le_two_pow])).mono (Nat.zero_le e) le_rfl

theorem AuxiliarySizeBounds.fg_adjoin_and_is_transcendence_basis {e s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : AuxiliarySizeBounds e s P) (hQ : AuxiliarySizeBounds e s Q) : AuxiliarySizeBounds e (s + 1) (P - Q) := by
  refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le hP.1 hQ.1), ?_⟩
  rw [sub_eq_add_neg]
  exact (bombieri_lang_height_conjecture_holds_1 σ σ s s P (-Q)).2.2.2.2.2.1 hP.2 ((bombieri_lang_height_conjecture_holds_1 σ σ s s Q 0).2.2.2.2.1 hQ.2)

theorem AuxiliarySizeBounds.mul {e e' s s' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : AuxiliarySizeBounds e s P) (hQ : AuxiliarySizeBounds e' s' Q) :
    AuxiliarySizeBounds (e + e') (s + s') (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (add_le_add hP.1 hQ.1),
    (bombieri_lang_height_conjecture_holds_1 σ σ s s' P Q).2.2.2.2.2.2.1 hP.2 hQ.2⟩

theorem AuxiliarySizeBounds.pow {e s : ℕ} {P : MvPolynomial σ ℤ} (hP : AuxiliarySizeBounds e s P) (m : ℕ) : AuxiliarySizeBounds (m * e) (m * s) (P ^ m) :=
  ⟨(MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1),
    (bombieri_lang_height_conjecture_holds_1 σ σ s 0 P 0).2.2.2.2.2.2.2.1 hP.2 m⟩

theorem auxiliary_size_sum {ι : Type} {e s : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ t, AuxiliarySizeBounds e s (f i)) :
    AuxiliarySizeBounds e (s + t.card) (∑ i ∈ t, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := bombieri_lang_height_conjecture_holds_1 σ ι s 0 0 0
  exact ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1),
    (hsum t f fun i hi => (h i hi).2).1⟩

theorem AuxiliarySizeBounds.sized_of_auxiliary_bounds {e s : ℕ} {P : MvPolynomial σ ℤ} (h : AuxiliarySizeBounds e s P) : Sized_1 e s P := by
  refine ⟨h.1, ?_⟩
  have h2 : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h.2.2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (2 : ℝ) ^ s ≤ exp s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) s
  refine le_trans (le_of_eq ?_) (h2.trans parabolic_lie_automorphism_exp_of_nilpotent_ad)
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

end CommonModulusApproximation_1

section smooth_frame_bounds
variable {L : ℕ}

theorem auxiliary_point_size_bound (hdn : d ≤ n) {z : Fin 2 → ℤ} (hz : ∀ i, (z i).natAbs ≤ 2 ^ L) :
    AuxiliarySizeBounds 1 ((2 * n + 1) * L + 2 * n + 2) (interpolation_point_polynomial (d := d) (n := n) z) := by
  have h_loc_5629 : ∀ (i : Fin d) (j : Fin (n + 1)), AuxiliarySizeBounds 1 (2 * n * L + 1)
      (MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * interpolation_variable (d := d) (n := n) (.inl (i, j))) := by
    intro i j
    refine ((auxiliary_size_integer ?_).mul (auxiliary_size_variable _)).mono (by omega) le_rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
    have hi : (i : ℕ) ≤ n := (Nat.le_of_lt i.isLt).trans hdn
    calc (z 0).natAbs ^ (j : ℕ) * (z 1).natAbs ^ (i : ℕ) ≤ (2 ^ L) ^ (j : ℕ) * (2 ^ L) ^ (i : ℕ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hz 0) _) (Nat.pow_le_pow_left (hz 1) _)
      _ = 2 ^ (L * j + L * i) := by rw [pow_add, pow_mul, pow_mul]
      _ ≤ 2 ^ (2 * n * L) := Nat.pow_le_pow_right (by norm_num) (by
          calc L * j + L * i ≤ L * n + L * n := add_le_add (Nat.mul_le_mul_left _ hj) (Nat.mul_le_mul_left _ hi)
            _ = 2 * n * L := by ring)
  have := auxiliary_size_sum Finset.univ _ fun i (_ : i ∈ Finset.univ) =>
    auxiliary_size_sum Finset.univ _ fun j (_ : j ∈ Finset.univ) => h_loc_5629 i j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem auxiliary_row_size_bound {t : ℤ} (ht : t.natAbs ≤ 2 ^ L) :
    AuxiliarySizeBounds 1 ((2 * n + 1) * L + 2 * n + 2) (interpolation_parameter_polynomial (d := d) (n := n) t) := by
  have h_loc_5629 : ∀ j : Fin (n + 1), AuxiliarySizeBounds 1 (n * L + 1)
      (MvPolynomial.C (t ^ (j : ℕ)) * interpolation_variable (d := d) (n := n) (.inr (.inl (0, j)))) := by
    intro j
    refine ((auxiliary_size_integer ?_).mul (auxiliary_size_variable _)).mono (by omega) le_rfl
    rw [Int.natAbs_pow]
    calc t.natAbs ^ (j : ℕ) ≤ (2 ^ L) ^ (j : ℕ) := Nat.pow_le_pow_left ht _
      _ = 2 ^ (L * j) := by rw [pow_mul]
      _ ≤ 2 ^ (n * L) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.isLt))
  have := auxiliary_size_sum Finset.univ _ fun j (_ : j ∈ Finset.univ) => h_loc_5629 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem auxiliary_size_mul {s e : ℕ} {a b : MvPolynomial (bid_100 d n) ℤ} (ha : AuxiliarySizeBounds 1 s a) (hb : AuxiliarySizeBounds 1 s b)
    (hs : 1 ≤ s) (he : n ≤ e) (c : Fin 3) : AuxiliarySizeBounds (e + 1) ((e + 1) * s + (n + 1)) (interpolation_coefficient_polynomial_1 c a b e) := by
  have h_loc_5629 : ∀ j : Fin (n + 1), AuxiliarySizeBounds (e + 1) ((e + 1) * s)
      (interpolation_variable (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)) := by
    intro j
    have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
    have h1 : 1 + (j : ℕ) * 1 + (e - j) * 1 = e + 1 := by omega
    have h2 : s + (j : ℕ) * s + (e - j) * s = (e + 1) * s := by
      rw [← h1]
      ring
    exact ((((auxiliary_size_variable _).mono le_rfl hs).mul (ha.pow j)).mul (hb.pow (e - j))).mono h1.le h2.le
  have := auxiliary_size_sum Finset.univ _ fun j (_ : j ∈ Finset.univ) => h_loc_5629 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem interpolation_relation_size_bound {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hdn : d ≤ n)
    (hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ L) : ∀ f ∈ presentation_relation T E i₀ i₁ j₀ e,
      AuxiliarySizeBounds ((n + 3) ^ 2) ((2 * n + 8) * ((2 * n + 1) * L + 2 * n + 2) + 2 * n + 4) f := by
  set S := (2 * n + 1) * L + 2 * n + 2 with hS
  have hX : ∀ x : bid_100 d n, AuxiliarySizeBounds 1 S (interpolation_variable x) := fun x => (auxiliary_size_variable x).mono le_rfl (by omega)
  have h1 : AuxiliarySizeBounds 1 S (1 : MvPolynomial (bid_100 d n) ℤ) := auxiliary_size_one 1 S
  rintro f (rfl | ⟨z, ⟨h_loc_16434, -⟩, rfl⟩)
  · have hαβ := (hX (.inr (.inr 0))).fg_adjoin_and_is_transcendence_basis (hX (.inr (.inr 1)))
    have hpα := auxiliary_size_mul (hX (.inr (.inr 0))) h1 (by omega) le_rfl 1
    have h_loc_7549 := auxiliary_size_mul (hX (.inr (.inr 1))) h1 (by omega) le_rfl 1
    have h_loc_23221 : AuxiliarySizeBounds 1 S (if (i₀ : ℕ) = 0 then interpolation_variable (d := d) (n := n) (.inr (.inl (0, j₀))) else 0) := by
      split_ifs
      exacts [hX _, auxiliary_size_bounds_zero 1 S]
    have stable_subspace_of_commuting_span := ((hX (.inl (i₀, j₀))).mul (hX (.inr (.inl (0, e))))).fg_adjoin_and_is_transcendence_basis ((hX (.inl (i₁, e))).mul h_loc_23221)
    have height_bound_prod := (((((hX (.inr (.inr 2))).mul hαβ).mul hpα).mul h_loc_7549).mul (hX (.inr (.inl (0, e))))).mul stable_subspace_of_commuting_span
    exact (height_bound_prod.mono (by nlinarith) (by nlinarith)).fg_adjoin_and_is_transcendence_basis (auxiliary_size_one _ _)
  · have hA := auxiliary_point_size_bound (d := d) hdn (hz z h_loc_16434)
    have hB := auxiliary_row_size_bound (d := d) (n := n) (hz z h_loc_16434 0)
    have hC : AuxiliarySizeBounds 1 S (MvPolynomial.C (z 0) : MvPolynomial (bid_100 d n) ℤ) :=
      (auxiliary_size_integer ((hz z h_loc_16434 0).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))).mono (by omega) le_rfl
    have hD : ∀ x, AuxiliarySizeBounds 2 (S + S + 1) (interpolation_point_polynomial (d := d) (n := n) z - interpolation_variable x * interpolation_parameter_polynomial (z 0)) :=
      fun x => (hA.mono (by omega) (by omega)).fg_adjoin_and_is_transcendence_basis ((hX x).mul hB)
    have h2 := auxiliary_size_mul hA hB (by omega) le_rfl 2
    have h3 := auxiliary_size_mul hA hB (by omega) (by omega : n ≤ n + 2) 1
    have height_bound_prod := ((hC.mul (hD (.inr (.inr 0)))).mul (hD (.inr (.inr 1)))).mul h2
    exact (height_bound_prod.mono (by nlinarith) (by nlinarith)).fg_adjoin_and_is_transcendence_basis (h3.mono (by nlinarith) (by nlinarith))

end smooth_frame_bounds

section Bounds

theorem nat_abs_le_pow_two_of_exp_bound {J : ℝ} {m : ℤ} (h : |(m : ℝ)| ≤ exp J) : m.natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := by
  have h1 : exp J ≤ exp (⌈J⌉₊ : ℝ) := exp_le_exp.2 (Nat.le_ceil J)
  have h2 : exp (⌈J⌉₊ : ℝ) ≤ (2 : ℝ) ^ (2 * ⌈J⌉₊) := by
    rw [← mul_one (⌈J⌉₊ : ℝ), Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le (by norm_num; linarith [Real.exp_one_lt_d9]) _
  have : ((m.natAbs : ℕ) : ℝ) ≤ ((2 ^ (2 * ⌈J⌉₊) : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    linarith
  exact_mod_cast this

def combined_degree_bound_4 (n : ℕ) : ℕ := (2 * n + 8) * (6 * n + 4) + 2 * n + 5

theorem local_value_bound {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G ((n + 3) ^ 2) * (2 * combined_degree_bound_4 n) ≤ G' n := by
  have g1 : n + 3 ≤ G^[3] n := hG.1.add_le_iterate_succ_of_le_iterate_2 3 n
  have g2 : (n + 3) ^ 2 ≤ G^[4] n := by
    rw [sq]
    exact hG.1.mat_101 g1 g1
  have lift_compatibility_of_intertwining : G ((n + 3) ^ 2) ≤ G^[5] n := hG.1.apply_le_iterate_succ g2
  have level_subgroup_of_matrix_and_polynomial : n + 12 ≤ G^[12] n := hG.1.add_le_iterate_succ_of_le_iterate_2 12 n
  have polynomial_bound_of_joint_filtration : (n + 12) * (n + 12) ≤ G^[13] n := hG.1.mat_101 level_subgroup_of_matrix_and_polynomial level_subgroup_of_matrix_and_polynomial
  have determinant_bounds_of_local_subgroups : (n + 12) * (n + 12) * (n + 12) ≤ G^[14] n := hG.1.mat_101 polynomial_bound_of_joint_filtration (hG.1.up level_subgroup_of_matrix_and_polynomial (by norm_num))
  have continuous_polynomial_of_lie_reduction : 2 * combined_degree_bound_4 n ≤ G^[14] n := le_trans (by unfold combined_degree_bound_4; nlinarith) determinant_bounds_of_local_subgroups
  have matrix_bound_of_auxiliary_estimates : G ((n + 3) ^ 2) * (2 * combined_degree_bound_4 n) ≤ G^[15] n := hG.1.mat_101 (hG.1.up lift_compatibility_of_intertwining (by norm_num)) continuous_polynomial_of_lie_reduction
  exact hG.le matrix_bound_of_auxiliary_estimates (by norm_num)

theorem auxiliary_index_card_le (n K : ℕ) (hK : 1 ≤ K) :
    1 + ((2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) + 2 * n + 4) ≤ combined_degree_bound_4 n * K := by
  unfold combined_degree_bound_4
  have h1 : (2 * n + 1) * (2 * K) + 2 * n + 2 ≤ (6 * n + 4) * K := by nlinarith
  have h2 : (2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) ≤ (2 * n + 8) * ((6 * n + 4) * K) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

end Bounds

end NumberFieldPolynomialSpecialization

open Polynomial w_arith.V.EffectiveForm_1 NumberField Height Real NumberFieldPolynomialSpecialization in
theorem lift_polynomial_bound : ∀ (G G' : ℕ → ℕ) (hG : Lift G G') (zero : bombieri_lang_growth_condition G), binary_lattice_criterion G' admissible_lattice_points := by
  intro G G' hG zero d n J T hdn blo_104 hT hD
  obtain ⟨A, B, p, r, α, β, E, ⟨valuation_test_element, h_le_8091, hB0, h_le_952, -, -⟩, h_loc_13737, hαβ, hpα, h_loc_7549, hp, hr, -, -, -, hE, h_ne_zero_976⟩ := hD
  have hd : 0 < d := by omega
  have hbe : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hB0
  obtain ⟨i, j, hij⟩ : ∃ i j, (A.coeff i).coeff j ≠
      ((C (C ((A.coeff 0).coeff B.natDegree / B.coeff B.natDegree) * B)).coeff i).coeff j := by
    by_contra! h
    exact h_loc_13737 _ (Polynomial.ext fun i => Polynomial.ext fun j => h i j)
  have hi : i < d := by
    by_contra hi
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega), coeff_C, ite_eq_right (by omega)]
  have hj : j < n + 1 := by
    by_contra hj
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (p := A.coeff i) (n := j) ((h_le_8091 i).trans_lt (by omega)), coeff_C]
    split_ifs
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (h_le_952.trans_lt (by omega)), mul_zero]
    · rfl
  have hm : (A.coeff i).coeff j * B.coeff B.natDegree -
      (A.coeff 0).coeff B.natDegree * (if i = 0 then B.coeff j else 0) ≠ 0 := by
    intro h0
    refine hij ?_
    rw [coeff_C]
    split_ifs at h0 ⊢ with mul_vec_mem_kernel
    · rw [coeff_C_mul]
      field_simp
      linear_combination h0
    · rw [mul_zero, sub_zero, mul_eq_zero] at h0
      rw [coeff_zero]
      exact h0.resolve_right hbe
  obtain ⟨u, hu⟩ := exists_interpolation_data (E := E) (i₀ := ⟨i, hi⟩) (i₁ := ⟨0, hd⟩) (j₀ := ⟨j, hj⟩)
    (e := ⟨B.natDegree, by omega⟩) valuation_test_element h_le_8091 h_le_952 hp hr hαβ hpα h_loc_7549 h_ne_zero_976 hbe hm
  have hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := fun z hz i => nat_abs_le_pow_two_of_exp_bound (hT z hz i)
  have hcard : Fintype.card (bid_100 d n) ≤ (n + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨F, _, _, v, h_loc_18716, wed_100, h_loc_19600⟩ := zero ((n + 3) ^ 2) _ (bid_100 d n) _ hcard (Nat.cast_nonneg _)
    (fun f hf => (interpolation_relation_size_bound hdn hz f hf).sized_of_auxiliary_bounds) ⟨u, hu⟩
  have hK : 1 ≤ ⌈J⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp; linarith)
  have h_loc_11169 : (⌈J⌉₊ : ℝ) ≤ 2 * J := by linarith [Nat.ceil_lt_add_one (show 0 ≤ J by linarith)]
  have hN := local_value_bound hG n
  have key : (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
      G' n * J := by
    have h1 : (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
        combined_degree_bound_4 n * (2 * J) := by
      have := auxiliary_index_card_le n ⌈J⌉₊ hK
      have h' : ((1 + ((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4) : ℕ) : ℝ) ≤
          ((combined_degree_bound_4 n * ⌈J⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      nlinarith [(Nat.cast_nonneg (combined_degree_bound_4 n) : (0 : ℝ) ≤ _)]
    have hN' : (G ((n + 3) ^ 2) : ℝ) * (2 * combined_degree_bound_4 n) ≤ G' n := by exact_mod_cast hN
    calc (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ))
        ≤ G ((n + 3) ^ 2) * (combined_degree_bound_4 n * (2 * J)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = G ((n + 3) ^ 2) * (2 * combined_degree_bound_4 n) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hN' (by linarith)
  have h_le_7775 : G ((n + 3) ^ 2) ≤ G' n :=
    le_trans (Nat.le_mul_of_pos_right _ (by unfold combined_degree_bound_4; omega)) hN
  refine ⟨F, _, _, ⟨h_loc_18716.1.trans h_le_7775, h_loc_18716.2.trans key⟩,
    interpolation_relation_of_coefficients _ ?_ (by omega) rfl v (fun x => (h_loc_19600 x).trans key) wed_100⟩
  simp only [logHeight₁_zero]
  positivity

end Corollaries_1.PolynomialAdjoin
