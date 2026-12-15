module
public import P.AuxiliaryRelationPolynomial_M00268
public import P.FgAdjoinAndIsTranscendenceBasis_M15478

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial number_field_polynomial_2

section FiltrationBreakpoints

def growth_bound (u : ℕ) : ℕ := (u + 2) ^ (2 * u + 2)

def iterated_growth_bound_2 (M k : ℕ) : ℕ := growth_bound^[k] M

private theorem pow_le_growth_bound {u e : ℕ} (he : e ≤ 2 * u + 2) : (u + 2) ^ e ≤ growth_bound u :=
  Nat.pow_le_pow_right (by omega) he

private theorem le_growth_bound_1 (u : ℕ) : u ≤ growth_bound u :=
  le_trans (by rw [pow_one]; omega) (pow_le_growth_bound (u := u) (e := 1) (by omega))

private theorem degree_bound_zero (M : ℕ) : iterated_growth_bound_2 M 0 = M := rfl

private theorem polynomial_iterate_succ (M k : ℕ) : iterated_growth_bound_2 M (k + 1) = growth_bound (iterated_growth_bound_2 M k) :=
  Function.iterate_succ_apply' growth_bound k M

private theorem polynomial_degree_bound_mono_1 (M : ℕ) {k k' : ℕ} (h : k ≤ k') : iterated_growth_bound_2 M k ≤ iterated_growth_bound_2 M k' :=
  (monotone_nat_of_le_succ fun j => by rw [polynomial_iterate_succ]; exact le_growth_bound_1 _) h

private theorem le_polynomial_degree_bound_1 (M k : ℕ) : M ≤ iterated_growth_bound_2 M k :=
  polynomial_degree_bound_mono_1 M (Nat.zero_le k)

private theorem add_le_growth_bound {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s + t ≤ growth_bound u :=
  le_trans (by nlinarith) (pow_le_growth_bound (u := u) (e := 2) (by omega))

private theorem succ_mul_succ_le_growth {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    (s + 1) * (t + 1) ≤ growth_bound u :=
  le_trans (by nlinarith [Nat.mul_le_mul hs ht]) (pow_le_growth_bound (u := u) (e := 2) (by omega))

private theorem mul_le_growth_bound {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s * t ≤ growth_bound u :=
  le_trans (by nlinarith) (succ_mul_succ_le_growth hs ht)

private theorem pow_le_growth_bound_1 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s ^ t ≤ growth_bound u :=
  (Nat.pow_le_pow_left (by omega) t).trans (pow_le_growth_bound (by omega))

private theorem mul_pow_le_growth {s t r u : ℕ} (hs : s ≤ u) (ht : t ≤ u) (hr : r ≤ u) :
    s * (t + 1) ^ r ≤ growth_bound u :=
  calc s * (t + 1) ^ r ≤ (u + 2) * (u + 2) ^ u :=
        Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega) hr))
    _ = (u + 2) ^ (u + 1) := by ring
    _ ≤ growth_bound u := pow_le_growth_bound (by omega)

private theorem factorial_mul_pow_le_growth_bound {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    t.factorial * s ^ t ≤ growth_bound u :=
  calc t.factorial * s ^ t ≤ (u + 2) ^ u * (u + 2) ^ u :=
        Nat.mul_le_mul ((Nat.factorial_le_pow t).trans ((Nat.pow_le_pow_left (by omega) t).trans
          (Nat.pow_le_pow_right (by omega) ht)))
          ((Nat.pow_le_pow_left (by omega) t).trans (Nat.pow_le_pow_right (by omega) ht))
    _ = (u + 2) ^ (2 * u) := by ring
    _ ≤ growth_bound u := pow_le_growth_bound (by omega)

private theorem growth_bound_primrec : Primrec growth_bound := by
  have ten_101 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (ten_101.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 2))).of_eq fun u => rfl

private theorem iterate_growth_bound_primrec (k : ℕ) : Primrec (growth_bound^[k]) := by
  induction k with
  | zero => rw [Function.iterate_zero]; exact Primrec.id
  | succ k ih => rw [Function.iterate_succ']; exact growth_bound_primrec.comp ih

end FiltrationBreakpoints

section h_arg_2693

variable {σ : Type*} {M k : ℕ}

private def has_polynomial_bounds (M k : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  bounded_mv_polynomial (iterated_growth_bound_2 M k) (iterated_growth_bound_2 M k) p

private def nested_polynomial_common_bound (M k : ℕ) (P : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  bounded_polynomial_over_mv_polynomials (iterated_growth_bound_2 M k) (iterated_growth_bound_2 M k) P

private theorem has_polynomial_bounds.mono {p : MvPolynomial σ ℤ} (h : has_polynomial_bounds M k p) {k' : ℕ} (hk : k ≤ k') :
    has_polynomial_bounds M k' p :=
  bounded_mv_polynomial.mono h (polynomial_degree_bound_mono_1 M hk) (polynomial_degree_bound_mono_1 M hk)

private theorem nested_polynomial_common_bound.mono {P : Polynomial (MvPolynomial σ ℤ)} (h : nested_polynomial_common_bound M k P) {k' : ℕ}
    (hk : k ≤ k') : nested_polynomial_common_bound M k' P :=
  bounded_polynomial_over_mv_polynomials.mono h (polynomial_degree_bound_mono_1 M hk) (polynomial_degree_bound_mono_1 M hk)

private theorem has_polynomial_bounds.X (hM : 2 ≤ M) (i : σ) : has_polynomial_bounds M 0 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (bounded_mv_polynomial.X i).mono (by rw [degree_bound_zero]; omega) (by rw [degree_bound_zero]; omega)

private theorem has_polynomial_bounds.tendsto_of_flat_valuation_transfer (hM : 2 ≤ M) : has_polynomial_bounds M k (1 : MvPolynomial σ ℤ) :=
  (bounded_mv_polynomial.tendsto_of_flat_valuation_transfer _).mono le_rfl ((by omega : 1 ≤ M).trans (le_polynomial_degree_bound_1 M k))

private theorem has_polynomial_bounds.add {p q : MvPolynomial σ ℤ} (hp : has_polynomial_bounds M k p) (hq : has_polynomial_bounds M k q) :
    has_polynomial_bounds M (k + 1) (p + q) := by
  unfold has_polynomial_bounds at *; rw [polynomial_iterate_succ]
  exact (hp.add hq).mono (max_le (le_growth_bound_1 _) (le_growth_bound_1 _)) (add_le_growth_bound le_rfl le_rfl)

private theorem has_polynomial_bounds.fg_adjoin_and_is_transcendence_basis {p q : MvPolynomial σ ℤ} (hp : has_polynomial_bounds M k p) (hq : has_polynomial_bounds M k q) :
    has_polynomial_bounds M (k + 1) (p - q) := by
  unfold has_polynomial_bounds at *; rw [polynomial_iterate_succ]
  exact (hp.fg_adjoin_and_is_transcendence_basis hq).mono (max_le (le_growth_bound_1 _) (le_growth_bound_1 _)) (add_le_growth_bound le_rfl le_rfl)

private theorem has_polynomial_bounds.mul {p q : MvPolynomial σ ℤ} (hp : has_polynomial_bounds M k p) (hq : has_polynomial_bounds M k q) :
    has_polynomial_bounds M (k + 1) (p * q) := by
  unfold has_polynomial_bounds at *; rw [polynomial_iterate_succ]
  exact (hp.mul hq).mono (add_le_growth_bound le_rfl le_rfl) (mul_le_growth_bound le_rfl le_rfl)

private theorem has_polynomial_bounds.pow {p : MvPolynomial σ ℤ} (hp : has_polynomial_bounds M k p) {n : ℕ}
    (hn : n ≤ iterated_growth_bound_2 M k) : has_polynomial_bounds M (k + 1) (p ^ n) := by
  unfold has_polynomial_bounds at *; rw [polynomial_iterate_succ]
  exact (hp.pow n).mono (mul_le_growth_bound hn le_rfl) (pow_le_growth_bound_1 le_rfl hn)

private theorem has_polynomial_bounds.witt_filtration_finset_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hs : s.card ≤ iterated_growth_bound_2 M k) (h : ∀ i ∈ s, has_polynomial_bounds M k (f i)) :
    has_polynomial_bounds M (k + 1) (∏ i ∈ s, f i) := by
  unfold has_polynomial_bounds at *; rw [polynomial_iterate_succ]
  exact (bounded_mv_polynomial.witt_filtration_finset_prod s f h).mono (mul_le_growth_bound hs le_rfl) (pow_le_growth_bound_1 le_rfl hs)

private theorem has_polynomial_bounds.det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (MvPolynomial σ ℤ))
    (hn : Fintype.card n ≤ iterated_growth_bound_2 M k) (h : ∀ i j, has_polynomial_bounds M k (A i j)) :
    has_polynomial_bounds M (k + 1) A.det := by
  unfold has_polynomial_bounds at *; rw [polynomial_iterate_succ]
  exact (bounded_mv_polynomial.det A h).mono (mul_le_growth_bound hn le_rfl)
    (factorial_mul_pow_le_growth_bound le_rfl hn)

private theorem has_polynomial_bounds.polynomial_condition_succ {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι)
    {E : MvPolynomial ι ℤ} (h : has_polynomial_bounds M k E) : has_polynomial_bounds M (k + 1) (polynomial_condition_succ T n E) := by
  unfold has_polynomial_bounds at *; rw [polynomial_iterate_succ]
  exact (h.polynomial_condition_succ T n).mono (by rw [two_mul]; exact add_le_growth_bound le_rfl le_rfl) (le_growth_bound_1 _)

private theorem has_polynomial_bounds.polynomial_bound_succ_1 {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι) {K : ℕ}
    {E : MvPolynomial ι ℤ} (h : has_polynomial_bounds M k E) (hK : K ≤ iterated_growth_bound_2 M k) :
    has_polynomial_bounds M (k + 1) (polynomial_bound_succ_1 T n K E) := by
  unfold has_polynomial_bounds at *; rw [polynomial_iterate_succ]
  exact (h.polynomial_bound_succ_1 T n K).mono (add_le_growth_bound le_rfl hK) (le_growth_bound_1 _)

private theorem nested_polynomial_common_bound.coeff {P : Polynomial (MvPolynomial σ ℤ)} (h : nested_polynomial_common_bound M k P) (n : ℕ) :
    has_polynomial_bounds M k (P.coeff n) :=
  bounded_polynomial_over_mv_polynomials.coeff h n

private theorem nested_polynomial_common_bound.C {p : MvPolynomial σ ℤ} (h : has_polynomial_bounds M k p) : nested_polynomial_common_bound M k (Polynomial.C p) :=
  bounded_polynomial_over_mv_polynomials.C h

private theorem nested_polynomial_common_bound.X (hM : 2 ≤ M) : nested_polynomial_common_bound M k (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) :=
  bounded_polynomial_over_mv_polynomials.X.mono ((by omega : 1 ≤ M).trans (le_polynomial_degree_bound_1 M k))
    ((by omega : 1 ≤ M).trans (le_polynomial_degree_bound_1 M k))

private theorem nested_polynomial_common_bound.polynomial_size_x_pow (hM : 2 ≤ M) {n : ℕ} (hn : n ≤ iterated_growth_bound_2 M k) :
    nested_polynomial_common_bound M k (Polynomial.X ^ n : Polynomial (MvPolynomial σ ℤ)) :=
  (bounded_polynomial_over_mv_polynomials.X.pow n).mono (by rw [mul_one]; exact hn)
    (by rw [one_pow]; exact (by omega : 1 ≤ M).trans (le_polynomial_degree_bound_1 M k))

private theorem nested_polynomial_common_bound.add {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : nested_polynomial_common_bound M k P)
    (hQ : nested_polynomial_common_bound M k Q) : nested_polynomial_common_bound M (k + 1) (P + Q) := by
  unfold nested_polynomial_common_bound at *; rw [polynomial_iterate_succ]
  exact (hP.add hQ).mono (max_le (le_growth_bound_1 _) (le_growth_bound_1 _)) (add_le_growth_bound le_rfl le_rfl)

private theorem nested_polynomial_common_bound.fg_adjoin_and_is_transcendence_basis {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : nested_polynomial_common_bound M k P)
    (hQ : nested_polynomial_common_bound M k Q) : nested_polynomial_common_bound M (k + 1) (P - Q) := by
  unfold nested_polynomial_common_bound at *; rw [polynomial_iterate_succ]
  exact (hP.fg_adjoin_and_is_transcendence_basis hQ).mono (max_le (le_growth_bound_1 _) (le_growth_bound_1 _)) (add_le_growth_bound le_rfl le_rfl)

private theorem nested_polynomial_common_bound.mul {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : nested_polynomial_common_bound M k P)
    (hQ : nested_polynomial_common_bound M k Q) : nested_polynomial_common_bound M (k + 1) (P * Q) := by
  unfold nested_polynomial_common_bound at *; rw [polynomial_iterate_succ]
  exact (hP.mul hQ).mono (add_le_growth_bound le_rfl le_rfl) (mul_le_growth_bound le_rfl le_rfl)

private theorem nested_polynomial_common_bound.pow {P : Polynomial (MvPolynomial σ ℤ)} (hP : nested_polynomial_common_bound M k P) {n : ℕ}
    (hn : n ≤ iterated_growth_bound_2 M k) : nested_polynomial_common_bound M (k + 1) (P ^ n) := by
  unfold nested_polynomial_common_bound at *; rw [polynomial_iterate_succ]
  exact (hP.pow n).mono (mul_le_growth_bound hn le_rfl) (pow_le_growth_bound_1 le_rfl hn)

private theorem nested_polynomial_common_bound.pol_100 {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (hs : s.card ≤ iterated_growth_bound_2 M k) (h : ∀ i ∈ s, nested_polynomial_common_bound M k (f i)) :
    nested_polynomial_common_bound M (k + 1) (∑ i ∈ s, f i) := by
  unfold nested_polynomial_common_bound at *; rw [polynomial_iterate_succ]
  exact (bounded_polynomial_over_mv_polynomials.pol_100 s f h).mono (le_growth_bound_1 _) (mul_le_growth_bound hs le_rfl)

private theorem nested_polynomial_common_bound.derivative_coeff_bound {P : Polynomial (MvPolynomial σ ℤ)} (hP : nested_polynomial_common_bound M k P) :
    nested_polynomial_common_bound M (k + 1) (Polynomial.derivative P) := by
  unfold nested_polynomial_common_bound at *; rw [polynomial_iterate_succ]
  exact hP.derivative_coeff_bound.mono (le_growth_bound_1 _) (mul_le_growth_bound le_rfl le_rfl)

private theorem nested_polynomial_common_bound.comp {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : nested_polynomial_common_bound M k P)
    (hQ : nested_polynomial_common_bound M k Q) : nested_polynomial_common_bound M (k + 1) (P.comp Q) := by
  unfold nested_polynomial_common_bound at *; rw [polynomial_iterate_succ]
  exact (hP.comp hQ).mono (le_trans (by nlinarith) (succ_mul_succ_le_growth le_rfl le_rfl))
    (mul_pow_le_growth le_rfl le_rfl le_rfl)

private theorem nested_polynomial_common_bound.submodule_limit_model_mod_by_monic {P c : Polynomial (MvPolynomial σ ℤ)} (hc : c.Monic)
    (hcs : nested_polynomial_common_bound M k c) (hP : nested_polynomial_common_bound M k P) : nested_polynomial_common_bound M (k + 1) (P %ₘ c) := by
  unfold nested_polynomial_common_bound at *; rw [polynomial_iterate_succ]
  exact (bounded_polynomial_over_mv_polynomials.submodule_limit_model_mod_by_monic hc hcs hP).mono (succ_mul_succ_le_growth le_rfl le_rfl)
    (mul_pow_le_growth le_rfl le_rfl le_rfl)

private theorem nested_polynomial_common_bound.aeval {τ : Type*} [Finite τ] {G : MvPolynomial τ ℤ}
    {x : τ → Polynomial (MvPolynomial σ ℤ)} (hG : has_polynomial_bounds M k G) (hx : ∀ v, nested_polynomial_common_bound M k (x v)) :
    nested_polynomial_common_bound M (k + 1) (MvPolynomial.aeval x G) := by
  have := Fintype.ofFinite τ
  unfold nested_polynomial_common_bound has_polynomial_bounds at *; rw [polynomial_iterate_succ]
  exact (bounded_polynomial_over_mv_polynomials.aeval G x hx).mono (mul_le_growth_bound hG.1 le_rfl)
    (mul_pow_le_growth hG.2 le_rfl hG.1)

private theorem has_polynomial_bounds.absolute_value_extension_estimate {p : MvPolynomial σ ℤ} (h : has_polynomial_bounds M k p) :
    p.totalDegree ≤ iterated_growth_bound_2 M k ∧ ∀ m, |p.coeff m| ≤ (iterated_growth_bound_2 M k : ℤ) :=
  ⟨h.1, fun m => bounded_mv_polynomial.minpoly_coeff_le_exp h m⟩

end h_arg_2693

section Elements

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem polynomial_size_of_coefficients {σ : Type*} {n : ℕ} (hn : n ≤ M)
    (v : Fin n → MvPolynomial σ ℤ) (wed_100 : ∀ i, has_polynomial_bounds M 0 (v i)) :
    nested_polynomial_common_bound M 1 (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) := by
  refine nested_polynomial_common_bound.pol_100 _ _ (by rw [Finset.card_univ, Fintype.card_fin, degree_bound_zero]; exact hn)
    fun i _ => ?_
  exact (bounded_polynomial_over_mv_polynomials.bounded_const_mul_x_pow (wed_100 i) i).mono
    (max_le le_rfl (by rw [degree_bound_zero]; have := i.2; omega)) le_rfl

private theorem polynomial_size_variables (hM : 2 ≤ M) (hd' : d' ≤ M) (f : Fin d' → number_field_polynomial_2 𝒞 d₀ d') :
    nested_polynomial_common_bound M 1 (polynomial_of_vector_1 fun k => (X (f k) : indexed_int_mv_polynomial 𝒞 d₀ d')) :=
  polynomial_size_of_coefficients hd' _ fun _ => has_polynomial_bounds.X hM _

private theorem auxiliary_polynomial_size (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (c : Bool) :
    nested_polynomial_common_bound M 2 (bool_indexed_auxiliary_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((nested_polynomial_common_bound.polynomial_size_x_pow hM (by rw [degree_bound_zero]; exact hd₀)).mono (by norm_num)).add
    (polynomial_size_of_coefficients hd₀ _ fun _ => has_polynomial_bounds.X hM _)

private theorem branch_polynomial_size (hM : 2 ≤ M) (hd' : d' ≤ M) (c : Bool) :
    nested_polynomial_common_bound M 2 (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((nested_polynomial_common_bound.polynomial_size_x_pow hM (by rw [degree_bound_zero]; exact hd')).mono (by norm_num)).add
    (polynomial_size_of_coefficients hd' _ fun _ => has_polynomial_bounds.X hM _)

private theorem polynomial_branch_spec (c : Bool) : (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem substituted_polynomial_size (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (f : Fin d₀ → number_field_polynomial_2 𝒞 d₀ d') :
    nested_polynomial_common_bound M 4 (extension_coordinate_polynomial c fun k => (X (f k) : indexed_int_mv_polynomial 𝒞 d₀ d')) := by
  refine nested_polynomial_common_bound.pol_100 _ _ ?_ fun k _ => ?_
  · rw [Finset.card_univ, Fintype.card_fin]; exact hd₀.trans (le_polynomial_degree_bound_1 M 3)
  · exact ((nested_polynomial_common_bound.C (has_polynomial_bounds.X hM _)).mono (by norm_num)).mul
      ((polynomial_size_variables hM hd' _).pow ((le_of_lt k.2).trans (hd₀.trans (le_polynomial_degree_bound_1 M 1))))

private theorem frame_coordinate_size_bound (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (v : 𝒞.θ ⊕ 𝒞.η) : nested_polynomial_common_bound M 4 (frame_rank_coordinates (d₀ := d₀) (d' := d') c v) := by
  rcases v with a | j
  · exact substituted_polynomial_size hM hd₀ hd' c _
  · exact (polynomial_size_variables hM hd' _).mono (by norm_num)

private theorem coefficient_vector_bound (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')} (hh : nested_polynomial_common_bound M k h) (i : Fin d') :
    has_polynomial_bounds M (k + 1) (polynomial_coefficient_vector c h i) :=
  (nested_polynomial_common_bound.submodule_limit_model_mod_by_monic (polynomial_branch_spec c) ((branch_polynomial_size hM hd' c).mono hk) hh).coeff i

private theorem transform_polynomial_bounds_1 {k : ℕ} {E : indexed_int_mv_polynomial 𝒞 d₀ d'} (hE : has_polynomial_bounds M k E) :
    has_polynomial_bounds M (k + 3) (transform_polynomial E) :=
  ((hE.polynomial_condition_succ _ _).polynomial_condition_succ _ _).polynomial_condition_succ _ _

private theorem polynomial_bounds_weighted_branch_coeff (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')} (hh : nested_polynomial_common_bound M k h) :
    has_polynomial_bounds M (k + 3) (weighted_coeff (branch_polynomial c) d' h) := by
  refine has_polynomial_bounds.det _ ?_ fun i j => ?_
  · rw [Fintype.card_fin]; exact hd'.trans (le_polynomial_degree_bound_1 M _)
  · exact (nested_polynomial_common_bound.submodule_limit_model_mod_by_monic (polynomial_branch_spec c) ((branch_polynomial_size hM hd' c).mono (by omega))
      ((nested_polynomial_common_bound.polynomial_size_x_pow hM ((le_of_lt j.2).trans (hd'.trans (le_polynomial_degree_bound_1 M k)))).mul hh)).coeff i

private theorem polynomial_bounds_of_degree_and_coeff {τ : Type*} [Fintype τ] {N : ℕ} (hM : 2 ≤ M) (hN : N ≤ M)
    (hτ : Fintype.card τ ≤ 2 * M) {p : MvPolynomial τ ℤ} (hD : p.totalDegree ≤ N)
    (hB : ∀ m, |p.coeff m| ≤ (N : ℤ)) : has_polynomial_bounds M 3 p := by
  have h := bounded_mv_polynomial.bounded_polynomial_of_coeff_bound hD hB
  have h1 : N + 1 ≤ iterated_growth_bound_2 M 1 := by
    rw [polynomial_iterate_succ, degree_bound_zero]; exact add_le_growth_bound hN (by omega)
  have h2 : Fintype.card τ ≤ iterated_growth_bound_2 M 1 := by
    rw [polynomial_iterate_succ, degree_bound_zero, two_mul] at *
    exact hτ.trans (add_le_growth_bound le_rfl le_rfl)
  have h3 : (N + 1) ^ Fintype.card τ ≤ iterated_growth_bound_2 M 2 := by
    rw [polynomial_iterate_succ]; exact pow_le_growth_bound_1 h1 h2
  have h4 : N ≤ iterated_growth_bound_2 M 2 := hN.trans (le_polynomial_degree_bound_1 M 2)
  refine h.mono (hN.trans (le_polynomial_degree_bound_1 M 3)) ?_
  rw [polynomial_iterate_succ]; exact mul_le_growth_bound h3 h4

end Elements

section arithmetic_system_condition

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem cone_relation_polynomial_bounds (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g : ℕ}
    (hg : g ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) {exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (h_mem_1227 : ∀ G ∈ exists_finite_bihomogeneous_relations, has_polynomial_bounds M 4 G) (hW : ∀ f, has_polynomial_bounds M 4 (𝒞.W f)) (c : Bool)
    (i : bihomogeneous_relations 𝒞 d' exists_finite_bihomogeneous_relations) :
    has_polynomial_bounds M 10 (branch_coefficient_system (d₀ := d₀) exists_finite_bihomogeneous_relations g c i) := by
  rcases i with k | ⟨G, k⟩ | k
  · exact (coefficient_vector_bound hM hd' (by norm_num) c
      ((auxiliary_polynomial_size hM hd₀ c).comp ((polynomial_size_variables hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (coefficient_vector_bound hM hd' (by norm_num) c
      (nested_polynomial_common_bound.aeval (h_mem_1227 G.1 G.2) (frame_coordinate_size_bound hM hd₀ hd' c)) k).mono (by norm_num)
  · refine coefficient_vector_bound hM hd' (by norm_num) c (nested_polynomial_common_bound.fg_adjoin_and_is_transcendence_basis ?_ ?_) k
    · refine nested_polynomial_common_bound.pol_100 _ _ ?_ fun f _ => ?_
      · rw [Finset.card_univ]; exact hΦ.trans (le_polynomial_degree_bound_1 M 7)
      · exact ((polynomial_size_variables hM hd' _).mono (by norm_num)).mul
          ((nested_polynomial_common_bound.aeval (hW f) (frame_coordinate_size_bound hM hd₀ hd' c)).pow (hg.trans (le_polynomial_degree_bound_1 M 5)))
    · exact ((polynomial_size_variables hM hd' _).pow (hg.trans (le_polynomial_degree_bound_1 M 1))).mono (by norm_num)

private theorem cone_index_polynomial_bounds (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hwt : ∀ v, 𝒞.weighted_norm_mul_le v ≤ M) (i : coefficient_index 𝒞 d') :
    has_polynomial_bounds M 8 (indexed_coefficient_vector (d₀ := d₀) i) := by
  rcases i with k | k | ⟨v, k⟩
  · exact (coefficient_vector_bound hM hd' (by norm_num) true
      ((branch_polynomial_size hM hd' false).comp ((polynomial_size_variables hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (coefficient_vector_bound hM hd' (by norm_num) true
      (((polynomial_size_variables hM hd' _).comp (polynomial_size_variables hM hd' _)).fg_adjoin_and_is_transcendence_basis
        ((nested_polynomial_common_bound.X hM).mono le_rfl)) k).mono (by norm_num)
  · refine coefficient_vector_bound hM hd' (by norm_num) true (nested_polynomial_common_bound.fg_adjoin_and_is_transcendence_basis ?_ ?_) k
    · exact ((frame_coordinate_size_bound hM hd₀ hd' false v).comp
        ((polynomial_size_variables hM hd' _).mono (by norm_num))).mono (by norm_num)
    · exact ((substituted_polynomial_size hM hd₀ hd' true _).pow
        ((hwt v).trans (le_polynomial_degree_bound_1 M 4))).mul
        ((frame_coordinate_size_bound hM hd₀ hd' true v).mono (by norm_num))

private theorem polynomial_bounds_choice (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g a : ℕ}
    (hga : g * a ≤ iterated_growth_bound_2 M 5) (c : Bool) :
    has_polynomial_bounds M 9 (indexed_number_field_extension (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c) :=
  polynomial_bounds_weighted_branch_coeff hM hd' (by norm_num) c
    (((((auxiliary_polynomial_size hM hd₀ c).derivative_coeff_bound).comp ((polynomial_size_variables hM hd' _).mono (by norm_num))).mul
      ((polynomial_size_variables hM hd' _).mono (by norm_num))).pow hga)

private theorem presentation_polynomial_bounds (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) :
    has_polynomial_bounds M 7 (coefficient_field_extension (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) :=
  polynomial_bounds_weighted_branch_coeff hM hd' (by norm_num) true (substituted_polynomial_size hM hd₀ hd' true _)

private theorem polynomial_bounds_combine {k : ℕ} {E E' : indexed_int_mv_polynomial 𝒞 d₀ d'} (hE : has_polynomial_bounds M k E)
    (hle_121 : has_polynomial_bounds M k E') : has_polynomial_bounds M (k + 3) (extension_compositum E E') := by
  have hK : ∀ (T : number_field_polynomial_2 𝒞 d₀ d' → Prop) [DecidablePred T] j, k ≤ j →
      max (degree_in_variables T E) (degree_in_variables T E') ≤ iterated_growth_bound_2 M j := fun T _ j hj =>
    max_le ((degree_in_variables_le_total_degree T E).trans (hE.1.trans (polynomial_degree_bound_mono_1 M hj)))
      ((degree_in_variables_le_total_degree T E').trans (hle_121.1.trans (polynomial_degree_bound_mono_1 M hj)))
  exact ((hE.polynomial_bound_succ_1 _ _ (hK _ k le_rfl)).polynomial_bound_succ_1 _ _ (hK _ (k + 1) (by omega))).polynomial_bound_succ_1 _ _
    (hK _ (k + 2) (by omega))

private theorem degree_index_weight_formula (𝒞 : Cone) (g e a : ℕ) :
    (degree_index_weight (𝒞 := 𝒞) g e a).toNat ≤ a * e + 1 ∧
      (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat ≤ a * g * 𝒞.k₁ := by
  unfold degree_index_weight
  have h1 : (0 : ℤ) ≤ a * g * 𝒞.k₁ := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  constructor <;> (rw [Int.toNat_le]; push_cast; nlinarith)

private theorem coordinate_polynomial_bounds (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g e a a' : ℕ}
    (hg : g ≤ M) (he : e ≤ M) (ha : a ≤ M) (ha' : a' ≤ M) (hk₁ : 𝒞.k₁ ≤ M) (i : Fin 3) :
    has_polynomial_bounds M 16 (coordinate_minor_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) := by
  have hga : g * a ≤ iterated_growth_bound_2 M 5 := by
    refine le_trans ?_ (polynomial_degree_bound_mono_1 M (by norm_num : 1 ≤ 5))
    rw [polynomial_iterate_succ, degree_bound_zero]; exact mul_le_growth_bound hg ha
  have h2 : iterated_growth_bound_2 M 1 ≤ iterated_growth_bound_2 M 7 := polynomial_degree_bound_mono_1 M (by norm_num)
  have h_le_4758 : a * g ≤ iterated_growth_bound_2 M 1 := by
    rw [polynomial_iterate_succ, degree_bound_zero]; exact mul_le_growth_bound ha hg
  have hw := degree_index_weight_formula 𝒞 g e a
  have hneg : (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat ≤ iterated_growth_bound_2 M 7 := by
    refine hw.2.trans (le_trans ?_ (polynomial_degree_bound_mono_1 M (by norm_num : 2 ≤ 7)))
    rw [polynomial_iterate_succ]; exact mul_le_growth_bound h_le_4758 (hk₁.trans (le_polynomial_degree_bound_1 M 1))
  have hpos : (degree_index_weight (𝒞 := 𝒞) g e a).toNat ≤ iterated_growth_bound_2 M 7 := by
    refine hw.1.trans (le_trans ?_ (polynomial_degree_bound_mono_1 M (by norm_num : 2 ≤ 7)))
    have : a * e ≤ iterated_growth_bound_2 M 1 := by
      rw [polynomial_iterate_succ, degree_bound_zero]; exact mul_le_growth_bound ha he
    rw [polynomial_iterate_succ]; exact add_le_growth_bound this ((by omega : 1 ≤ M).trans (le_polynomial_degree_bound_1 M 1))
  have hnum : has_polynomial_bounds M 11 (extension_coefficient (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((has_polynomial_bounds.X hM _).pow (by rw [degree_bound_zero]; exact ha')).mono (by norm_num)).mul
      (polynomial_bounds_choice hM hd₀ hd' hga true)).mul
      (((presentation_polynomial_bounds hM hd₀ hd').pow hneg).mono (by norm_num))
  have hden : has_polynomial_bounds M 11 (auxiliary_field_extension (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((has_polynomial_bounds.X hM _).pow (by rw [degree_bound_zero]; exact ha')).mono (by norm_num)).mul
      (polynomial_bounds_choice hM hd₀ hd' hga false)).mul
      (((presentation_polynomial_bounds hM hd₀ hd').pow hpos).mono (by norm_num))
  fin_cases i
  · exact (((has_polynomial_bounds.X hM _).mono (k' := 14) (by norm_num)).mul (polynomial_bounds_combine hden hnum)).fg_adjoin_and_is_transcendence_basis
      (((has_polynomial_bounds.X hM _).mono (k' := 14) (by norm_num)).mul (polynomial_bounds_combine hnum hden))
  · exact (((has_polynomial_bounds.X hM _).mono (k' := 1) (by norm_num)).fg_adjoin_and_is_transcendence_basis
      ((has_polynomial_bounds.X hM _).mul (has_polynomial_bounds.X hM _))).mono (by norm_num)
  · exact ((((has_polynomial_bounds.X hM _).mul (has_polynomial_bounds.X hM _)).add ((has_polynomial_bounds.X hM _).mul (has_polynomial_bounds.X hM _))).fg_adjoin_and_is_transcendence_basis
      (has_polynomial_bounds.tendsto_of_flat_valuation_transfer hM)).mono (by norm_num)

private theorem theta_polynomial_bounds (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hΔ : has_polynomial_bounds M 4 (𝒞.Δ α)) :
    has_polynomial_bounds M 17 (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
  have hX : has_polynomial_bounds M 2 (X (den true) * X (den false) * X auxiliary_number_field_polynomial : indexed_int_mv_polynomial 𝒞 d₀ d') :=
    ((has_polynomial_bounds.X hM _).mul (has_polynomial_bounds.X hM _)).mul ((has_polynomial_bounds.X hM _).mono (by norm_num))
  have height_bound_prod : has_polynomial_bounds M 13 (∏ c : Bool,
      transform_polynomial (weighted_coeff (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        (Polynomial.derivative (branch_polynomial c))) *
      transform_polynomial (weighted_coeff (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        ((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).comp (branch_polynomial_1 c))) *
      transform_polynomial (weighted_coeff (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d' (binary_choice_poly c))) := by
    refine has_polynomial_bounds.witt_filtration_finset_prod _ _ ?_ fun c _ => ?_
    · rw [Finset.card_univ, Fintype.card_bool]; exact (by omega : 2 ≤ M).trans (le_polynomial_degree_bound_1 M 12)
    · exact (((transform_polynomial_bounds_1 (polynomial_bounds_weighted_branch_coeff hM hd' (by norm_num) c
          (branch_polynomial_size hM hd' c).derivative_coeff_bound)).mono (by norm_num)).mul
        (transform_polynomial_bounds_1 (polynomial_bounds_weighted_branch_coeff hM hd' (by norm_num) c
          ((auxiliary_polynomial_size hM hd₀ c).derivative_coeff_bound.comp
            ((polynomial_size_variables hM hd' _).mono (k' := 3) (by norm_num)))))).mul
        ((transform_polynomial_bounds_1 (polynomial_bounds_weighted_branch_coeff hM hd' (by norm_num) c
          ((polynomial_size_variables hM hd' _).mono (k' := 2) (by norm_num)))).mono (by norm_num))
  exact ((((hX.mono (by norm_num)).mul height_bound_prod).mul
    ((transform_polynomial_bounds_1 (polynomial_bounds_weighted_branch_coeff hM hd' (by norm_num) true
      (frame_coordinate_size_bound hM hd₀ hd' true (Sum.inl a₀)))).mono (by norm_num))).mul
    ((transform_polynomial_bounds_1 (polynomial_bounds_weighted_branch_coeff hM hd' (by norm_num) true
      (nested_polynomial_common_bound.aeval hΔ (frame_coordinate_size_bound hM hd₀ hd' true)))).mono (by norm_num))).mul
    ((transform_polynomial_bounds_1 (presentation_polynomial_bounds hM hd₀ hd')).mono (by norm_num))

end arithmetic_system_condition

section Final

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem degree_bound_ge_sixteen (hM : 2 ≤ M) : 16 ≤ iterated_growth_bound_2 M 1 := by
  rw [polynomial_iterate_succ, degree_bound_zero]
  calc 16 ≤ (M + 2) ^ 2 := by nlinarith
    _ ≤ growth_bound M := pow_le_growth_bound   (by omega)

private theorem le_degree_bound_of_le_mul_sq (hM : 2 ≤ M) {x : ℕ} (hx : x ≤ 16 * (M * M)) :
    x ≤ iterated_growth_bound_2 M 2 := by
  refine hx.trans ?_
  rw [polynomial_iterate_succ]
  exact mul_le_growth_bound (degree_bound_ge_sixteen hM)
    (by rw [polynomial_iterate_succ, degree_bound_zero]; exact mul_le_growth_bound le_rfl le_rfl)

private theorem cone_index_card_le (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) :
    Fintype.card (number_field_polynomial_2 𝒞 d₀ d') ≤ iterated_growth_bound_2 M 2 := by
  refine le_degree_bound_of_le_mul_sq hM ?_
  simp only [number_field_polynomial_2, intermediate_field_data_3, number_field_extension_data_2, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_unit, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul hθ hd₀, Nat.mul_le_mul hη hd', Nat.mul_le_mul hΦ hd']

private theorem relation_index_card_le (hM : 2 ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M)
    {exists_finite_bihomogeneous_relations : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)} (mem_bot_of_is_algebraic : exists_finite_bihomogeneous_relations.card ≤ M) :
    Fintype.card (relation_family_1 𝒞 d' exists_finite_bihomogeneous_relations) ≤ iterated_growth_bound_2 M 2 := by
  refine le_degree_bound_of_le_mul_sq hM ?_
  simp only [relation_family_1, bihomogeneous_relations, coefficient_index, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  nlinarith [Nat.mul_le_mul mem_bot_of_is_algebraic hd', Nat.mul_le_mul hθ hd', Nat.mul_le_mul hη hd']

def polynomial_pair_degree_bound (N a a' : ℕ) : ℕ := iterated_growth_bound_2 (N + a + a' + 2) 20

private theorem polynomial_bound_computable_1 :
    Computable (fun x : ℕ × ℕ × ℕ => polynomial_pair_degree_bound x.1 x.2.1 x.2.2) :=
  ((iterate_growth_bound_primrec 20).comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))).to_comp

theorem polynomial_model_condition_1 : theta_parameter_polynomial_bounds polynomial_pair_degree_bound := by
  intro 𝒞 N d₀ d' g e a a' a₀ α exists_finite_bihomogeneous_relations mem_bot_of_is_algebraic h_mem_1227 hθ hη hΦ hk₁ hwt hW h_le_6787 h_loc_1830 hd₀ hd' hg he
  set M := N + a + a' + 2 with h_arg_5284
  have hM : 2 ≤ M := by omega
  have hN : N ≤ M := by omega
  have hτ : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * M := by rw [Fintype.card_sum]; omega
  have h_mem_345 : ∀ G ∈ exists_finite_bihomogeneous_relations, has_polynomial_bounds M 4 G := fun G hG =>
    (polynomial_bounds_of_degree_and_coeff hM hN hτ (h_mem_1227 G hG).1 (h_mem_1227 G hG).2).mono (by norm_num)
  have hW' : ∀ f, has_polynomial_bounds M 4 (𝒞.W f) := fun f =>
    (polynomial_bounds_of_degree_and_coeff hM hN hτ (hW f).1 (hW f).2).mono (by norm_num)
  have hΔ : has_polynomial_bounds M 4 (𝒞.Δ α) := (polynomial_bounds_of_degree_and_coeff hM hN hτ h_le_6787 h_loc_1830).mono (by norm_num)
  have h_le_1062 : ∀ v, 𝒞.weighted_norm_mul_le v ≤ M := by
    intro v; rcases v with _ | y
    · change 1 ≤ M; omega
    · exact (hwt y).trans hN
  have hU := (theta_polynomial_bounds (d₀ := d₀) (d' := d') hM (hd₀.trans hN) (hd'.trans hN) a₀ α hΔ).mono
    (k' := 20) (by norm_num)
  refine ⟨⟨(cone_index_card_le hM (hd₀.trans hN) (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
    (hΦ.trans hN)).trans (polynomial_degree_bound_mono_1 M (by norm_num)),
    (relation_index_card_le hM (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
      (mem_bot_of_is_algebraic.trans hN)).trans (polynomial_degree_bound_mono_1 M (by norm_num)), fun j => ?_⟩,
    hU.absolute_value_extension_estimate.1, hU.absolute_value_extension_estimate.2⟩
  rcases j with ⟨c, i⟩ | i | i
  · exact ((transform_polynomial_bounds_1 (cone_relation_polynomial_bounds hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN)
      (hΦ.trans hN) h_mem_345 hW' c i)).mono (by norm_num)).absolute_value_extension_estimate
  · exact ((transform_polynomial_bounds_1 (cone_index_polynomial_bounds hM (hd₀.trans hN) (hd'.trans hN) h_le_1062 i)).mono
      (by norm_num)).absolute_value_extension_estimate
  · exact ((coordinate_polynomial_bounds hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN) (he.trans hN)
      (by omega) (by omega) (hk₁.trans hN) i).mono (by norm_num)).absolute_value_extension_estimate

end Final

theorem computable_coefficient_bound_2 : exists_computable_ternary_function :=
  ⟨polynomial_pair_degree_bound, polynomial_bound_computable_1, polynomial_model_condition_1⟩

end w_arith.AbelianHeights_1
