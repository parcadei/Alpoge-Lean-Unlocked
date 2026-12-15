module
public import P.PolynomialDegreeBound_M39842
import P.ResidueCongrMul_M48751

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)

private def shift_option_exponent {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) : Option σ →₀ ℕ :=
  m.update none (N - m none)

private def transform_distinguished_variable {σ : Type} (N : ℕ) (P : MvPolynomial (Option σ) ℤ) :
    MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial (shift_option_exponent N m) (P.coeff m)

private theorem complement_exponent_none {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    shift_option_exponent N m none = N - m none := by
  classical
  simp [shift_option_exponent, Finsupp.update_apply]

private theorem reverse_exponent_injective {σ : Type} {N : ℕ} {m m' : Option σ →₀ ℕ}
    (hm : m none ≤ N) (hm' : m' none ≤ N) (h : shift_option_exponent N m = shift_option_exponent N m') :
    m = m' := by
  classical
  ext o
  cases o with
  | none =>
    have := congrArg (· none) h
    simp only [complement_exponent_none] at this
    omega
  | some i =>
    have := congrArg (· (some i)) h
    simpa [shift_option_exponent, Finsupp.update_apply] using this

private theorem sum_reverse_exponent_le {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    ((shift_option_exponent N m).sum fun _ e => e) ≤ N + m.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [complement_exponent_none]
  simp only [shift_option_exponent, Finsupp.some_update_none]
  omega

private theorem reverse_monomial_eval {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0)
    (y : σ → K) (m : Option σ →₀ ℕ) (hm : m none ≤ N) :
    ((shift_option_exponent N m).prod fun o e => o.elim f⁻¹ y ^ e) * f ^ N =
      m.prod fun o e => o.elim f y ^ e := by
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [complement_exponent_none]
  simp only [shift_option_exponent, Finsupp.some_update_none, Option.elim]
  obtain ⟨k, rfl⟩ : ∃ k, N = m none + k := ⟨N - m none, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

private theorem aeval_reverse_mul_pow {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0) (y : σ → K)
    (P : MvPolynomial (Option σ) ℤ) (hP : P.totalDegree ≤ N) :
    aeval (fun o : Option σ => o.elim f⁻¹ y) (transform_distinguished_variable N P) * f ^ N =
      aeval (fun o : Option σ => o.elim f y) P := by
  conv_rhs => rw [P.as_sum]
  rw [transform_distinguished_variable, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, mul_assoc,
    reverse_monomial_eval f hf y m ((w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.support_coord_le_total_degree P hm none).trans hP)]

private theorem coeff_reverse_exponent {σ : Type} {N : ℕ} (P : MvPolynomial (Option σ) ℤ)
    (hP : P.totalDegree ≤ N) {m : Option σ →₀ ℕ} (hm : m ∈ P.support) :
    (transform_distinguished_variable N P).coeff (shift_option_exponent N m) = P.coeff m := by
  classical
  have hN : ∀ m' ∈ P.support, m' none ≤ N := fun m' hm' =>
    (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.support_coord_le_total_degree P hm' none).trans hP
  rw [transform_distinguished_variable, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' hm' eva_108
    rw [coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h fun h => eva_108 (reverse_exponent_injective (hN m' hm') (hN m hm) h)]
  · intro h; exact absurd hm h

private theorem reverse_ne_zero {σ : Type} {N : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : P.totalDegree ≤ N) (h0 : P ≠ 0) : transform_distinguished_variable N P ≠ 0 := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
  intro h
  have := coeff_reverse_exponent P hP hm
  rw [h] at this
  exact mem_support_iff.mp hm (by simpa using this.symm)

private theorem twice_size_le_size_succ (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h2 := two_le_twice_floor_exp_add_one L
  have : size (L + 1) = size L * size L := by
    rw [size, size, pow_succ, pow_mul, sq]
  rw [this]
  exact Nat.mul_le_mul_right _ h2

private theorem projective_condition_reverse {σ : Type} {X L : ℕ} (hX : 1 ≤ X) {P : MvPolynomial (Option σ) ℤ}
    (hP : projective_point_field_condition X (size L) P) : projective_point_field_condition X (size (L + 1)) (transform_distinguished_variable (size L) P) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((sum_reverse_exponent_le _ m).trans ?_)
    have := (le_totalDegree hm).trans hP.1
    have := twice_size_le_size_succ L
    omega
  · refine (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_sum_le_2 _ _).trans ?_
    simp only [w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_monomial_le]
    exact hP.2.trans (Nat.pow_le_pow_right hX (polynomial_size_bounds_mono_2 (Nat.le_succ L)))

theorem equivariant_domain_map_inv_of_nonvanishing : degree_bound_polynomial_elimination_condition := by
  intro F _ 𝒢 X L f hX hf com_102
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  by_cases h0 : f = 0
  · subst h0
    rw [inv_zero]
    refine ⟨𝒢.z.A.zero_mem, MvPolynomial.X none, X_ne_zero _,
      projective_point_field_condition_mono_1 hX le_rfl (Nat.one_le_iff_ne_zero.mpr (size_pos_1 _).ne') (projective_condition_variable hX none), ?_⟩
    simp
  · refine ⟨𝒢.isLocal f hA (com_102 h0), transform_distinguished_variable (size L) P, reverse_ne_zero hPs.1 hP0,
      projective_condition_reverse hX hPs, ?_⟩
    have := aeval_reverse_mul_pow f h0 𝒢.T P hPs.1
    rw [hPe] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h0)

end w_arith.V.number_field_polynomial_2
