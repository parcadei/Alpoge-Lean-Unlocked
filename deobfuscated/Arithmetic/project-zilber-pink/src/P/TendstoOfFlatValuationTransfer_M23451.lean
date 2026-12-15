import P.ExistsBoundedAnnihilatorOfAeval_M37478

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open Matrix Finset finite_scale_index MvPowerSeries

structure BoundedSumFiltration {A : Type} [CommRing A] (m : ℕ) (P : ℕ → A → Prop) : Prop where
  up : ∀ {i j a}, P i a → i ≤ j → P j a
  sum : ∀ {ι : Type} {j} (s : Finset ι) {f : ι → A}, s.card ≤ m → (∀ i ∈ s, P j (f i)) → P (j + 1) (∑ i ∈ s, f i)
  add : ∀ {j a b}, P j a → P j b → P (j + 1) (a + b)
  mul : ∀ {j a b}, P j a → P j b → P (j + 2) (a * b)
  neg : ∀ {j a}, P j a → P j (-a)
  int : ∀ j {z : ℤ}, |z| ≤ m + 1 → P j z
namespace BoundedSumFiltration
variable {A σ : Type} [CommRing A] {m j n R : ℕ} {P : ℕ → A → Prop} (F : BoundedSumFiltration m P)
include F
theorem linear_differential_operator_identity (j) (h : n ≤ m + 1) : P j n := Int.cast_natCast (R := A) n ▸ F.int j (by rw [Nat.abs_cast]; omega)
theorem exists_bounded_local_ideal_expansion : P j 0 := Nat.cast_zero (R := A) ▸ F.linear_differential_operator_identity j (by omega)
theorem tendsto_of_flat_valuation_transfer : P j 1 := Nat.cast_one (R := A) ▸ F.linear_differential_operator_identity j (by omega)
theorem one' (a b : Fin n) : P j ((1 : transform_compatible n A) a b) := by
  rw [one_apply]; split_ifs
  exacts [F.tendsto_of_flat_valuation_transfer, F.exists_bounded_local_ideal_expansion]
theorem compare_compatible_matrix_images {x : σ → A} (h : ∀ i, P j (x i)) (μ : σ →₀ ℕ) : ∀ y k, j ≤ k → P k y → P (k + 2 * μ.degree) (y * μ.prod fun i e => x i ^ e) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν a b =>
    intro y k l u
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _, ← mul_assoc, map_add, mul_add, ← add_assoc]
    exact b _ _ (by omega) (a y k l u)
  | single i e =>
    intro y k l u
    rw [Finsupp.prod_single_index (h := fun i e => x i ^ e) (pow_zero _), Finsupp.degree_single]
    induction e with
    | zero => simpa
    | succ e ih => exact pow_succ (x i) e ▸ mul_assoc y _ _ ▸ F.mul ih (F.up (h i) (l.trans (Nat.le_add_right _ _)))
theorem ev [Fintype σ] {S : Type} [CommRing S] (f : S →+* A) {x : σ → A} {p : MvPolynomial σ S} (d : p.totalDegree ≤ R)
    (c : (R + 1) ^ Fintype.card σ ≤ m) (u : ∀ μ, P j (f (p.coeff μ))) (h : ∀ i, P j (x i)) : P (j + 2 * R + 1) (p.eval₂ f x) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine F.sum _ ((card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (R + 1)) (↑) (fun μ v => Fintype.mem_piFinset.2 fun i =>
    mem_range_succ_iff.2 ((MvPolynomial.monomial_le_degreeOf i v).trans ((p.degreeOf_le_totalDegree i).trans d)))
    DFunLike.coe_injective.injOn).trans (by simpa using c)) fun μ v => F.up (F.compare_compatible_matrix_images h μ _ _ le_rfl (u μ)) ?_
  have : μ.degree ≤ R := (MvPolynomial.le_totalDegree v).trans d
  omega
theorem det {M : transform_compatible n A} (c : n.factorial ≤ m) (h : ∀ a b, P j (M a b)) : P (j + 2 * n + 3) M.det := by
  have : ∀ (s : Finset (Fin n)) (π : Fin n → Fin n), P (j + 2 * s.card) (∏ i ∈ s, M (π i) i) := fun s π => by
    induction s using Finset.cons_induction with
    | empty => exact F.tendsto_of_flat_valuation_transfer
    | cons a s n ih => rw [prod_cons, card_cons]; exact F.mul (F.up (h _ _) (Nat.le_add_right _ _)) ih
  rw [det_apply']
  exact F.sum _ (by simpa [Fintype.card_perm] using c) fun π _ => F.mul (F.int _ (by simp)) (by simpa using this univ π)
theorem dot_singleton_coordinate (c : n ≤ m) {u v : Fin n → A} (a : ∀ i, P j (u i)) (b : ∀ i, P j (v i)) : P (j + 3) (∑ i, u i * v i) :=
  F.sum _ ((card_fin n).trans_le c) fun i _ => F.mul (a i) (b i)
theorem ad {L : IntegralLieBracket n} (c : n ≤ m ∧ ∀ i a b, |L.c i a b| ≤ m) {v : complex_coordinate_condition n A} (h : ∀ i, P j (v i)) (a b) : P (j + 3) (ad L A v a b) := by
  rw [finite_scale_index.ad, Matrix.sum_apply]
  exact F.dot_singleton_coordinate c.1 h fun i => F.int _ ((c.2 i a b).trans (by omega))
end BoundedSumFiltration

variable {σ : Type} [DecidableEq σ] {m j k : ℕ} {P : ℕ → ℂ → Prop} {a b : MvPowerSeries σ ℂ}
def T (k j : ℕ) (P : ℕ → ℂ → Prop) (a : MvPowerSeries σ ℂ) : Prop := ∀ ν : σ →₀ ℕ, ν.degree < k → P j (coeff ν a)
omit [DecidableEq σ] in
theorem T.le {k'} (h : T k' j P a) (e : k ≤ k') : T k j P a := fun ν l => h ν (l.trans_le e)
variable (F : BoundedSumFiltration m P) (c : 2 ^ k ≤ m)
include F
theorem monomial_of_coeff_property (μ : σ →₀ ℕ) {z} (h : P j z) : T k j P (monomial μ z) := fun ν _ => by
  rw [coeff_monomial]; split_ifs
  exacts [h, F.exists_bounded_local_ideal_expansion]
include c
theorem coordinate_field_condition_matrix {ν : σ →₀ ℕ} (e : ν.degree ≤ k) (h : ∀ z : _ × _, z.1.degree + z.2.degree = ν.degree → coeff z.1 a = 0 ∨
    P j (coeff z.1 a) ∧ P j (coeff z.2 b)) : P (j + 3) (coeff ν (a * b)) := by
  rw [coeff_mul]
  refine F.sum _ ((card_le_card_of_injOn (t := Iic ν) Prod.fst (fun z v => mem_Iic.2 (le_self_add.trans_eq
    (HasAntidiagonal.mem_antidiagonal.1 v))) fun z v y w q => Prod.ext q (add_left_cancel
    ((HasAntidiagonal.mem_antidiagonal.1 v).trans (q ▸ HasAntidiagonal.mem_antidiagonal.1 w).symm))).trans ?_) fun z v =>
    (h z (by rw [← HasAntidiagonal.mem_antidiagonal.1 v, map_add])).elim (fun q => by rw [q, zero_mul]; exact F.exists_bounded_local_ideal_expansion) fun q => F.mul q.1 q.2
  rw [Finsupp.card_Iic]
  exact (prod_le_prod' fun i _ => (Nat.card_Iic _).trans_le Nat.lt_two_pow_self).trans ((prod_pow_eq_pow_sum _ _ _).trans_le
    ((Nat.pow_le_pow_right two_pos e).trans c))
theorem bounded_sum_filtration_reindex : BoundedSumFiltration m fun j => T (σ := σ) k (2 * j) P :=
  ⟨fun h e ν l => F.up (h ν l) (by omega), fun s _ c h ν l => by
    rw [map_sum]; exact F.up (F.sum s c fun i v => h i v ν l) (by omega),
    fun h h' ν l => F.up (F.add (h ν l) (h' ν l)) (by omega), fun h h' ν l => F.up (coordinate_field_condition_matrix F c l.le fun z e =>
      .inr ⟨h _ (by omega), h' _ (by omega)⟩) (by omega), fun h ν l => F.neg (h ν l), fun j z h => map_intCast (C (σ := σ) (R := ℂ)) z ▸
        monomial_of_coeff_property F 0 (F.int _ h)⟩
theorem product_order_of_zero_constant (h : T (k + 1) j P a) (h0 : coeff 0 a = 0) (h' : T k j P b) : T (k + 1) (j + 3) P (a * b) := fun ν l =>
  coordinate_field_condition_matrix F c (by omega) fun z e => or_iff_not_imp_left.2 fun q =>
    have := mt (Finsupp.degree_eq_zero_iff z.1).1 fun y => q (y ▸ h0); ⟨h _ (by omega), h' _ (by omega)⟩
omit [DecidableEq σ]
theorem order_pderiv (i : σ) (h : T (k + 1) j P a) : T k (j + 2) P (pderiv i a) := fun ν e => by
  rw [coeff_pderiv, ← Nat.cast_succ]
  have := Finsupp.le_degree i ν
  exact F.mul (h _ (by rw [map_add, Finsupp.degree_single]; omega)) (F.linear_differential_operator_identity _ (by have := k.lt_two_pow_self; omega))
theorem order_of_pderiv (exists_uniform_adjoint_residual_bound : ∀ j z, P j z → P j z⁻¹) (h0 : P j (coeff 0 a)) (h : ∀ i, T k j P (pderiv i a)) : T (k + 1) (j + 2) P a := fun ν e => by
  by_cases z : ν = 0
  · exact z ▸ F.up h0 (by omega)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 z
  obtain ⟨ν, rfl⟩ : ∃ ν', ν = ν' + Finsupp.single i 1 :=
    ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))).symm⟩
  rw [map_add, Finsupp.degree_single] at e
  have := Finsupp.le_degree i ν
  have := F.mul (h i ν (by omega)) (exists_uniform_adjoint_residual_bound _ _ (F.linear_differential_operator_identity (n := ν i + 1) _ (by have := k.lt_two_pow_self; omega)))
  rwa [coeff_pderiv, ← Nat.cast_succ, mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 (ν i).succ_ne_zero)] at this
omit F c
theorem derivation_eq_on_transcendence_basis {R : Type} [CommRing R] [IsDomain R] [CharZero R] (d : Derivation ℤ R R) {r : R} (n : ℕ) : ∀ p : Polynomial ℤ, p.natDegree < n →
    p ≠ 0 → Polynomial.aeval r p = 0 → d r = 0 := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro p l z e
    have q : p.natDegree ≠ 0 := fun q => z (by rw [Polynomial.eq_C_of_natDegree_eq_zero q] at e ⊢; simp_all)
    have := d.map_aeval p r
    rw [e, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at this
    exact this.elim (ih _ ((Polynomial.natDegree_derivative_lt q).trans_le (by omega))
      (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero q)) id

end PolynomialMethods.ArithmeticPolynomial_4
