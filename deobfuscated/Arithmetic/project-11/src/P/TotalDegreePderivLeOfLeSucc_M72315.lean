import P.TotalDegreePderivLeOfLeSucc_M02608
import P.TruncateKerAntitone_M05823

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3

open MvPolynomial MultivariatePolynomial_2

theorem total_degree_pderiv_le_of_le_succ {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H : ℕ}

omit [CharP K p] in
theorem witt_eval_constant_coeff_1 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (z : σ → WittVector p A) (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i))
    (Q : MvPolynomial σ (WittVector p K)) :
    (IntegralPolynomialModel.eval_witt_polynomial_1 p K z Q).coeff 0 = f (IntegralPolynomialModel.eval_witt_polynomial p K w Q) := by
  change WittVector.constantCoeff (IntegralPolynomialModel.eval_witt_polynomial_1 p K z Q) = f.toRingHom
      (IntegralPolynomialModel.eval_witt_polynomial p K w Q)
  rw [IntegralPolynomialModel.eval_witt_polynomial_1, eval₂_comp_left, IntegralPolynomialModel.eval_witt_polynomial, eval₂_comp_left]
  congr 1
  · ext c
    simp [algebraic_relation_of_cofinite_specializations, WittVector.map_coeff]
  · funext i
    simp [hz]

omit [CharP K p] in
private theorem map_witt_polynomial_eval {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (IntegralPolynomialModel.eval_witt_polynomial_1 p K z Q) = IntegralPolynomialModel.eval_witt_polynomial_1 p K
        (fun i => WittVector.map φ (z i)) Q := by
  rw [IntegralPolynomialModel.eval_witt_polynomial_1, eval₂_comp_left, IntegralPolynomialModel.eval_witt_polynomial_1]
  congr 1
  ext c n
  simp [algebraic_relation_of_cofinite_specializations, WittVector.map_coeff, hφ]

variable (p) (m : ℕ)

def witt_vector_from_coordinates {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def truncate_sequence {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def integral_coordinate_element (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : IntegralPolynomialModel.polynomial_coordinate_ring R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def witt_coordinate_family (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → IntegralPolynomialModel.polynomial_coordinate_ring R s m) :
    Option (Fin s) → WittVector p (IntegralPolynomialModel.polynomial_coordinate_ring R s m) :=
  fun o => o.elim (witt_vector_from_coordinates p (C y) (truncate_sequence n v)) fun i =>
    witt_vector_from_coordinates p (C (ξ i)) (truncate_sequence n (integral_coordinate_element m R i))

def eval_polynomial_at_coordinate (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) (o : Option (Fin s)) : R :=
  IntegralPolynomialModel.eval_witt_polynomial p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def coordinate_ring_transform (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) (n : ℕ) (v : ℕ → IntegralPolynomialModel.polynomial_coordinate_ring R s m) :
    IntegralPolynomialModel.polynomial_coordinate_ring R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (eval_polynomial_at_coordinate p E (some i) ^ p ^ (n + 1)) * integral_coordinate_element m R i n +
    (IntegralPolynomialModel.eval_witt_polynomial_1 p K (witt_coordinate_family p m y ξ n v) E.P).coeff (n + 1))

def modified_polynomial_family (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) : ℕ → ℕ → IntegralPolynomialModel.polynomial_coordinate_ring R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then coordinate_ring_transform p m E n (modified_polynomial_family E n) else modified_polynomial_family E n k

def model_coefficient (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) (k : ℕ) : IntegralPolynomialModel.polynomial_coordinate_ring R s m :=
  modified_polynomial_family p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem constant_coeff_eq_initial_value {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) :
    (witt_vector_from_coordinates p x₀ v).coeff 0 = x₀ :=
  rfl

omit [Fact p.Prime] in
theorem coeff_succ_cons {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (witt_vector_from_coordinates p x₀ v).coeff (k + 1) = v k :=
  rfl

private theorem truncate_sequence_idempotent {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) :
    truncate_sequence n (truncate_sequence n v) = truncate_sequence n v := by
  funext k
  simp only [truncate_sequence]
  split_ifs <;> rfl

omit [CharP K p] in
private theorem evaluation_truncate_sequence (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) (n : ℕ)
    (v : ℕ → IntegralPolynomialModel.polynomial_coordinate_ring R s m) :
    coordinate_ring_transform p m E n (truncate_sequence n v) = coordinate_ring_transform p m E n v := by
  have e : witt_coordinate_family p m y ξ n (truncate_sequence n v) = witt_coordinate_family p m y ξ n v := by
    funext o
    simp only [witt_coordinate_family, truncate_sequence_idempotent]
  simp only [coordinate_ring_transform, e]

omit [CharP K p] in
private theorem model_eq_truncated_coefficients (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) (n : ℕ) :
    modified_polynomial_family p m E n = truncate_sequence n (model_coefficient p m E) := by
  induction n with
  | zero => funext k; simp [modified_polynomial_family, truncate_sequence]
  | succ n ih =>
    funext k
    rcases lt_trichotomy k n with h | rfl | h
    · simp [modified_polynomial_family, ih, truncate_sequence, h, h.ne, h.trans n.lt_succ_self]
    · simp [modified_polynomial_family, truncate_sequence, model_coefficient]
    · simp [modified_polynomial_family, ih, truncate_sequence, h.ne', show ¬k < n by omega, show ¬k < n + 1 by omega]

omit [CharP K p] in
theorem model_coefficient_recursion (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) (n : ℕ) :
    model_coefficient p m E n = coordinate_ring_transform p m E n (model_coefficient p m E) := by
  rw [← evaluation_truncate_sequence, ← model_eq_truncated_coefficients]
  simp [model_coefficient, modified_polynomial_family]

theorem witt_witness_of_initial_coefficients (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) {A : Type} [CommRing A]
    [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m,
      (IntegralPolynomialModel.eval_witt_polynomial_1 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (model_coefficient p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros
    exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set z : Option (Fin s) → WittVector p A := fun o => o.elim Y x
  set φ : IntegralPolynomialModel.polynomial_coordinate_ring R s m →+* A :=
    eval₂Hom f.toRingHom fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)
  have h_loc_18825 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have h_loc_7227 : ∀ c, φ (algebraMap K (IntegralPolynomialModel.polynomial_coordinate_ring R s m) c) = algebraMap K A c := by
    intro c
    rw [MvPolynomial.algebraMap_apply, h_loc_18825]
    exact f.commutes c
  have h_loc_6306 : ∀ i n, n < m → φ (integral_coordinate_element m R i n) = (x i).coeff (n + 1) := by
    intro i n h
    simp [integral_coordinate_element, h, φ]
  have h_le_7000 : ∀ o, (IntegralPolynomialModel.eval_witt_polynomial_1 p K z (pderiv o E.P)).coeff 0 = f (eval_polynomial_at_coordinate p E o) :=
    fun o => witt_eval_constant_coeff_1 f _ _ (by rintro (_ | i) <;> simp [z, hY, hx]) _
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih (by omega) k hk
    have trace_bound_of_entry_bounds : ∀ o, OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (z o) = WittVector.map φ (witt_coordinate_family p m y ξ k (model_coefficient p m E) o) := by
      rintro (_ | i) <;> ext (_ | j)
      · simp [z, OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials, WittVector.map_coeff, witt_coordinate_family, constant_coeff_eq_initial_value, hY, h_loc_18825]
      · simp only [z, OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials, WittVector.coeff_mk, WittVector.map_coeff, witt_coordinate_family, Option.elim,
          coeff_succ_cons, truncate_sequence]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih (by omega) j h]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [z, OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials, WittVector.map_coeff, witt_coordinate_family, constant_coeff_eq_initial_value, hx, h_loc_18825]
      · simp only [z, OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials, WittVector.coeff_mk, WittVector.map_coeff, witt_coordinate_family, Option.elim,
          coeff_succ_cons, truncate_sequence]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, h_loc_6306 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := ExplicitBounds_1.eval_witt_coeff_succ p (algebraic_relation_of_cofinite_specializations p K A) z E.P k
    change (IntegralPolynomialModel.eval_witt_polynomial_1 p K z E.P).coeff (k + 1) =
      ∑ o, (IntegralPolynomialModel.eval_witt_polynomial_1 p K z (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * (z o).coeff (k + 1) +
        (IntegralPolynomialModel.eval_witt_polynomial_1 p K (fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (z o)) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext trace_bound_of_entry_bounds, ← map_witt_polynomial_eval φ h_loc_7227, WittVector.map_coeff, Fintype.sum_option] at hT
    simp only [h_le_7000, z, Option.elim_none, Option.elim_some] at hT
    have hu : (f E.u * f (eval_polynomial_at_coordinate p E none)) ^ p ^ (k + 1) = 1 := by
      rw [← map_mul, eval_polynomial_at_coordinate, E.mul_eval_pderiv_eq_one, map_one, one_pow]
    change Y.coeff (k + 1) = φ (model_coefficient p m E k)
    rw [model_coefficient_recursion, coordinate_ring_transform]
    simp only [map_mul, map_neg, map_add, map_sum, map_pow, h_loc_18825, h_loc_6306 _ _ (show k < m by omega)]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hu

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3
