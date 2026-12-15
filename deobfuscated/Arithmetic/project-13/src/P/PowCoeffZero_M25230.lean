import P.DifferentialExactness_M80580
import P.PolynomialFiltrationMonotone_M19514

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness.PolynomialComposition_2
open MvPolynomial MultivariatePolynomial_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MultivariateCoefficients

variable (p : ℕ) [Fact p.Prime]

abbrev polynomial_index_2 (s m : ℕ) := Option (Fin s) × Fin m

def polynomial_index_weight_2 {s m : ℕ} (v : polynomial_index_2 s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

def variable_index {s m : ℕ} (v : polynomial_index_2 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

def witt_vector_of_coordinates {A : Type} [CommRing A] {s m : ℕ} (y : polynomial_index_2 s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  exi_110 p 1 (fun j => y (none, j)) ^ n * exi_110 p 1 (fun j => y (some i, j))

def weighted_coordinate_polynomial_1 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (polynomial_index_2 s m) R :=
  (witt_vector_of_coordinates p (X : polynomial_index_2 s m → MvPolynomial (polynomial_index_2 s m) R)
      (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)

def frobenius_coordinate_monomial (R : Type) [CommRing R] {s m : ℕ} : polynomial_index_2 s m → MvPolynomial (polynomial_index_family_2 s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def scaled_witt_coefficients {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : polynomial_index_2 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

def graded_vanishing_polynomial (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : GradedVanishingFiltration R s m) :
    MvPolynomial (polynomial_index_family_2 s m) R :=
  ∑ b ∈ (aeval (weighted_coordinate_polynomial_1 p R e) q).support, C ((aeval (weighted_coordinate_polynomial_1 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (variable_index p) b) * ∏ v ∈ b.support,
        frobenius_coordinate_monomial p R v ^ b v

theorem reduction_coeff_zero {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (exi_110 p x₀ y).coeff 0 = x₀ := by
  simp [exi_110]

theorem reduction_coeff_succ {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) :
    (exi_110 p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [exi_110, h]

theorem pow_coeff_zero {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 =
    x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem witt_map_coordinate_1 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : polynomial_index_2 s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (witt_vector_of_coordinates p y n i) =
        witt_vector_of_coordinates p (fun v => g (y v)) n i := by
  simp [witt_vector_of_coordinates, map_witt_head_tail]

theorem coordinate_complexity_bound_1 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    wit_102 (weighted_polynomial_filtration_3 (R := R) (polynomial_index_weight_2 p (s := s) (m := m))) 0 m
      (exi_110 p (A := MvPolynomial (polynomial_index_2 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [exi_110] using (weighted_polynomial_filtration_3 (R := R) (polynomial_index_weight_2 p (s := s) (m := m))).one
  · simp only [exi_110, WittVector.coeff_mk]
    split_ifs with h
    · refine polynomial_filtration_monotone_1 _ (le_of_eq ?_)
          (variable_mem_weight_piece (R := R) (polynomial_index_weight_2 p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [polynomial_index_weight_2]
      push_cast
      ring
    · exact zero_mem _

theorem weighted_coordinate_mem_1 {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (polynomial_index_2 s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : weighted_coordinate_polynomial_1 p R e v ∈ weight_subgroup (polynomial_index_weight_2 p) (siegel_family_bound p v : ℤ) := by
  have hm := polynomial_filtration_monotone_1 (R := R) (polynomial_index_weight_2 p (s := s) (m := m))
  have h : wit_102 (weighted_polynomial_filtration_3 (R := R) (polynomial_index_weight_2 p (s := s) (m := m))) 0 m
      (witt_vector_of_coordinates p (X : polynomial_index_2 s m → MvPolynomial (polynomial_index_2 s m) R)
          (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold witt_vector_of_coordinates
    simpa only [add_zero] using
      wit_102.mul hm (wit_102.pow hm (coordinate_complexity_bound_1 p none) _) (coordinate_complexity_bound_1 p (some v.1))
  have wed_100 := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [siegel_family_bound]
  push_cast
  ring

theorem weighted_relation_aeval_1 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : GradedVanishingFiltration R s m) (hq : weighted_polynomial_relation_1 (siegel_family_bound p) W q) :
        weighted_polynomial_relation_1 (polynomial_index_weight_2 p) W (aeval (weighted_coordinate_polynomial_1 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (polynomial_index_2 s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (polynomial_index_2 s m) R)).injective p
    rw [← mem_weight_subgroup_iff] at hq ⊢
    exact aeval_mem_weight_subgroup _ _ _ (fun v => weighted_coordinate_mem_1 p e v) hq

theorem variable_weight_le {s m : ℕ} (b : polynomial_index_2 s m →₀ ℕ) :
    Finsupp.weight (variable_index p) b ≤ Finsupp.weight (polynomial_index_weight_2 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, variable_index, polynomial_index_weight_2]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem polynomial_coeff_submodule_mem {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP :
        P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

theorem coeff_aeval_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : GradedVanishingFiltration R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : polynomial_index_2 s m →₀ ℕ) :
    (aeval (weighted_coordinate_polynomial_1 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      weighted_coordinate_polynomial_1 p R e v ∈ (MvPolynomial.map (σ := polynomial_index_2 s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨weighted_coordinate_polynomial_1 p K e v, by
      unfold weighted_coordinate_polynomial_1
      rw [← WittVector.map_coeff, witt_map_coordinate_1]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have height_bound_prod : (c.prod fun v k => weighted_coordinate_polynomial_1 p R e v ^ k) ∈
      (MvPolynomial.map (σ := polynomial_index_2 s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, weighted_coordinate_polynomial_1 p R e v ^ c v) ∈ _)
  exact polynomial_coeff_submodule_mem V (hq c) height_bound_prod b

theorem witt_polynomial_mem_weight {R : Type} [CommRing R] {s m : ℕ} (v : polynomial_index_2 s m) :
    frobenius_coordinate_monomial p R v ∈ weight_subgroup (indexed_monomial_value p) ((2 * variable_index p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine polynomial_filtration_monotone_1 _ (Nat.cast_le.2 ?_)
        (variable_mem_weight_piece (R := R) (indexed_monomial_value p) (Sum.inl (none, j.succ)))
    simp only [indexed_monomial_value, variable_index, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (weighted_polynomial_filtration_3 (R := R) (indexed_monomial_value p (s := s) (m := m))).mul
      (pow_mem_complexity (weighted_polynomial_filtration_3 (R := R) (indexed_monomial_value p (s := s) (m := m)))
        (variable_mem_weight_piece (R := R) (indexed_monomial_value p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (variable_mem_weight_piece (R := R) (indexed_monomial_value p) (Sum.inl (some i, j.succ)))
    refine polynomial_filtration_monotone_1 _ (le_of_eq ?_) h
    simp only [indexed_monomial_value, variable_index, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

theorem transformed_weight_bound (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
    {s m W : ℕ}
    (e : Fin s → ℤ) (q : GradedVanishingFiltration R s m) (hq : weighted_polynomial_relation_1 (siegel_family_bound p) W q) :
        weighted_polynomial_relation_1 (indexed_monomial_value p) (2 * W) (graded_vanishing_polynomial p R W e q) := by
  classical
  have hq'' := weighted_relation_aeval_1 p K e q hq
  rw [← mem_weight_subgroup_iff]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (variable_index p) b ≤ W := (variable_weight_le p b).trans (hq'' b hb)
  have hG := monomial_substitution_mem_weight (fun v => 2 * variable_index p v) (indexed_monomial_value p) (frobenius_coordinate_monomial p R)
      (witt_polynomial_mem_weight p) b
  rw [Finsupp.prod] at hG
  have h := (weighted_polynomial_filtration_3 (indexed_monomial_value p)).mul ((weighted_polynomial_filtration_3 (indexed_monomial_value p)).mul
    (constant_mem_weight_subgroup (indexed_monomial_value p) ((aeval (weighted_coordinate_polynomial_1 p R e) q).coeff b))
    (pow_mem_complexity (weighted_polynomial_filtration_3 (indexed_monomial_value p))
        (variable_mem_weight_piece (R := R) (indexed_monomial_value p) (Sum.inl (none, 0) : polynomial_index_family_2 s m))
      (W - Finsupp.weight (variable_index p) b))) hG
  refine polynomial_filtration_monotone_1 (indexed_monomial_value p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * variable_index p v) b = 2 * Finsupp.weight (variable_index p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : indexed_monomial_value p (Sum.inl (none, 0) : polynomial_index_family_2 s m) = 1 := by simp [indexed_monomial_value]
  have h_le_1394 : (Finsupp.weight (variable_index p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith

theorem transformed_coeff_mem_1 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ)
    (q : GradedVanishingFiltration R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : polynomial_index_family_2 s m →₀ ℕ) :
    (graded_vanishing_polynomial p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : polynomial_index_family_2 s m,
      (X v : MvPolynomial (polynomial_index_family_2 s m) R) ∈
          (MvPolynomial.map (σ := polynomial_index_family_2 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : polynomial_index_2 s m,
      frobenius_coordinate_monomial p R v ∈ (MvPolynomial.map (σ := polynomial_index_family_2 s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [frobenius_coordinate_monomial]
      exact hX _
    · simp only [frobenius_coordinate_monomial]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [graded_vanishing_polynomial, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact polynomial_coeff_submodule_mem V (coeff_aeval_mem p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

theorem eval_weighted_coordinates {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : GradedVanishingFiltration R s m)
    (f : R →+* A) (y : polynomial_index_2 s m → A) :
    eval₂ f y (aeval (weighted_coordinate_polynomial_1 p R e) q) =
      eval₂ f (fun v => (witt_vector_of_coordinates p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
          ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (polynomial_index_2 s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (weighted_coordinate_polynomial_1 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, weighted_coordinate_polynomial_1]
  rw [← WittVector.map_coeff, witt_map_coordinate_1]
  simp

theorem power_cancellation_identity {A : Type} [CommRing A] {x₀ x' u₀ h_arg_866 a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * h_arg_866 = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * h_arg_866) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

theorem constant_coeff_inverse_identity {A : Type} [CommRing A] [CharP A p] (h_loc_86 : witt_normalized_pow_mod_prime_pow p) {s m : ℕ}
    (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (witt_vector_of_coordinates p (scaled_witt_coefficients p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (exi_110 p 1 fun j =>
      scaled_witt_coefficients p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [MultivariatePolynomial_2.truncate_eq_iff_coeff_eq]
    intro j hj
    rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2]
    rcases j with _ | j
    · rw [reduction_coeff_zero, pow_zero, pow_one]
      linear_combination -ha
    · rw [reduction_coeff_succ p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (exi_110 p 1 fun j => scaled_witt_coefficients p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [MultivariatePolynomial_2.truncate_eq_iff_coeff_eq]
    intro j hj
    rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2]
    rcases j with _ | j
    · rw [reduction_coeff_zero, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [reduction_coeff_succ p _ _ (by omega : j < m)]
      rfl
  have trace_bound_of_entry_bounds : WittVector.truncate (m + 1)
      (witt_vector_of_coordinates p (scaled_witt_coefficients p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [witt_vector_of_coordinates, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, pow_coeff_zero, pow_coeff_zero] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a :=
      power_cancellation_identity (hx i) ha (ht i) h0
  rw [MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.1 trace_bound_of_entry_bounds n hn, ← hc,
      ← h_loc_86 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    MultivariatePolynomial_2.teichmuller_mul_coeff_2]

theorem witt_coordinate_inverse {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1)
    (v : polynomial_index_2 s m) :
    witt_coordinate_assignment p (m := m) u u' t (Sum.inl (none, 0)) ^ variable_index p v * scaled_witt_coefficients p u u' a
        (fun i => t i * a) v =
      eval₂ f (witt_coordinate_assignment p u u' t) (frobenius_coordinate_monomial p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [frobenius_coordinate_monomial, scaled_witt_coefficients, variable_index, eval₂_X, witt_coordinate_assignment, Sum.elim_inl, Option.elim_none,
        Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [frobenius_coordinate_monomial, scaled_witt_coefficients, variable_index, eval₂_mul, eval₂_pow, eval₂_X, witt_coordinate_assignment, Sum.elim_inl,
        Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness.PolynomialComposition_2

open MvPolynomial w_arith.exists_symplectic_action_with_shift.DifferentialExactness.PolynomialComposition_2 in
theorem w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness_condition : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w_arith.exists_symplectic_action_with_shift.DifferentialExactness.scalar_extension_of_support_and_relation p K := by
  intro p _ K _ _ h_loc_86 h_loc_20581 R _ _ s m W V q hV hW e
  unfold w_arith.exists_symplectic_action_with_shift.DifferentialExactness.graded_vanishing_condition
  refine ⟨graded_vanishing_polynomial p R W e q, transformed_coeff_mem_1 p e q V hV, transformed_weight_bound p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : w_arith.exists_symplectic_action_with_shift.DifferentialExactness.witt_coordinate_assignment p u u' t (Sum.inl (none, 0) : w_arith.exists_symplectic_action_with_shift.DifferentialExactness.polynomial_index_family_2 s m) =
      u.coeff 0 := by
    simp [w_arith.exists_symplectic_action_with_shift.DifferentialExactness.witt_coordinate_assignment]
  have key := h_loc_20581 R A (polynomial_index_2 s m) (w_arith.exists_symplectic_action_with_shift.DifferentialExactness.polynomial_index_family_2 s m) f.toRingHom (variable_index p) W
    (aeval (weighted_coordinate_polynomial_1 p R e) q) (scaled_witt_coefficients p u u' a fun i => t i * a) (frobenius_coordinate_monomial p R)
        (w_arith.exists_symplectic_action_with_shift.DifferentialExactness.witt_coordinate_assignment p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (variable_weight_le p b).trans (weighted_relation_aeval_1 p K e q hW b hb))
    (witt_coordinate_inverse p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [graded_vanishing_polynomial]
  refine Eq.trans ?_ key
  rw [eval_weighted_coordinates]
  congr 2
  funext v
  rw [constant_coeff_inverse_identity p h_loc_86 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt),
      mul_comm]
