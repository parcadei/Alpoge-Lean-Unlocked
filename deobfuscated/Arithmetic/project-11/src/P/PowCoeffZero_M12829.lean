import P.PairedGeneratorFrames_M93603
import P.MapWittHeadTail_M22150

noncomputable section

namespace ExplicitBounds_1.IntegralPolynomialModel

open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2

section cone_system_linear_height_bound

variable (p : ℕ) [Fact p.Prime]

private abbrev polynomial_index_space_3 (s m : ℕ) := Option (Fin s) × Fin m

private def variable_weight_1 {s m : ℕ} (v : polynomial_index_space_3 s m) : ℕ :=
  ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

private def exponent_size {s m : ℕ} (v : polynomial_index_space_3 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

private def witt_coordinate_vector_1 {A : Type} [CommRing A] {s m : ℕ} (y : polynomial_index_space_3 s m → A) (n : ℕ)
    (i : Fin s) : WittVector p A :=
  witt_of_head_tail p 1 (fun j => y (none, j)) ^ n * witt_of_head_tail p 1 (fun j => y (some i, j))

private def exponent_coordinate_polynomial (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (polynomial_index_space_3 s m) R :=
  (witt_coordinate_vector_1 p (X : polynomial_index_space_3 s m → MvPolynomial (polynomial_index_space_3 s m) R)
    (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)

private def universal_witt_term (R : Type) [CommRing R] {s m : ℕ} :
    polynomial_index_space_3 s m → MvPolynomial (polynomial_index_type_4 s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

private def evaluated_witt_term {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A) (c : Fin s → A) : polynomial_index_space_3 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

private def graded_vanishing_polynomial (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ)
    (q : polynomial_coordinate_ring R s m) : MvPolynomial (polynomial_index_type_4 s m) R :=
  ∑ b ∈ (aeval (exponent_coordinate_polynomial p R e) q).support, C ((aeval (exponent_coordinate_polynomial p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (exponent_size p) b) *
      ∏ v ∈ b.support, universal_witt_term p R v ^ b v

omit [Fact p.Prime] in
private theorem reduction_coeff_zero {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (witt_of_head_tail p x₀ y).coeff 0 = x₀ := by
  simp [witt_of_head_tail]

omit [Fact p.Prime] in
private theorem reduction_coeff_succ {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) : (witt_of_head_tail p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [witt_of_head_tail, h]

private theorem pow_coeff_zero {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) :
    (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  simp only [← WittVector.constantCoeff_apply, map_pow]

private theorem map_witt_coordinate_vector {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : polynomial_index_space_3 s m → A) (n : ℕ) (i : Fin s) :
    WittVector.map g (witt_coordinate_vector_1 p y n i) = witt_coordinate_vector_1 p (fun v => g (y v)) n i := by
  simp [witt_coordinate_vector_1, multivariate_polynomial_hypothesis_3.map_witt_head_tail]

omit [Fact p.Prime] in
private theorem witt_complexity_variable {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    wit_102 (polynomial_complexity_filtration (R := R) (variable_weight_1 p (s := s) (m := m))) 0 m
      (witt_of_head_tail p (A := MvPolynomial (polynomial_index_space_3 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [witt_of_head_tail] using (polynomial_complexity_filtration (R := R) (variable_weight_1 p (s := s) (m := m))).one
  · simp only [witt_of_head_tail, WittVector.coeff_mk]
    split_ifs with h
    · refine monotone_polynomial_complexity_filtration _ (le_of_eq ?_) (variable_mem_weighted_submodule (R := R) (variable_weight_1 p) (c, ⟨j,
        h⟩))
      simp only [variable_weight_1]
      push_cast
      ring
    · exact zero_mem _

private theorem substitution_mem_pole_weight {R : Type} [CommRing R] {s m : ℕ}
    [CharP (MvPolynomial (polynomial_index_space_3 s m) R) p] (e : Fin s → ℤ) (v : Fin s × Fin m) :
    exponent_coordinate_polynomial p R e v ∈ weighted_polynomial_atlas_submodule (variable_weight_1 p) (prime_local_pole_data p v : ℤ) := by
  have hm := monotone_polynomial_complexity_filtration (R := R) (variable_weight_1 p (s := s) (m := m))
  have h : wit_102 (polynomial_complexity_filtration (R := R) (variable_weight_1 p (s := s) (m := m))) 0 m
      (witt_coordinate_vector_1 p (X : polynomial_index_space_3 s m → MvPolynomial (polynomial_index_space_3 s m) R)
        (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    simpa only [witt_coordinate_vector_1, add_zero] using
      wit_102.mul hm (wit_102.pow hm (witt_complexity_variable p none) _) (witt_complexity_variable p (some v.1))
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [prime_local_pole_data]
  push_cast
  ring

private theorem weighted_relation_aeval (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : polynomial_coordinate_ring R s m)
    (hq : weighted_polynomial_relation_1 (prime_local_pole_data p) W q) : weighted_polynomial_relation_1 (variable_weight_1 p) W (aeval (exponent_coordinate_polynomial p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · have : CharP (MvPolynomial (polynomial_index_space_3 s m) R) p :=
      charP_of_injective_algebraMap
        (algebraMap K (MvPolynomial (polynomial_index_space_3 s m) R)).injective p
    rw [← mem_weighted_submodule_iff_1] at hq ⊢
    exact aeval_mem_weighted_submodule_2 _ _ _ (fun v => substitution_mem_pole_weight p e v) hq

omit [Fact p.Prime] in
private theorem finsupp_weight_le_of_coordinate_bounds {s m : ℕ} (b : polynomial_index_space_3 s m →₀ ℕ) :
    Finsupp.weight (exponent_size p) b ≤ Finsupp.weight (variable_weight_1 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, exponent_size, variable_weight_1]
  exact Finset.sum_le_sum fun v _ =>
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem polynomial_coeff_submodule_mem {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R} (hr : r ∈ V)
    {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

private theorem coeff_aeval_mem_submodule {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {s m : ℕ} (e : Fin s → ℤ) (q : polynomial_coordinate_ring R s m) (V : Submodule K R)
    (hq : ∀ b, q.coeff b ∈ V) (b : polynomial_index_space_3 s m →₀ ℕ) :
    (aeval (exponent_coordinate_polynomial p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      exponent_coordinate_polynomial p R e v ∈ (MvPolynomial.map (σ := polynomial_index_space_3 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨exponent_coordinate_polynomial p K e v, by
      rw [exponent_coordinate_polynomial, exponent_coordinate_polynomial, ← WittVector.map_coeff, map_witt_coordinate_vector]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  exact polynomial_coeff_submodule_mem V (hq c) (prod_mem fun v _ => pow_mem (hφ v) _) b

omit [Fact p.Prime] in
private theorem indexed_substitution_mem_double_weight {R : Type} [CommRing R] {s m : ℕ} (v : polynomial_index_space_3 s m) :
    universal_witt_term p R v ∈ weighted_polynomial_atlas_submodule (indexed_monomial_value p) ((2 * exponent_size p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine monotone_polynomial_complexity_filtration _ (Nat.cast_le.2 ?_)
      (variable_mem_weighted_submodule (R := R) (indexed_monomial_value p) (Sum.inl (none, j.succ)))
    simp only [indexed_monomial_value, exponent_size, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (polynomial_complexity_filtration (R := R) (indexed_monomial_value p (s := s) (m := m))).mul
      (ExplicitBounds_1.pow_mem_complexity (polynomial_complexity_filtration (R := R) (indexed_monomial_value p (s := s) (m := m)))
        (variable_mem_weighted_submodule (R := R) (indexed_monomial_value p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (variable_mem_weighted_submodule (R := R) (indexed_monomial_value p) (Sum.inl (some i, j.succ)))
    refine monotone_polynomial_complexity_filtration _ (le_of_eq ?_) h
    simp only [indexed_monomial_value, exponent_size, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

private theorem transformed_weight_bound (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : polynomial_coordinate_ring R s m)
    (hq : weighted_polynomial_relation_1 (prime_local_pole_data p) W q) : weighted_polynomial_relation_1 (indexed_monomial_value p) (2 * W) (graded_vanishing_polynomial p R W e q) := by
  classical
  rw [← mem_weighted_submodule_iff_1]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (exponent_size p) b ≤ W :=
    (finsupp_weight_le_of_coordinate_bounds p b).trans (weighted_relation_aeval p K e q hq b hb)
  have hG := prod_pow_mem_weighted_submodule (fun v => 2 * exponent_size p v) (indexed_monomial_value p) (universal_witt_term p R)
    (indexed_substitution_mem_double_weight p) b
  rw [Finsupp.prod] at hG
  have h := (polynomial_complexity_filtration (indexed_monomial_value p)).mul ((polynomial_complexity_filtration (indexed_monomial_value p)).mul
    (constant_mem_weighted_submodule (indexed_monomial_value p) ((aeval (exponent_coordinate_polynomial p R e) q).coeff b))
    (ExplicitBounds_1.pow_mem_complexity (polynomial_complexity_filtration (indexed_monomial_value p))
      (variable_mem_weighted_submodule (R := R) (indexed_monomial_value p) (Sum.inl (none, 0) : polynomial_index_type_4 s m))
      (W - Finsupp.weight (exponent_size p) b))) hG
  refine monotone_polynomial_complexity_filtration (indexed_monomial_value p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * exponent_size p v) b =
      2 * Finsupp.weight (exponent_size p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : indexed_monomial_value p (Sum.inl (none, 0) : polynomial_index_type_4 s m) = 1 := by simp [indexed_monomial_value]
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  have h_le_1394 : (Finsupp.weight (exponent_size p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  linarith

private theorem transformed_coeff_mem_1 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : polynomial_coordinate_ring R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V)
    (a : polynomial_index_type_4 s m →₀ ℕ) : (graded_vanishing_polynomial p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : polynomial_index_type_4 s m, (X v : MvPolynomial (polynomial_index_type_4 s m) R) ∈
      (MvPolynomial.map (σ := polynomial_index_type_4 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : polynomial_index_space_3 s m,
      universal_witt_term p R v ∈ (MvPolynomial.map (σ := polynomial_index_type_4 s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · exact hX _
    · exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [graded_vanishing_polynomial, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact polynomial_coeff_submodule_mem V (coeff_aeval_mem_submodule p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

private theorem eval_substitution_mod_prime_power {R A : Type} [CommRing R] [CommRing A] {s m : ℕ}
    (e : Fin s → ℤ) (q : polynomial_coordinate_ring R s m) (f : R →+* A) (y : polynomial_index_space_3 s m → A) :
    eval₂ f y (aeval (exponent_coordinate_polynomial p R e) q) = eval₂ f (fun v =>
      (witt_coordinate_vector_1 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (polynomial_index_space_3 s m) R)) = f :=
    RingHom.ext fun r => by simp
  change eval₂Hom f y (aeval (exponent_coordinate_polynomial p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, exponent_coordinate_polynomial]
  rw [← WittVector.map_coeff, map_witt_coordinate_vector]
  simp

private theorem cancel_inverse_powers {A : Type} [CommRing A] {x₀ x' u₀ h_arg_866 a t : A} {k₁ k₂ : ℕ}
    (hx : x₀ * x' = 1) (ha : u₀ * a = 1) (ht : t * h_arg_866 = u₀ ^ 1)
    (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * h_arg_866) : x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

private theorem truncate_witt_head_tail_eq {A : Type} [CommRing A] {m : ℕ} (w : WittVector p A)
    (c : A) (y : Fin m → A) (hc : c * w.coeff 0 = 1)
    (hy : ∀ j : Fin m, y j = c ^ p ^ ((j : ℕ) + 1) * w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (witt_of_head_tail p 1 y) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p c * w) := by
  rw [MultivariatePolynomial_2.truncate_eq_iff_coeff_eq]
  intro j hj
  rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2]
  rcases j with _ | j
  · rw [reduction_coeff_zero, pow_zero, pow_one, hc]
  · rw [reduction_coeff_succ p _ _ (by omega : j < m), hy]

private theorem witt_inverse_coordinate_identity {A : Type} [CommRing A] [CharP A p]
    (h_loc_86 : witt_teichmuller_coeff_comparison p) {s m : ℕ} (e : Fin s → ℤ) (x u' : Fin s → WittVector p A)
    (u : WittVector p A) (x' t : Fin s → A) (a : A) (hx : ∀ i, (x i).coeff 0 * x' i = 1)
    (ha : u.coeff 0 * a = 1) (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (witt_coordinate_vector_1 p (evaluated_witt_term p (m := m) u u' a fun i => t i * a)
      (e i % (p : ℤ) ^ m).toNat i).coeff n = x' i ^ p ^ n * (x i).coeff n := by
  have trace_bound_of_entry_bounds : WittVector.truncate (m + 1)
      (witt_coordinate_vector_1 p (evaluated_witt_term p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [witt_coordinate_vector_1, map_mul, map_pow,
      truncate_witt_head_tail_eq p u a (fun j => evaluated_witt_term p u u' a (fun i => t i * a) (none, j))
        (by rw [mul_comm, ha]) fun _ => rfl,
      truncate_witt_head_tail_eq p (u' i) (t i * a)
        (fun j => evaluated_witt_term p u u' a (fun i => t i * a) (some i, j))
        (by linear_combination a * ht i + ha) fun _ => rfl, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, pow_coeff_zero, pow_coeff_zero] at h
  rw [MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.1 trace_bound_of_entry_bounds n hn, ← cancel_inverse_powers (hx i) ha (ht i) h0,
    ← h_loc_86 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn, MultivariatePolynomial_2.teichmuller_mul_coeff_2]

omit [Fact p.Prime] in
private theorem witt_inverse_log_value {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A)
    (ha : u.coeff 0 * a = 1) (v : polynomial_index_space_3 s m) :
    logValue_1 p (m := m) u u' t (Sum.inl (none, 0)) ^ exponent_size p v *
        evaluated_witt_term p u u' a (fun i => t i * a) v =
      eval₂ f (logValue_1 p u u' t) (universal_witt_term p R v) := by
  have h (k : ℕ) : (u.coeff 0 * a) ^ k = 1 := by rw [ha, one_pow]
  obtain ⟨_ | i, j⟩ := v
  · simp only [universal_witt_term, evaluated_witt_term, exponent_size, eval₂_X, logValue_1, Sum.elim_inl,
      Option.elim_none, Fin.val_zero, Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))
  · simp only [universal_witt_term, evaluated_witt_term, exponent_size, eval₂_mul, eval₂_pow, eval₂_X, logValue_1,
      Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))

end cone_system_linear_height_bound

theorem differential_exactness_condition : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    scalar_extension_of_support_and_relation p K := by
  intro p _ K _ _ h_loc_86 h_loc_20581 R _ _ s m W V q hV hW e
  refine ⟨graded_vanishing_polynomial p R W e q, transformed_coeff_mem_1 p e q V hV, transformed_weight_bound p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have key := h_loc_20581 R A (polynomial_index_space_3 s m) (polynomial_index_type_4 s m) f.toRingHom (exponent_size p) W
    (aeval (exponent_coordinate_polynomial p R e) q) (evaluated_witt_term p u u' a fun i => t i * a) (universal_witt_term p R)
    (logValue_1 p u u' t) (Sum.inl (none, 0))
    (fun b hb => (finsupp_weight_le_of_coordinate_bounds p b).trans (weighted_relation_aeval p K e q hW b hb))
    (witt_inverse_log_value p f.toRingHom u u' t a ha)
  refine Eq.trans ?_ key
  rw [eval_substitution_mod_prime_power]
  congr 2
  funext v
  rw [witt_inverse_coordinate_identity p h_loc_86 e x u' u x' t a hx ha ht hrel v.1 v.2.isLt, mul_comm]

end ExplicitBounds_1.IntegralPolynomialModel
