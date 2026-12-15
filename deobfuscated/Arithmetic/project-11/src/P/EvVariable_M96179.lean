import P.CoordinateRelationTerm_M42161

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2
open Fintype (card)

private theorem weighted_relation_mono {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : weighted_polynomial_relation_1 w a P) (hab : a ≤ b) : weighted_polynomial_relation_1 w b P := fun d hd => (h d hd).trans hab

private theorem weighted_relation_mul {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : weighted_polynomial_relation_1 w a P) (hQ : weighted_polynomial_relation_1 w b Q) : weighted_polynomial_relation_1 w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

private theorem weighted_relation_variable {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    weighted_polynomial_relation_1 w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]

private theorem weighted_relation_const {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    weighted_polynomial_relation_1 w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp

private theorem weighted_relation_pow {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : weighted_polynomial_relation_1 w a P) (k : ℕ) : weighted_polynomial_relation_1 w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using weighted_relation_const (R := R) w 1
  | succ k ih => exact weighted_relation_mono (by rw [pow_succ]; exact weighted_relation_mul ih h) (by rw [Nat.succ_mul])

private theorem weighted_relation_sum_prod {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, weighted_polynomial_relation_1 w (f i) (g i)) :
    weighted_polynomial_relation_1 w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_relation_const (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact weighted_relation_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private abbrev extended_variable_depth (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1

private def extended_variable_term {ι : Type} (m : ℕ) (o : Option ι) : RelationTerm (extended_variable_depth ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩

private def extended_index_embedding {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : IntegralPolynomialModel.polynomial_index_type_4 n m → RelationTerm
    (extended_variable_depth ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩

private def multiplicity_weight (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : RelationTerm dep) : ℕ := p ^ v.1.2

private theorem multiplicity_weight_eq_monomial_value (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v :
    IntegralPolynomialModel.polynomial_index_type_4 n m) :
    multiplicity_weight p (extended_index_embedding e v) = IntegralPolynomialModel.indexed_monomial_value p v := by
  rcases v with v | i
  · rfl
  · simp [multiplicity_weight, extended_index_embedding, IntegralPolynomialModel.indexed_monomial_value]

private theorem label_weight_eq_normalized_weight {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : Mat_100 (extended_variable_depth ι m)) :
    finrank_adjoin_le_card_of_galois_labels p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (multiplicity_weight p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, multiplicity_weight, extended_variable_depth, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

private theorem ev_variable {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : WittCoordinateLift p κ A) (v : RelationTerm dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [Ari_102.Pri_101.PolynomialElimination_2.ev, aeval_X]

private theorem ev_const {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : WittCoordinateLift p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [Ari_102.Pri_101.PolynomialElimination_2.ev, aeval_C]

private theorem eval_reindex_relation_terms {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : WittCoordinateLift p κ A) (g : τ → RelationTerm dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [Ari_102.Pri_101.PolynomialElimination_2.ev, aeval_rename]
  rfl

private theorem witt_index_eval {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v :
        IntegralPolynomialModel.polynomial_index_type_4 n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (extended_index_embedding e v).1.1).coeff (extended_index_embedding e v).1.2 =
      IntegralPolynomialModel.logValue_1 p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [extended_index_embedding, IntegralPolynomialModel.logValue_1, WittVector.teichmuller_coeff_zero]

private theorem pow_coeff_zero {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private def coefficient_degree_bound_2 (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)

private theorem exponent_le_twice_mul_abs {P k : ℕ} (c : ℤ) (hk : k ≤ P) : coefficient_degree_bound_2 P c k ≤ 2 * P * c.natAbs := by
  rw [coefficient_degree_bound_2, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring

private theorem clear_signed_power_denominators {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ coefficient_degree_bound_2 P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, coefficient_degree_bound_2]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring

private def indexed_polynomial_lift (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : Pol_101 K (extended_variable_depth ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (extended_variable_term m none) ^ coefficient_degree_bound_2 P (c i) (a i) *
    X (extended_variable_term m (some (e.symm i))) ^ a i

private theorem bounded_monomial_witt_eval {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ bounded_monomial_subspace p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (extended_variable_depth ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (indexed_polynomial_lift K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, indexed_polynomial_lift, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, ev_variable, ev_const, aeval_monomial]
  simp only [extended_variable_term, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (clear_signed_power_denominators _ _ _ _ (hsupp a ha i) (h i)).symm

private theorem indexed_lift_weighted_relation {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ bounded_monomial_subspace p K n m) :
    weighted_polynomial_relation_1 (multiplicity_weight p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (indexed_polynomial_lift K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine weighted_polynomial_relation_1.pol_100 fun a ha => ?_
  refine weighted_relation_mono (weighted_relation_mul (weighted_relation_const _ _) (weighted_relation_sum_prod (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine weighted_relation_mono (weighted_relation_mul (weighted_relation_pow (weighted_relation_variable _ _) _) (weighted_relation_pow (weighted_relation_variable _ _) _)) ?_
  simp only [multiplicity_weight, extended_variable_term, pow_zero, mul_one]
  exact Nat.add_le_add (exponent_le_twice_mul_abs _ (hsupp a ha i)) (hsupp a ha i)

private def extend_polynomial_atlas (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (configuration_set : MvPolynomial (IntegralPolynomialModel.polynomial_index_type_4 n m) (MvPolynomial (Fin n) K)) :
    Pol_101 K (extended_variable_depth ι m) :=
  X (extended_variable_term m none) ^ N₀ * ∑ b ∈ configuration_set.support, indexed_polynomial_lift K m P e c (configuration_set.coeff b) *
    ∏ v ∈ b.support, X (extended_index_embedding e v) ^ b v

private theorem configuration_polynomial_specialization {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (configuration_set : MvPolynomial (IntegralPolynomialModel.polynomial_index_type_4 n m) (MvPolynomial (Fin n) K))
    (h_loc_22674 : ∀ b, configuration_set.coeff b ∈ bounded_monomial_subspace p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (extended_variable_depth ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (extend_polynomial_atlas K m (p ^ m) N₀ e c configuration_set) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (IntegralPolynomialModel.logValue_1 p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) configuration_set := by
  rw [extend_polynomial_atlas, map_mul, map_pow, ev_variable, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, bounded_monomial_witt_eval m e c _ (h_loc_22674 b) u u' t x h, map_prod]
  simp only [map_pow, ev_variable, witt_index_eval, extended_variable_term, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

private theorem bounded_configuration_coefficients {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (configuration_set : MvPolynomial (IntegralPolynomialModel.polynomial_index_type_4 n m) (MvPolynomial
        (Fin n) K))
    (h_loc_22674 : ∀ b, configuration_set.coeff b ∈ bounded_monomial_subspace p K n m) (hW : weighted_polynomial_relation_1 (IntegralPolynomialModel.indexed_monomial_value p) κ configuration_set) :
    weighted_polynomial_relation_1 (multiplicity_weight p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (extend_polynomial_atlas K m (p ^ m) N₀ e c configuration_set) := by
  refine weighted_relation_mul (weighted_relation_mono (weighted_relation_pow (weighted_relation_variable _ _) N₀) (by simp [multiplicity_weight, extended_variable_term])) ?_
  refine weighted_polynomial_relation_1.pol_100 fun b hb => weighted_relation_mul (indexed_lift_weighted_relation m e c _ (h_loc_22674 b)) ?_
  refine weighted_relation_mono (weighted_relation_sum_prod fun v _ => weighted_relation_pow (weighted_relation_variable _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [multiplicity_weight_eq_monomial_value, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

private theorem prod_prime_powers_eq_prod_weight {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight
        (IntegralPolynomialModel.relation_coefficient p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [IntegralPolynomialModel.relation_coefficient, Ne.symm hi]) (by simp)]
  simp only [IntegralPolynomialModel.relation_coefficient, ↓reduceIte]
  rw [← pow_mul, mul_comm]

private theorem block_weight_bound_of_support {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ D * p ^ m) (x : WittCoordinateLift p
        ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (reindex_integral_polynomial_model p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [reindex_integral_polynomial_model, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) := by
    rw [prod_prime_powers_eq_prod_weight, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, ev_variable, eval_reindex_relation_terms]
  simp only [coordinate_relation_term_3, coordinate_relation_term_1, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring

private theorem support_block_weight_bound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ D * p ^ m) (c : ι →
        ℤ) (ε N κ N' N₀ : ℕ)
    (hC : IntegralPolynomialModel.graded_vanishing_condition p K (bounded_monomial_subspace p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    polynomial_exponent_bound p m K (reindex_integral_polynomial_model p K e m D q) D k c ε N := by
  obtain ⟨configuration_set, h_arg_8418, h_arg_2906, h_loc_22674⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨extend_polynomial_atlas K m (p ^ m) N₀ e (fun i => c (e.symm i)) configuration_set, ?_, ?_⟩
  · have hW := bounded_configuration_coefficients N₀ κ e (fun i => c (e.symm i)) configuration_set h_arg_8418 h_arg_2906
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change finrank_adjoin_le_card_of_galois_labels p 1 a ≤ _
    rw [label_weight_eq_normalized_weight, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have h_loc_9611 : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, pow_coeff_zero,
        pow_coeff_zero] at h0
    have complex_function_pairing := h_loc_22674 A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [block_weight_bound_of_support e m D q hD x _ hx',
      configuration_polynomial_specialization N₀ e (fun i => c (e.symm i)) configuration_set h_arg_8418 u u' t _ (fun i => h_loc_9611 (e.symm i)),
      ← complex_function_pairing, hsum, hN]
    ring

theorem polynomial_degree_condition_holds_13 : polynomial_degree_condition_122 := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ h_le_8600 h_loc_21665 hV h_le_7266 hqW h_loc_84 e' ε N hK
  obtain ⟨int_109, hF, h_loc_1261⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have h_le_6114 : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ h_loc_21665
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine support_block_weight_bound e m D _ q h_le_7266 0 0 0 (2 * (W * p ^ m)) 0 0
      (int_109 _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have h_monic_44 := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (h_loc_84 _ _)
    rw [hsum] at h_monic_44
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at h_monic_44
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine support_block_weight_bound e m D _ q h_le_7266 e' 0            _ _ _ N₀ h_monic_44 ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine support_block_weight_bound e m D _ q h_le_7266 e' 1 _ _ _ 0 (h_loc_1261 _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
