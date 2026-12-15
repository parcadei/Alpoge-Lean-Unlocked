import P.FinrankRestrictSupport_M48899
import P.AevalMapSubring_M19582

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Count
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def relation_term_of_sum : Fin n ⊕ Fin (n - 1) → RelationTerm (constant_pair n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

def sign_order_of_function (hn : 1 ≤ n) : RelationTerm (constant_pair n) := ⟨(1, 0), hn⟩

theorem relation_term_of_sum_injective : Function.Injective (relation_term_of_sum (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : RelationTerm (constant_pair n) => v.1.2) h))
  · exact absurd (congrArg (fun v : RelationTerm (constant_pair n) => v.1.1) h) (by simp [relation_term_of_sum])
  · exact absurd (congrArg (fun v : RelationTerm (constant_pair n) => v.1.1) h) (by simp [relation_term_of_sum])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : RelationTerm (constant_pair n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem relation_term_ne_distinguished (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) : relation_term_of_sum s ≠ sign_order_of_function hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : RelationTerm (constant_pair n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : RelationTerm (constant_pair n) => v.1.2) h
    omega

theorem exists_relation_term_preimage (hn : 1 ≤ n) (v : RelationTerm (constant_pair n)) (wed_100 : v ≠ sign_order_of_function hn) : ∃ s,
    relation_term_of_sum s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl wed_100
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem sum_coordinates_zero_succ (hn : 1 ≤ n) (f : RelationTerm (constant_pair n) → ℝ) :
    ∑ v, f v = f (sign_order_of_function hn) + ∑ s, f (relation_term_of_sum s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (sign_order_of_function hn))]
  congr 1
  have h : Finset.univ.erase (sign_order_of_function hn) = Finset.univ.image relation_term_of_sum := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨exists_relation_term_preimage hn v, by rintro ⟨s, rfl⟩; exact relation_term_ne_distinguished hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => relation_term_of_sum_injective hab]

theorem wei_101 {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (w i)]
  simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem relation_term_weight_formula_1 (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : Mat_100 (constant_pair n)) :
    finrank_adjoin_le_card_of_galois_labels p ω a = a (sign_order_of_function hn) * (ω 1 * exists_monic_division_degree_bound p (sign_order_of_function hn)) +
      ∑ s, (a (relation_term_of_sum s) : ℝ) * (ω (relation_term_of_sum s).1.1 * exists_monic_division_degree_bound p (relation_term_of_sum s)) := by
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [wei_101, sum_coordinates_zero_succ hn]
  rfl

theorem binary_weights_one : binary_weights 1 = 0 := by simp [binary_weights]

omit [Fact p.Prime] in
theorem distinguished_term_weight_1 (hn : 1 ≤ n) : exists_monic_division_degree_bound p (sign_order_of_function hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

def sum_index_coordinate_weight (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * binary_weights (relation_term_of_sum s).1.1) * exists_monic_division_degree_bound p (relation_term_of_sum s)

theorem coordinate_weight_pos {lam : ℝ} (homogeneous_pred : 0 ≤ lam)
    (s : Fin n ⊕ Fin (n - 1)) : 0 < sum_index_coordinate_weight p n lam s := by
  have hx : 0 ≤ binary_weights (relation_term_of_sum s).1.1 := by unfold binary_weights; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (monic_division_degree_bound_pos (p := p) _)

def adjoint_exponents (a : Mat_100 (constant_pair n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (relation_term_of_sum s)

theorem restricted_exponent_apply (a : Mat_100 (constant_pair n)) (s : Fin n ⊕ Fin (n - 1)) :
    adjoint_exponents a s = a (relation_term_of_sum s) := rfl

omit [Fact p.Prime] in
theorem weighted_degree_decomposition (hn : 1 ≤ n) (lam : ℝ) (a : Mat_100 (constant_pair n)) :
    Finsupp.weight (sum_index_coordinate_weight p n lam) (adjoint_exponents a) =
      finrank_adjoin_le_card_of_galois_labels p 1 a - a (sign_order_of_function hn) * exists_monic_division_degree_bound p (sign_order_of_function hn) + lam * finrank_adjoin_le_card_of_galois_labels p binary_weights a := by
  rw [wei_101, relation_term_weight_formula_1 hn 1 a, relation_term_weight_formula_1 hn binary_weights a]
  simp only
      [restricted_exponent_apply, sum_index_coordinate_weight, Pi.one_apply, one_mul, binary_weights_one, zero_mul, mul_zero,
      zero_add]
  have h : ∀ s, (a (relation_term_of_sum s) : ℝ) *
      ((1 + lam * binary_weights (relation_term_of_sum s).1.1) * exists_monic_division_degree_bound p (relation_term_of_sum s)) =
      a (relation_term_of_sum s) * exists_monic_division_degree_bound p (relation_term_of_sum s) +
        lam * (a (relation_term_of_sum s) * (binary_weights (relation_term_of_sum s).1.1 * exists_monic_division_degree_bound p (relation_term_of_sum s))) :=
            fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fact p.Prime] in
theorem prod_coordinate_weight (lam : ℝ) :
    ∏ s, sum_index_coordinate_weight p n lam s = (1 + lam) ^ n * ∏ s, exists_monic_division_degree_bound p (relation_term_of_sum (n := n) s) := by
  simp only [sum_index_coordinate_weight, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [relation_term_of_sum, binary_weights]

theorem card_fin_sum_pred (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem geometric_sum_le_twice_pow {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem sum_coordinate_weight_le (hn : 1 ≤ n) {lam : ℝ} (homogeneous_pred : 0 ≤ lam) :
    ∑ s, sum_index_coordinate_weight p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact geometric_sum_le_twice_pow hp2 n
  have hB : ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range
        (fun j => (p : ℝ) ^ (j + 1 + 1)) (n - 1)]
    have h1 : ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [geometric_sum_le_twice_pow hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, sum_index_coordinate_weight p n lam (.inl j) = (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) /
      (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [sum_index_coordinate_weight, relation_term_of_sum, binary_weights, exists_monic_division_degree_bound]
  have eB : ∑ j : Fin (n - 1), sum_index_coordinate_weight p n lam (.inr j) = ∑ j : Fin (n - 1), (p : ℝ) ^
      (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by simp [sum_index_coordinate_weight, relation_term_of_sum, binary_weights, exists_monic_division_degree_bound]
  rw [eA, eB]
  nlinarith


theorem restricted_exponent_injective_of_fixed_weight (hn : 1 ≤ n) {a b : Mat_100 (constant_pair n)} {γ : ℝ} (ha : finrank_adjoin_le_card_of_galois_labels p 1 a = γ)
    (hb : finrank_adjoin_le_card_of_galois_labels p 1 b = γ) (h : adjoint_exponents a = adjoint_exponents b) : a = b := by
  have hs : ∀ s, a (relation_term_of_sum s) = b (relation_term_of_sum s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases wed_100 : v = sign_order_of_function hn
  · subst wed_100
    have e1 := relation_term_weight_formula_1 (p := p) hn 1 a
    have e2 := relation_term_weight_formula_1 (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := monic_division_degree_bound_pos (p := p) (sign_order_of_function hn)
    have h' : (a (sign_order_of_function hn) : ℝ) * exists_monic_division_degree_bound p (sign_order_of_function hn) = b (sign_order_of_function hn) * exists_monic_division_degree_bound p (sign_order_of_function hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := exists_relation_term_preimage hn v wed_100
    exact hs s

theorem weighted_slice_card_bound (hn : 1 ≤ n) {lam : ℝ} (homogeneous_pred : 0 ≤ lam) (e ν : ℕ) :
    ((filtered_adjoint_span p n e ν).ncard : ℝ) ≤ ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, exists_monic_division_degree_bound p (relation_term_of_sum (n := n) s))) := by
  have hw := coordinate_weight_pos (p := p) (n := n) homogeneous_pred
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg homogeneous_pred (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (filtered_adjoint_span p n e ν).ncard ≤
      {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight (sum_index_coordinate_weight p n lam) b ≤ (e : ℝ) + lam
      * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn adjoint_exponents ?_ ?_ (finite_weight_le hw _)
    · rintro a ⟨harnack_imaginary_part, polynomial_differentiation⟩
      change Finsupp.weight (sum_index_coordinate_weight p n lam) (adjoint_exponents a) ≤ (e : ℝ) + lam * ν
      rw [weighted_degree_decomposition hn, harnack_imaginary_part]
      have h0 : 0 ≤ (a (sign_order_of_function hn) : ℝ) * exists_monic_division_degree_bound p (sign_order_of_function hn) :=
        mul_nonneg (Nat.cast_nonneg _) (monic_division_degree_bound_pos (p := p) _).le
      have h2 : lam * finrank_adjoin_le_card_of_galois_labels p binary_weights a ≤ lam * ν := mul_le_mul_of_nonneg_left polynomial_differentiation.le homogeneous_pred
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact restricted_exponent_injective_of_fixed_weight hn ha hb hab
  have h2 := period_series_relation hw hT
  rw [card_fin_sum_pred hn, prod_coordinate_weight] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, sum_index_coordinate_weight p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have level_ne_one : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, exists_monic_division_degree_bound p (relation_term_of_sum (n := n) s) := Finset.prod_pos fun s _ => monic_division_degree_bound_pos (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [sum_coordinate_weight_le (p := p) hn homogeneous_pred]) _

def adjoint_monomial_1 (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) : Mat_100 (constant_pair n) :=
  Finsupp.single (sign_order_of_function hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (relation_term_of_sum s).1.2)
      + Finsupp.mapDomain relation_term_of_sum b

omit [Fact p.Prime] in
theorem relation_extension_apply (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : adjoint_monomial_1 p hn e b (relation_term_of_sum s) = b s := by
  rw [adjoint_monomial_1, Finsupp.add_apply, Finsupp.single_eq_of_ne (relation_term_ne_distinguished hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective relation_term_of_sum_injective b s

omit [Fact p.Prime] in
theorem completed_exponent_distinguished (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    adjoint_monomial_1 p hn e b (sign_order_of_function hn) = e * p ^ (n - 1) - ∑ s, b s * p ^ (relation_term_of_sum s).1.2 := by
  rw [adjoint_monomial_1, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact relation_term_ne_distinguished hn s hs),
        add_zero]

theorem completed_exponent_weight (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => exists_monic_division_degree_bound p (relation_term_of_sum s)) b < e) : finrank_adjoin_le_card_of_galois_labels p 1
        (adjoint_monomial_1 p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * exists_monic_division_degree_bound p (relation_term_of_sum s) =
      p * ((∑ s, b s * p ^ (relation_term_of_sum s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((relation_term_of_sum s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [wei_101, key] at hb
  have hM : ∑ s, b s * p ^ (relation_term_of_sum s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (relation_term_of_sum s).1.2 : ℕ) : ℝ) < p *
        ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [relation_term_weight_formula_1 hn 1, completed_exponent_distinguished]
  simp only [relation_extension_apply, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, distinguished_term_weight_1, hpn]
  push_cast
  field_simp
  ring

theorem weighted_simplex_volume_formula (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, exists_monic_division_degree_bound p (relation_term_of_sum (n := n) s)) ≤
      (bounded_weight_indices p n e).ncard := by
  have hw : ∀ s, 0 < exists_monic_division_degree_bound p (relation_term_of_sum (n := n) s) := fun s => monic_division_degree_bound_pos (p := p) _
  have h1 := special_linear_count_lower_bound hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [card_fin_sum_pred hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (adjoint_monomial_1 p hn e) (fun b hb => completed_exponent_weight hn e b hb) ?_
    ((finite_bounded_adjoint_span (p := p) (dep := constant_pair n) (e : ℝ)).subset fun a (ha : finrank_adjoin_le_card_of_galois_labels p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← relation_extension_apply (p := p) hn e b s, h, relation_extension_apply]

theorem scaled_slice_card_lt_total (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ} (he : 0 < e) (homogeneous_pred : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^
        (2 * n)) :
    d * (filtered_adjoint_span p n e ν).ncard < (bounded_weight_indices p n e).ncard := by
  have height_linear_forms_le := weighted_slice_card_bound (p := p) hn homogeneous_pred e ν
  have hei_109 := weighted_simplex_volume_formula (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h height_linear_forms_le
  have lie_bracket_eq_zero_of_ne : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg homogeneous_pred (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := lie_bracket_eq_zero_of_ne.trans_le heE
  have level_ne_one : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤ (1 + lam) ^ n * (e : ℝ) ^
        (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos level_ne_one n).le (pow_nonneg lie_bracket_eq_zero_of_ne.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, exists_monic_division_degree_bound p (relation_term_of_sum (n := n) s) := Finset.prod_pos fun s _ => monic_division_degree_bound_pos (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) *
      (E ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, exists_monic_division_degree_bound p (relation_term_of_sum (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, exists_monic_division_degree_bound p (relation_term_of_sum (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (filtered_adjoint_span p n e ν).ncard : ℕ) : ℝ) < (bounded_weight_indices p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left height_linear_forms_le (Nat.cast_nonneg d)).trans_lt (hmid.trans_le hei_109)
  exact_mod_cast hfin

end Count

theorem weighted_index_estimate : polynomial_atlas_condition_16 := by
  intro n d e ν lam hn he homogeneous_pred h
  exact prime_weight_criterion n d e ν fun p _ => scaled_slice_card_lt_total (p := p) hn he homogeneous_pred h

end ExplicitBounds_1.PolynomialGrowthBounds

end
