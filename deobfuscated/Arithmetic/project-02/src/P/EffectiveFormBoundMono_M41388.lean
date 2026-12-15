import P.ModelLiftingPrinciples_M30599
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1

variable {g n N : ℕ} {co : Fin N → sta_100 n}

private def monomial_preimage (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (q : sta_100 n) (hq : q ∈ Set.range co) : Fin N :=
  (Equiv.ofInjective co co_mul_vec_eq_map_of_real_mul_vec).symm ⟨q, hq⟩

private theorem coordinate_preimage_spec (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (q : sta_100 n) (hq : q ∈ Set.range co) :
    co (monomial_preimage co_mul_vec_eq_map_of_real_mul_vec q hq) = q :=
  Equiv.apply_ofInjective_symm co_mul_vec_eq_map_of_real_mul_vec ⟨q, hq⟩

private def standard_monomial_pair (g : ℕ) (k : Fin (Genus_1.bounded_standard_monomials g).card) : ℕ × ℤ := ((Genus_1.bounded_standard_monomials g).equivFin.symm k).1

private theorem coordinate_index_injective (g : ℕ) : Function.Injective (standard_monomial_pair g) :=
  Subtype.val_injective.comp (Genus_1.bounded_standard_monomials g).equivFin.symm.injective

private theorem range_eq_standard_monomials (g : ℕ) : Set.range (standard_monomial_pair g) = Genus_1.bounded_standard_monomials g := by
  ext q
  refine ⟨fun ⟨k, hk⟩ => hk ▸ ((Genus_1.bounded_standard_monomials g).equivFin.symm k).2, fun hq => ⟨(Genus_1.bounded_standard_monomials g).equivFin ⟨q, hq⟩, ?_⟩⟩
  simp [standard_monomial_pair]

private theorem standard_monomial_inl_mem_range (hrange : Set.range co = bounded_standard_monomials g n) (k : Fin (Genus_1.bounded_standard_monomials g).card) :
    Sum.inl (standard_monomial_pair g k) ∈ Set.range co := by
  rw [hrange, bounded_standard_monomials, Finset.mem_coe, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← range_eq_standard_monomials]
  exact ⟨k, rfl⟩

private def standard_monomial_index_1 (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (hrange : Set.range co = bounded_standard_monomials g n)
    (k : Fin (Genus_1.bounded_standard_monomials g).card) : Fin N :=
  monomial_preimage co_mul_vec_eq_map_of_real_mul_vec _ (standard_monomial_inl_mem_range hrange k)

private def exists_normalized_discrete_valuation {A : Type} [CommRing A] (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (z : Fin N → A) (i : Fin n) (j : ℕ) : A :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : sta_100 n) ∈ Set.range co then z (monomial_preimage co_mul_vec_eq_map_of_real_mul_vec _ h) else 0

private def indexed_coordinate_polynomial_1 {τ : Type} (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    MvPolynomial τ ℤ :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : sta_100 n) ∈ Set.range co then X (v (monomial_preimage co_mul_vec_eq_map_of_real_mul_vec _ h)) else 0

private theorem eval_rename_injective_coordinates {τ A : Type} [CommRing A] (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (v : Fin N → τ) (x : τ → A)
    (i : Fin n) (j : ℕ) : aeval x (indexed_coordinate_polynomial_1 co_mul_vec_eq_map_of_real_mul_vec v i j) = exists_normalized_discrete_valuation co_mul_vec_eq_map_of_real_mul_vec (x ∘ v) i j := by
  unfold indexed_coordinate_polynomial_1 exists_normalized_discrete_valuation
  split_ifs <;> simp

private abbrev polynomial_coordinate_space_1 (g N : ℕ) : Type := Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)

private def standard_monomial_coordinate_family (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (hrange : Set.range co = bounded_standard_monomials g n) :
    Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (2 * g + 3) → polynomial_coordinate_space_1 g N :=
  Sum.map (standard_monomial_index_1 co_mul_vec_eq_map_of_real_mul_vec hrange) (Sum.map (standard_monomial_index_1 co_mul_vec_eq_map_of_real_mul_vec hrange) id)

private def extended_coordinate_family_1 (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (hrange : Set.range co = bounded_standard_monomials g n) :
    Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (2 * g) → polynomial_coordinate_space_1 g N :=
  Sum.elim (fun k => Sum.inl (standard_monomial_index_1 co_mul_vec_eq_map_of_real_mul_vec hrange k)) fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))

private def standard_monomial_coordinate_1 (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (hrange : Set.range co = bounded_standard_monomials g n) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (2 * g)) ℤ) (i : Fin n) (l : ℕ) :
    MvPolynomial (polynomial_coordinate_space_1 g N) ℤ :=
  C ((small g ^ e : ℕ) : ℤ) * indexed_coordinate_polynomial_1 co_mul_vec_eq_map_of_real_mul_vec Sum.inl i l -
    ∑ j ∈ Finset.range (4 * g + 2), rename (extended_coordinate_family_1 co_mul_vec_eq_map_of_real_mul_vec hrange) (T l j) * indexed_coordinate_polynomial_1 co_mul_vec_eq_map_of_real_mul_vec (Sum.inr ∘ Sum.inl) i j

private def eqns (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (hrange : Set.range co = bounded_standard_monomials g n) (S : Finset ℕ)
    (P₁ : Fin (geometric_bound_le_ack g) → MvPolynomial (Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (2 * g)) ℤ) :
    Fin (geometric_bound_le_ack g) ⊕ (Fin n × Fin (4 * g + 2)) ⊕ (Fin n × Fin (4 * g + 2)) → MvPolynomial (polynomial_coordinate_space_1 g N) ℤ :=
  Sum.elim (fun i => rename (standard_monomial_coordinate_family co_mul_vec_eq_map_of_real_mul_vec hrange) (P₁ i)) (Sum.elim (fun a => standard_monomial_coordinate_1 co_mul_vec_eq_map_of_real_mul_vec hrange e T a.1 a.2)
    fun a => if (a.2 : ℕ) ∈ S then indexed_coordinate_polynomial_1 co_mul_vec_eq_map_of_real_mul_vec (Sum.inr ∘ Sum.inl) a.1 a.2 else 0)

private theorem effective_form_bound_mono {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded_1 s p) (hst : s ≤ t) :
    Bounded_1 t p :=
  (bombieri_lang_height_conjecture_holds_1 σ σ s t p p).1 hst h

private theorem lte_100 (x : ℕ) : x < ex x := by
  unfold ex
  calc x < x + 2 := by omega
    _ = (x + 2) ^ 1 := (pow_one _).symm
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem add_two_sq_le_ex (x : ℕ) : (x + 2) ^ 2 ≤ ex x :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem genus_bound_monotone : Monotone ex := fun a b h => by
  unfold ex
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem le_iterate_ex (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (lte_100 _).le

private theorem iterate_ex_mono {k k' x x' : ℕ} (hk : k ≤ k') (hx : x ≤ x') : ex^[k] x ≤ ex^[k'] x' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact genus_bound_monotone.iterate k (hx.trans (le_iterate_ex d x'))

private theorem monotone_geometric_bound : Monotone geometric_bound_le_ack := fun a b h => by
  unfold geometric_bound_le_ack
  exact iterate_ex_mono (iterate_ex_mono le_rfl h) h

private theorem height_bound_lower_bounds (g n : ℕ) :
    geometric_bound_le_ack g + n * (4 * g + 2) + n * (4 * g + 2) ≤ number_field_height_bound_1 g n ∧ geometric_bound_le_ack g + (4 * g + 4) ≤ number_field_height_bound_1 g n := by
  set H := geometric_bound_le_ack (g + n)
  have h₁ : geometric_bound_le_ack g ≤ H := monotone_geometric_bound (by omega)
  have h₂ : g + n ≤ H := le_iterate_ex _ _
  have h₃ : (H + 2) ^ 2 ≤ ex H := add_two_sq_le_ex H
  have h₄ : (ex H + 2) ^ 2 ≤ ex (ex H) := add_two_sq_le_ex _
  have h₅ : ex (ex H) ≤ number_field_height_bound_1 g n := by
    show ex (ex H) ≤ ex (ex (ex H))
    exact (lte_100 _).le
  have h₆ : (H + 2) ^ 4 ≤ ex (ex H) := by
    calc (H + 2) ^ 4 = ((H + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex H + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex H) := h₄
  have hg : g ≤ H := by omega
  have hn : n ≤ H := by omega
  have h₇ : n * (4 * g + 2) ≤ H * (4 * H + 2) := Nat.mul_le_mul hn (by omega)
  constructor
  · nlinarith
  · nlinarith

private theorem bounded_zero_1 {σ : Type} (s : ℕ) : Bounded_1 s (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ s s 0 0).2.1

private theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 i

private theorem bounded_int_const {σ : Type} (s : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ s) : Bounded_1 s (C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ s s 0 0).2.2.2.1 m hm

private theorem bounded_neg {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 s P) : Bounded_1 s (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ s s P P).2.2.2.2.1 h

private theorem bounded_add_2 {σ : Type} {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 s P) (hQ : Bounded_1 s Q) :
    Bounded_1 (s + 1) (P + Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ s s P Q).2.2.2.2.2.1 hP hQ

private theorem mv_polynomial_mul_bounded_add {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 s P) (hQ : Bounded_1 t Q) :
    Bounded_1 (s + t) (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ s t P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename_of_le {σ τ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 s P) (f : σ → τ) :
    Bounded_1 s (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ s s P P).2.2.2.2.2.2.2.2.2.1 h f

private theorem bounded_sum_of_card_le_pow_two {σ τ : Type} {s : ℕ} (t : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ t, Bounded_1 s (f i)) : Bounded_1 (s + t.card) (∑ i ∈ t, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f h).1

private theorem bounded_coordinate_polynomial {τ : Type} (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    Bounded_1 1 (indexed_coordinate_polynomial_1 co_mul_vec_eq_map_of_real_mul_vec v i j) := by
  unfold indexed_coordinate_polynomial_1
  split_ifs
  · simpa using bounded_int_const (σ := τ) 1 1 (by norm_num)
  · exact degree_coeff_bound_variable _
  · exact bounded_zero_1 1

private theorem exists_bounded_polynomial_system {ι σ : Type} [Fintype ι] {m B : ℕ} (hm : Fintype.card ι ≤ m)
    (Q : ι → MvPolynomial σ ℤ) (hQ : ∀ a, Bounded_1 B (Q a)) :
    ∃ P : Fin m → MvPolynomial σ ℤ, (∀ k, Bounded_1 B (P k)) ∧
      ∀ {A : Type} [CommRing A] (x : σ → A), (∀ k, aeval x (P k) = 0) ↔ ∀ a, aeval x (Q a) = 0 := by
  classical
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨Function.extend f Q 0, fun k => ?_, fun x => ⟨fun h a => ?_, fun h k => ?_⟩⟩
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact hQ a
    · rw [Function.extend_apply' _ _ _ hk]
      exact bounded_zero_1 B
  · have := h (f a)
    rwa [f.injective.extend_apply] at this
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact h a
    · rw [Function.extend_apply' _ _ _ hk]
      simp

private theorem standard_monomial_coordinate_bound (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (hrange : Set.range co = bounded_standard_monomials g n) (S : Finset ℕ)
    (P₁ : Fin (geometric_bound_le_ack g) → MvPolynomial (Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (2 * g + 3)) ℤ)
    (hP₁ : ∀ i, Bounded_1 (geometric_bound_le_ack g) (P₁ i)) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (2 * g)) ℤ) (he : small g ^ e ≤ 2 ^ geometric_bound_le_ack g)
    (hT : ∀ l j, Bounded_1 (geometric_bound_le_ack g) (T l j)) (a) : Bounded_1 (geometric_bound_le_ack g + (4 * g + 4)) (eqns co_mul_vec_eq_map_of_real_mul_vec hrange S P₁ e T a) := by
  rcases a with i | a | a
  · exact effective_form_bound_mono (bounded_rename_of_le (hP₁ i) _) (by omega)
  · have h₁ : Bounded_1 (geometric_bound_le_ack g + 1) (C ((small g ^ e : ℕ) : ℤ) * indexed_coordinate_polynomial_1 co_mul_vec_eq_map_of_real_mul_vec (Sum.inl : Fin N → polynomial_coordinate_space_1 g N) a.1 a.2) :=
      mv_polynomial_mul_bounded_add (bounded_int_const _ _ (by simpa using he)) (bounded_coordinate_polynomial co_mul_vec_eq_map_of_real_mul_vec _ _ _)
    have h₂ := bounded_sum_of_card_le_pow_two (Finset.range (4 * g + 2))
      (fun j => rename (extended_coordinate_family_1 co_mul_vec_eq_map_of_real_mul_vec hrange) (T a.2 j) * indexed_coordinate_polynomial_1 co_mul_vec_eq_map_of_real_mul_vec (Sum.inr ∘ Sum.inl : Fin N → polynomial_coordinate_space_1 g N) a.1 j)
      fun j _ => mv_polynomial_mul_bounded_add (bounded_rename_of_le (hT _ _) _) (bounded_coordinate_polynomial co_mul_vec_eq_map_of_real_mul_vec _ _ _)
    rw [Finset.card_range] at h₂
    have := bounded_add_2 (effective_form_bound_mono h₁ (by omega : geometric_bound_le_ack g + 1 ≤ geometric_bound_le_ack g + 1 + (4 * g + 2))) (bounded_neg h₂)
    rw [← sub_eq_add_neg] at this
    exact effective_form_bound_mono this (by omega)
  · show Bounded_1 _ (if (a.2 : ℕ) ∈ S then _ else _)
    split_ifs
    · exact effective_form_bound_mono (bounded_coordinate_polynomial co_mul_vec_eq_map_of_real_mul_vec _ _ _) (by omega)
    · exact bounded_zero_1 _

private theorem coordinate_factor_map {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (D : CyclicInvariantDivisor A g n) (q : sta_100 n) :
    (D.map ρ).eval2_pderiv_sum_smul_map q = ρ (D.eval2_pderiv_sum_smul_map q) := by
  rcases q with q | q <;> simp [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, CyclicInvariantDivisor.map, FixedPairDecomposition.map, FixedPairDecomposition.c]

private theorem standard_monomial_inr_mem_range (hrange : Set.range co = bounded_standard_monomials g n) (i : Fin n) {j : ℕ} (degree_budget : j ≠ 0)
    (hj : j < 4 * g + 2) : (Sum.inr (i, j) : sta_100 n) ∈ Set.range co := by
  rw [hrange, bounded_standard_monomials, Finset.mem_coe, Finset.inr_mem_disjSum]
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  omega

private theorem coordinate_factor_eq (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (hrange : Set.range co = bounded_standard_monomials g n) {A : Type} [CommRing A]
    (D : CyclicInvariantDivisor A g n) (i : Fin n) (hD : D.val i 0 = 1) {j : ℕ} (hj : j < 4 * g + 2) :
    exists_normalized_discrete_valuation co_mul_vec_eq_map_of_real_mul_vec (D.eval2_pderiv_sum_smul_map ∘ co) i j = D.val i j := by
  unfold exists_normalized_discrete_valuation
  split_ifs with h₀ h
  · rw [h₀, hD]
  · simp [coordinate_preimage_spec, CyclicInvariantDivisor.eval2_pderiv_sum_smul_map]
  · exact absurd (standard_monomial_inr_mem_range hrange i h₀ hj) h

private theorem generating_point_derivation {A : Type} [CommRing A] (p : ℕ → A) (y : A⸨X⸩) (K : ℕ)
    (hy : ∀ j, K ≤ j → y.coeff (-(j : ℤ)) = 0) :
    value_1 p y = ∑ j ∈ Finset.range K, y.coeff (-(j : ℤ)) * p j := by
  unfold value_1
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (show y.coeff (-(j : ℤ)) * p j = 0 by rw [hy j (by omega), zero_mul])

private theorem coeff_neg_eq_zero_of_unit_multiplier {L R : Type} [CommRing L] [CommRing R] (ρ : L →+* R) (C : FixedPairDecomposition L g)
    (hC : C.BlockNormalForm) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : has_unit_multiplier 1 Φ) {l : ℕ} (hl : l < 4 * g + 2) (j : ℕ)
    (hj : 4 * g + 2 ≤ j) : (Φ ((C.map ρ).f l)).coeff (-(j : ℤ)) = 0 := by
  refine (hΦ (-(l : ℤ)) _ fun m hm => ?_).1 _ (by omega)
  have := hC l (m + l) (by omega)
  simp only [FixedPairDecomposition.c, add_sub_cancel_right] at this
  simp [FixedPairDecomposition.map, this]

private theorem standard_monomial_substitution_bound (co_mul_vec_eq_map_of_real_mul_vec : Function.Injective co) (hrange : Set.range co = bounded_standard_monomials g n) (S : Finset ℕ)
    (P₁ : Fin (geometric_bound_le_ack g) → MvPolynomial (Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (Genus_1.bounded_standard_monomials g).card ⊕ Fin (2 * g)) ℤ) {L R : Type} [CommRing L]
    [CommRing R] (ρ : L →+* R) (M : CyclicInvariantDivisor L g n) (hM : ∀ i, M.val i 0 = 1) (z : Fin N → R) (b : Fin (2 * g) → R)
    (u : Fin 3 → R) :
    (∀ a, aeval (Sum.elim (ρ ∘ M.eval2_pderiv_sum_smul_map ∘ co) (Sum.elim z (Fin.append b u))) (eqns co_mul_vec_eq_map_of_real_mul_vec hrange S P₁ e T a) = 0) ↔
      (∀ k, aeval (Sum.elim (ρ ∘ M.toFixedPairDecomposition.exists_embedding_tensor_retraction (standard_monomial_pair g))
        (Sum.elim (z ∘ standard_monomial_index_1 co_mul_vec_eq_map_of_real_mul_vec hrange) (Fin.append b u))) (P₁ k) = 0) ∧
      (∀ (i : Fin n) (l : Fin (4 * g + 2)), (small g : R) ^ e * ρ (M.val i l) =
        ∑ j ∈ Finset.range (4 * g + 2),
          aeval (Sum.elim (ρ ∘ M.toFixedPairDecomposition.exists_embedding_tensor_retraction (standard_monomial_pair g)) b) (T l j) * exists_normalized_discrete_valuation co_mul_vec_eq_map_of_real_mul_vec z i j) ∧
      (∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ∈ S → exists_normalized_discrete_valuation co_mul_vec_eq_map_of_real_mul_vec z i j = 0) := by
  have h₁ : Sum.elim (ρ ∘ M.eval2_pderiv_sum_smul_map ∘ co) (Sum.elim z (Fin.append b u)) ∘ standard_monomial_coordinate_family co_mul_vec_eq_map_of_real_mul_vec hrange =
      Sum.elim (ρ ∘ M.toFixedPairDecomposition.exists_embedding_tensor_retraction (standard_monomial_pair g)) (Sum.elim (z ∘ standard_monomial_index_1 co_mul_vec_eq_map_of_real_mul_vec hrange) (Fin.append b u)) := by
    funext v
    rcases v with k | k | k <;> simp [standard_monomial_coordinate_family, standard_monomial_index_1, coordinate_preimage_spec, CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, FixedPairDecomposition.exists_embedding_tensor_retraction]
  have h₂ : Sum.elim (ρ ∘ M.eval2_pderiv_sum_smul_map ∘ co) (Sum.elim z (Fin.append b u)) ∘ extended_coordinate_family_1 co_mul_vec_eq_map_of_real_mul_vec hrange =
      Sum.elim (ρ ∘ M.toFixedPairDecomposition.exists_embedding_tensor_retraction (standard_monomial_pair g)) b := by
    funext v
    rcases v with k | k <;> simp [extended_coordinate_family_1, standard_monomial_index_1, coordinate_preimage_spec, CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, FixedPairDecomposition.exists_embedding_tensor_retraction]
  have h₃ : Sum.elim (ρ ∘ M.eval2_pderiv_sum_smul_map ∘ co) (Sum.elim z (Fin.append b u)) ∘ Sum.inl = (M.map ρ).eval2_pderiv_sum_smul_map ∘ co := by
    funext p
    simp [coordinate_factor_map]
  have h₄ : Sum.elim (ρ ∘ M.eval2_pderiv_sum_smul_map ∘ co) (Sum.elim z (Fin.append b u)) ∘ (Sum.inr ∘ Sum.inl) = z := by
    funext p
    simp
  simp only [Sum.forall, eqns, Sum.elim_inl, Sum.elim_inr, aeval_rename, h₁, Prod.forall, standard_monomial_coordinate_1, map_sub, map_mul,
    map_sum, aeval_C, eval_rename_injective_coordinates, h₂, h₃, h₄, sub_eq_zero, apply_ite (aeval _), map_zero, ite_eq_right_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => forall_congr' fun l => ?_) Iff.rfl)
  rw [coordinate_factor_eq co_mul_vec_eq_map_of_real_mul_vec hrange (M.map ρ) i (by simp [CyclicInvariantDivisor.map, hM]) l.2]
  simp [CyclicInvariantDivisor.map]

theorem standard_monomial_condition : abstract_premise := by
  intro finite_condition_of_radial_contraction finite_valuation_data linear admissibility_condition_2 transfer g n N S₀ co hg h_loc_5334 co_mul_vec_eq_map_of_real_mul_vec hrange S hS
  obtain ⟨P₁, h_arg_14676, hP₁⟩ :=
    finite_condition_of_radial_contraction.form g _ S₀ (standard_monomial_pair g) hg h_loc_5334 (coordinate_index_injective g) (range_eq_standard_monomials g) S hS
  obtain ⟨e, T, he, hle_123, hT⟩ := transfer g _ S₀ (standard_monomial_pair g) hg h_loc_5334 (coordinate_index_injective g) (range_eq_standard_monomials g)
  obtain ⟨P, hPb, hP⟩ := exists_bounded_polynomial_system (m := number_field_height_bound_1 g n) (B := number_field_height_bound_1 g n)
    (by have := (height_bound_lower_bounds g n).1; simp; omega) (eqns co_mul_vec_eq_map_of_real_mul_vec hrange S P₁ e T)
    fun a => effective_form_bound_mono (standard_monomial_coordinate_bound co_mul_vec_eq_map_of_real_mul_vec hrange S P₁ h_arg_14676 e T he hle_123 a) (height_bound_lower_bounds g n).2
  refine ⟨P, hPb, fun L R _ _ _ ρ M hM z b => ?_⟩
  have first_period_eq : ∀ i, M.val i 0 = 1 := fun i => (hM.2.2 i).1
  simp only [hP, standard_monomial_substitution_bound co_mul_vec_eq_map_of_real_mul_vec hrange S P₁ e T ρ M first_period_eq]
  obtain ⟨hiff, hsub⟩ := hP₁ L R ρ M.toFixedPairDecomposition hM.1 (z ∘ standard_monomial_index_1 co_mul_vec_eq_map_of_real_mul_vec hrange) b
  have hunit : IsUnit ((small g : R) ^ e) := by
    have h₀ : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simpa using ((isUnit_iff_ne_zero.mpr h₀).map ρ).pow e
  have com_102 : ∀ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, has_unit_multiplier 1 Φ →
      Φ ((M.toFixedPairDecomposition.map ρ).fif_100 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ (p : ℕ → R) (l : ℕ), l < 4 * g + 2 →
      ∑ j ∈ Finset.range (4 * g + 2), aeval (Sum.elim (ρ ∘ M.toFixedPairDecomposition.exists_embedding_tensor_retraction (standard_monomial_pair g)) b) (T l j) * p j =
        (small g : R) ^ e * value_1 p (Φ ((M.toFixedPairDecomposition.map ρ).f l)) := by
    intro Φ hΦ hn p l hl
    rw [generating_point_derivation p _ (4 * g + 2) (coeff_neg_eq_zero_of_unit_multiplier ρ M.toFixedPairDecomposition hM.1.2.1 Φ hΦ hl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT L R ρ M.toFixedPairDecomposition b Φ hM.1 hΦ hn l (by omega) j]
    ring
  refine ⟨⟨?_, ?_⟩, fun u hu u' hu' => hsub hu.1 hu'.1⟩
  · rintro ⟨D, ⟨hcs, h_loc_17076, Φ, ⟨hiso, h_loc_18413⟩, hn⟩, rfl⟩
    obtain ⟨u, hu⟩ := hiff.1 ⟨D.toFixedPairDecomposition, hcs, by
      funext k
      simp [standard_monomial_index_1, coordinate_preimage_spec, CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, FixedPairDecomposition.exists_embedding_tensor_retraction]⟩
    refine ⟨u, hu, fun i l => ?_, fun i j hj => ?_⟩
    · have h_loc_8654 : D.val i 0 = 1 := (h_loc_17076.2 i).1
      rw [com_102 Φ hiso.1 hn _ l l.2]
      congr 1
      have h₁ := h_loc_18413 i l
      simp only [CyclicInvariantDivisor.map, Function.comp_apply] at h₁
      rw [h₁, generating_point_derivation _ _ (4 * g + 2) (coeff_neg_eq_zero_of_unit_multiplier ρ M.toFixedPairDecomposition hM.1.2.1 Φ hiso.1 l.2),
        generating_point_derivation _ _ (4 * g + 2) (coeff_neg_eq_zero_of_unit_multiplier ρ M.toFixedPairDecomposition hM.1.2.1 Φ hiso.1 l.2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [coordinate_factor_eq co_mul_vec_eq_map_of_real_mul_vec hrange D i h_loc_8654 (Finset.mem_range.1 hj)]
    · rw [coordinate_factor_eq co_mul_vec_eq_map_of_real_mul_vec hrange D i (h_loc_17076.2 i).1 j.2]
      refine (h_loc_17076.2 i).2.1 j ?_
      rw [show D.card_mul_error_le = S from hcs.1.2.2.1]
      exact hj
  · rintro ⟨u, hu, hV, hG⟩
    obtain ⟨D', hcs, h_le_7921⟩ := hiff.2 ⟨u, hu⟩
    have h_loc_15962 : D'.theta_value_entry_nonvanishing := hcs.1.2.1
    have h_loc_11985 : D'.card_mul_error_le = S := hcs.1.2.2.1
    obtain ⟨Φ, hiso, hn⟩ := hcs.1.2.2.2
    have is_unit_of_matrix_base_change := ((admissibility_condition_2 L g n M hg hM.2).2.2.2.2.2.2 R ρ).1
    have h_loc_10454 : (M.toFixedPairDecomposition.map ρ).theta_value_entry_nonvanishing := is_unit_of_matrix_base_change.1
    have hex := fun i => ((finite_valuation_data R g _ h_loc_10454).2 _ (is_unit_of_matrix_base_change.2 i)).2.2.2.2.2 D' 1 Φ h_loc_15962 hiso
    choose p' hp' using fun i => (hex i).1.exists
    refine ⟨⟨D', p'⟩, ⟨hcs, ⟨h_loc_15962, fun i => (hp' i).1⟩, Φ, ⟨hiso, fun i j => (hp' i).2 j⟩, hn⟩, ?_⟩
    funext p
    obtain ⟨q, hq⟩ : ∃ q, co p = q := ⟨_, rfl⟩
    have hmem : q ∈ bounded_standard_monomials g n := by rw [← hq, ← Finset.mem_coe, ← hrange]; exact ⟨p, rfl⟩
    show CyclicInvariantDivisor.eval2_pderiv_sum_smul_map _ (co p) = z p
    rw [hq]
    rcases q with q | ⟨i, j⟩
    · rw [bounded_standard_monomials, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← range_eq_standard_monomials] at hmem
      obtain ⟨k, rfl⟩ := hmem
      have hk : standard_monomial_index_1 co_mul_vec_eq_map_of_real_mul_vec hrange k = p := co_mul_vec_eq_map_of_real_mul_vec ((coordinate_preimage_spec co_mul_vec_eq_map_of_real_mul_vec _ _).trans hq.symm)
      have h₁ := congrFun h_le_7921 k
      simp only [FixedPairDecomposition.exists_embedding_tensor_retraction, Function.comp_apply, hk] at h₁
      simpa [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map] using h₁
    · rw [bounded_standard_monomials, Finset.inr_mem_disjSum] at hmem
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hmem
      have hz : exists_normalized_discrete_valuation co_mul_vec_eq_map_of_real_mul_vec z i j = z p := by
        unfold exists_normalized_discrete_valuation
        split_ifs with h₀ h₁
        · omega
        · exact congrArg z (co_mul_vec_eq_map_of_real_mul_vec ((coordinate_preimage_spec co_mul_vec_eq_map_of_real_mul_vec _ _).trans hq.symm))
        · exact absurd ⟨p, hq⟩ h₁
      show p' i j = z p
      rw [← hz]
      refine (linear R g D' (p' i) hg h_loc_15962).2 (M.toFixedPairDecomposition.map ρ) 1 Φ (exists_normalized_discrete_valuation co_mul_vec_eq_map_of_real_mul_vec z i) h_loc_10454 hiso
        (fun j hj => ⟨(hp' i).1.2.1 j hj, ?_⟩) (fun l hl => ?_) j (by omega)
      · rw [h_loc_11985] at hj
        have := (hS.2 j hj).2
        exact hG i ⟨j, by omega⟩ hj
      · apply hunit.mul_left_cancel
        rw [← (hp' i).2 l, ← com_102 Φ hiso.1 hn _ l (by omega)]
        exact hV i ⟨l, by omega⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
