module
public import P.JacobianSystem_M69832
public import P.SmoothHomogeneousFamily_M54617
public import P.EffectiveFormBoundedMono_M72438

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AnalyticHypotheses w_arith.AbelianHeights_1 Fintype
open scoped Nat

variable {g M : ℕ}

section Bounds

variable {σ : Type}

private theorem polynomial_bounded_mono_1 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : Bounded_1 a P) : Bounded_1 b P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b P P).1 hab h

private theorem bounded_constant_mul {a : ℕ} (m : ℕ) {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P) :
    Bounded_1 (m + a) (C (m : ℤ) * P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ m a (C (m : ℤ)) P).2.2.2.2.2.2.1
    ((bombieri_lang_height_conjecture_holds_1 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)) hP

private theorem bounded_indicator_sum {ι : Type} [Fintype ι] {a : ℕ} (p : ι → Prop) [DecidablePred p]
    (f : ι → MvPolynomial σ ℤ) (h : ∀ i, Bounded_1 a (f i)) :
    Bounded_1 (a + Fintype.card ι) (∑ i, if p i then f i else 0) := by
  refine ((bombieri_lang_height_conjecture_holds_1 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun i _ => ?_).1
  split_ifs
  · exact h i
  · exact (bombieri_lang_height_conjecture_holds_1 σ σ a a 0 0).2.1

end Bounds

private theorem sum_over_fibers_3 {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (h_le_7084 : A →+* B) (h_le_7728 : B →+* R) (pr : X → L) (f : X → A) (w : L → R) :
    ∑ p, h_le_7728 (h_le_7084 (∑ x, if pr x = p then f x else 0)) * w p = ∑ x, h_le_7728 (h_le_7084 (f x)) * w (pr x) := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [apply_ite h_le_7084, apply_ite h_le_7728, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem relation_quotient_derivative {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (D : Derivation B K K)
    (y : ι → K) {c : ι} (hc : y c ≠ 0) : ∀ (n : ℕ) (β : Fin n → ι),
    y c ^ (n + 2) * D (relation_term_combination y β / y c ^ n) =
      ∑ i, relation_term_combination y (Function.update β i c) * (y c * D (y (β i)) - y (β i) * D (y c))
  | 0, β => by simp [relation_term_combination]
  | n + 1, β => by
    have ih := relation_quotient_derivative D y hc n (Fin.tail β)
    have hm : relation_term_combination y β = y (β 0) * relation_term_combination y (Fin.tail β) := by
      rw [relation_term_combination, Fin.prod_univ_succ]
      rfl
    have e : relation_term_combination y β / y c ^ (n + 1) = y (β 0) / y c * (relation_term_combination y (Fin.tail β) / y c ^ n) := by
      rw [hm]
      field_simp
      ring
    have key : y c ^ (n + 1 + 2) * (y (β 0) / y c * D (relation_term_combination y (Fin.tail β) / y c ^ n) +
        relation_term_combination y (Fin.tail β) / y c ^ n * D (y (β 0) / y c)) =
        y (β 0) * (y c ^ (n + 2) * D (relation_term_combination y (Fin.tail β) / y c ^ n)) +
        relation_term_combination y (Fin.tail β) * y c * (y c ^ 2 * D (y (β 0) / y c)) := by
      field_simp
      ring
    have h0 : relation_term_combination y (Function.update β 0 c) = y c * relation_term_combination y (Fin.tail β) := by
      rw [relation_term_combination, Fin.prod_univ_succ, Function.update_self, ← Fin.tail_update_zero β c]
      rfl
    have hs : ∀ i : Fin n, relation_term_combination y (Function.update β i.succ c) =
        y (β 0) * relation_term_combination y (Function.update (Fin.tail β) i c) := by
      intro i
      rw [relation_term_combination, Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm, ← Fin.tail_update_succ]
      rfl
    have hsum : ∑ i, y (β 0) * (relation_term_combination y (Function.update (Fin.tail β) i c) *
        (y c * D (y (Fin.tail β i)) - y (Fin.tail β i) * D (y c))) =
        ∑ i : Fin n, relation_term_combination y (Function.update β i.succ c) * (y c * D (y (β i.succ)) - y (β i.succ) * D (y c)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hs]
        simp only [Fin.tail]
        ring
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, key, ih, sq_mul_derivation_div D (y (β 0)) hc, Fin.sum_univ_succ,
      h0, Finset.mul_sum, hsum]
    ring

theorem period_generating_point_data {G : ℕ → ℕ} (hG : Num_100 G) (hA : polynomial_growth_condition_2 G) {s : ℕ} {T : FramedConeData g M}
    (hL : polynomial_level_condition g M) (hs : FramedConeSizeBound T s) {N : ℕ} (lie_103 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r)
    (P : GeneratingPointData (T.polynomial_level_index_type N k) (Der_100 g M) g (period_scalar_of_rank_data_1 (g := g) M))
    (h_loc_13041 : ∀ j f, P.deriv j f = period_coord_derivation j f) (hPc : P.index_eq = period_generator M)
    (h_mem_1051 : P.volume = period_scalar_1 g T.c) (c₀ : Der_100 g M) (n : ℕ) (hn : n ≤ G^[21] s)
    (E : Fin g → Der_100 g M) (j : Fin g) (β : Fin n → Der_100 g M) :
    ∃ (C : (Fin (n + 2) → Der_100 g M) → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (e m : ℕ),
      (∀ γ, Bounded_1 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m ∧ m ∣ (G^[10] s)! ∧
      algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation m k) ^ e *
        (period_scalar_of_rank_data_1 M c₀ ^ (n + 2) * P.field E j (relation_term_combination (period_scalar_of_rank_data_1 (g := g) M) β / period_scalar_of_rank_data_1 M c₀ ^ n)) =
        ∑ γ, algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (C γ)) * relation_term_combination (period_scalar_of_rank_data_1 (g := g) M) γ := by
  classical
  choose Q hQb hQ using fun a => period_scalar_bound_of_prime_power_window hG hA hL hs k P h_loc_13041 hPc h_mem_1051 E j a c₀
  set m : ℕ := 2 ^ g * ((G^[2] s)!) ^ 2 with hm
  set word : Fin n × (Der_100 g M × Der_100 g M) → Fin (n + 2) → Der_100 g M :=
    fun x => Fin.append (Function.update β x.1 c₀) ![x.2.1, x.2.2] with h_loc_15247
  have hgs : g ≤ s := by have := hs.level; omega
  have polynomial_data_16 : (G^[2] s)! ≤ G^[3] s := Num_100.factorial_mul_exp_pow_le hG le_rfl
  have h_loc_9908 : m ≤ G^[5] s := by
    have h2g : 2 ^ g ≤ G^[4] s := (pow_le_pow_right₀ (by norm_num) hgs).trans
      ((Num_100.two_pow_succ_le_of_scale_separation hG (i := 0) le_rfl).trans (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl))
    have submodule_norm_bounds : ((G^[2] s)!) ^ 2 ≤ G^[4] s := by rw [sq]; exact Num_100.mat_101 hG polynomial_data_16 polynomial_data_16
    exact Num_100.mat_101 hG h2g submodule_norm_bounds
  have h_lt_203 : 0 < m := by positivity
  refine ⟨fun γ => ∑ x, if word x = γ then C (m : ℤ) * Q (β x.1) x.2 else 0, 2, m, fun γ => ?_, ?_, h_lt_203,
    Nat.dvd_factorial h_lt_203 (h_loc_9908.trans (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl)), ?_⟩
  · have hcard : Fintype.card (Fin n × (Der_100 g M × Der_100 g M)) ≤ G^[22] s := by
      rw [Fintype.card_prod (Fin n), Fintype.card_prod (Der_100 g M) (Der_100 g M), Fintype.card_fin]
      have hcc := hs.card_derivation_rank_conditions_le
      have h1 : card (Der_100 g M) * card (Der_100 g M) ≤ G^[21] s :=
        (Nat.mul_le_mul hcc hcc).trans ((Num_100.mat_101 hG (i := 0) le_rfl le_rfl).trans
          (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl))
      exact Num_100.mat_101 hG hn h1
    have h_loc_5629 : ∀ x : Fin n × (Der_100 g M × Der_100 g M),
        Bounded_1 (G^[8] s) (C (m : ℤ) * Q (β x.1) x.2) := fun x =>
      polynomial_bounded_mono_1 (Num_100.lev_100 hG (h_loc_9908.trans (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl)) le_rfl)
        (bounded_constant_mul m (hQb (β x.1) x.2))
    exact polynomial_bounded_mono_1 ((Num_100.lev_100 hG (Num_100.iterate_le_size_add_mul hG (show 8 ≤ 22 by norm_num) le_rfl) hcard).trans
      (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl)) (bounded_indicator_sum _ _ h_loc_5629)
  · exact (show 2 ≤ 1000 by norm_num).trans ((Num_100.thousand_le_majorant hG s).trans (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl))
  · have h_loc_3142 : ∀ x, relation_term_combination (period_scalar_of_rank_data_1 (g := g) M) (word x) =
        relation_term_combination (period_scalar_of_rank_data_1 (g := g) M) (Function.update β x.1 c₀) *
          (period_scalar_of_rank_data_1 M x.2.1 * period_scalar_of_rank_data_1 M x.2.2) := by
      intro x
      rw [h_loc_15247]
      simp [relation_term_combination, Fin.prod_univ_add, Fin.prod_univ_two]
    rw [FramedConeData.map_character_coordinate, relation_quotient_derivative (P.field E j) (period_scalar_of_rank_data_1 M)
      (characteristic_ideal_ne_zero M c₀) n β, sum_over_fibers_3 (Ideal.Quotient.mk T.cone.I)
      (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g)) word, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = (m : period_scalar_algebra g) * relation_term_combination (period_scalar_of_rank_data_1 (g := g) M) (Function.update β i c₀) *
          ((m : period_scalar_algebra g) * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) ^ 2 *
            (period_scalar_of_rank_data_1 M c₀ * P.field E j (period_scalar_of_rank_data_1 M (β i)) -
              period_scalar_of_rank_data_1 M (β i) * P.field E j (period_scalar_of_rank_data_1 M c₀))) := by ring
      _ = _ := by
        rw [hQ (β i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [h_loc_3142]
        simp only [map_mul, map_natCast]
        ring

end w_arith.AbelianHeights_1.PolynomialRelations_11
