module
public import P.ExistsCommonDenominatorInAlgebraAdjoin_M00661
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
open MvPolynomial w_arith.V.EffectiveForm_1

namespace IntegralEvaluation

section Bounds
variable {σ : Type}

theorem bounded_of_lift {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem bounded_constant_of_nat_abs_le {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m hm

theorem bounded_const_pow {N e b : ℕ} (h : N ^ e ≤ b) : Bounded_1 b (C ((N : ℤ) ^ e) : MvPolynomial σ ℤ) := by
  refine bounded_constant_of_nat_abs_le ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact h.trans (Nat.lt_two_pow_self).le

theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  have h := bounded_constant_of_nat_abs_le (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at h

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

theorem bounded_neg {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 hP

theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow_1 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

end Bounds

theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_of_lift h hb, he⟩

theorem invariant_siegel_family_mono_4 {E : FinitelyIndexedField} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.Inv_100 g w) :
    E.Inv_100 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_of_size_mono h (hw.2.2 l)⟩

theorem alg_of_size_normalized_eval {G : ℕ → ℕ} (hS : CommonModulusApproximation_1 G) (E : FinitelyIndexedField) {ι : Type} (w : ι → E.K) {g' : ℕ}
    (hw : ∀ l, Alg_102 g' E.y (w l)) {q : MvPolynomial ι ℤ} (hq : Bounded_1 g' q) :
    Alg_102 (G g') E.y (aeval w q) :=
  (hS.1.2.1 E g' ι).1 w _ hw ⟨q, 1, hq, bounded_of_variable_or_constant g', by simp, by simp⟩

theorem aeval_aeval_eq_composite {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (Q : MvPolynomial σ ℤ) : aeval w (aeval base Q) = aeval (fun j => aeval w (base j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP => simp only [map_mul, hP, aeval_X]

theorem aeval_eval_polynomial {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (x : MvPolynomial ι ℤ) (q : Polynomial (MvPolynomial σ ℤ)) :
    aeval w (q.eval₂ (aeval base).toRingHom x) =
      q.eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w x) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  exact aeval_aeval_eq_composite w base _

theorem aeval_mem_rat_adjoin_range {K ι : Type} [Field K] [CharZero K] (c : ι → K) (Q : MvPolynomial ι ℤ) :
    aeval c Q ∈ rat_adjoin_range c := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P j hP => rw [map_mul, aeval_X]; exact mul_mem hP (Algebra.subset_adjoin ⟨j, rfl⟩)

section scaled_space
variable {σ : Type}

def scaled_monic_auxiliary_polynomial (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) : Polynomial (MvPolynomial σ ℤ) :=
  Polynomial.X ^ D - ∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * Polynomial.X ^ (i : ℕ)

theorem scaled_polynomial_monic_and_degree (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) :
    (scaled_monic_auxiliary_polynomial D N A).Monic ∧ (scaled_monic_auxiliary_polynomial D N A).natDegree = D := by
  have hlt : (∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) *
      Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ D : Polynomial (MvPolynomial σ ℤ)).degree := by
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  refine ⟨(Polynomial.monic_X_pow D).sub_of_left hlt, ?_⟩
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [scaled_monic_auxiliary_polynomial, Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

theorem bounded_scaled_polynomial_coeff {D N b : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    (hA : ∀ i : Fin D, Bounded_1 b (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i)) (k : ℕ) :
    Bounded_1 b ((scaled_monic_auxiliary_polynomial D N A).coeff k) := by
  rw [scaled_monic_auxiliary_polynomial, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < D
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => by simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hj)
      (by simp)]
    have h_ne_93 : k ≠ D := by omega
    simp only [h_ne_93, ↓reduceIte, zero_sub]
    exact bounded_neg (hA ⟨k, hk⟩)
  · rw [Finset.sum_eq_zero (fun j _ => by simp only [ite_eq_right_iff]; intro h; omega), sub_zero]
    split_ifs
    · exact bounded_of_variable_or_constant b
    · exact bounded_zero_1 b

theorem scaled_polynomial_eval_eq_zero {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {D N : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    {a : Fin D → K} (hA : ∀ i, (N : K) * a i = φ (A i)) {p : K} (hp : p ^ D = ∑ i : Fin D, a i * p ^ (i : ℕ)) :
    (scaled_monic_auxiliary_polynomial D N A).eval₂ φ ((N : K) * p) = 0 := by
  have hC : ∀ e : ℕ, φ (C ((N : ℤ) ^ e)) = (N : K) ^ e := by
    intro e
    rw [map_pow C, map_pow φ, map_natCast C, map_natCast φ]
  have h_loc_5629 : ∀ i : Fin D, φ (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * ((N : K) * p) ^ (i : ℕ) =
      (N : K) ^ D * (a i * p ^ (i : ℕ)) := by
    intro i
    rw [map_mul, hC, ← hA, mul_pow]
    have hD : (N : K) ^ D = (N : K) ^ (D - 1 - (i : ℕ)) * (N : K) * (N : K) ^ (i : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [hD]
    ring
  rw [scaled_monic_auxiliary_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [Finset.sum_congr rfl fun i _ => h_loc_5629 i, ← Finset.mul_sum, ← hp, mul_pow, sub_self]

def polynomial_degree_transform (e N : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ Finset.range (e + 1), Polynomial.C (C ((N : ℤ) ^ (e - i)) * q.coeff i) * Polynomial.X ^ i

theorem eval_scaled_polynomial_2 {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {e : ℕ} (N : ℕ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : q.natDegree ≤ e) (x : K) :
    (polynomial_degree_transform e N q).eval₂ φ ((N : K) * x) = (N : K) ^ e * q.eval₂ φ x := by
  rw [polynomial_degree_transform, Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hq),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow C, map_pow φ,
    map_natCast C, map_natCast φ, mul_pow]
  have he : (N : K) ^ e = (N : K) ^ (e - i) * (N : K) ^ i := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  ring

end scaled_space
end IntegralEvaluation

open IntegralEvaluation in
theorem algebraic_siegel_value_bound (G : ℕ → ℕ) (hG : Num_100 G) (hS : CommonModulusApproximation_1 G) (hM : EquivariantVectorCovectorFamily G) (E : FinitelyIndexedField) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.Inv_100 g w) (hu : Bounded_1 g u)
    (hζ : IsAlgebraic ℚ (aeval w u)) (M : ProjectiveImageCriterion (G g) w) :
    ∃ (N : ℕ) (W : Polynomial (MvPolynomial (Option (Fin M.dim)) ℤ)) (den : MvPolynomial (Fin M.dim) ℤ)
      (num : ι → Polynomial (MvPolynomial (Fin M.dim) ℤ)),
      0 < N ∧ N ≤ G^[40] g ∧ height_polynomial_bound (G^[40] g) W ∧ Bounded_1 (G^[40] g) den ∧ den ≠ 0 ∧
      specialization_relation (aeval w u) (fun j => aeval w (M.base j)) ((N : E.K) * aeval w M.prim) W ∧
      ∀ l, aeval (fun j => aeval w (M.base j)) den * w l =
        (num l).eval₂ (aeval fun j => aeval w (M.base j)).toRingHom ((N : E.K) * aeval w M.prim) := by
  classical
  obtain ⟨hτ, -, hwl⟩ := hw
  obtain ⟨hdim, -, hbase, hprim, hnum, stable_subspace_of_commuting_span, hden⟩ := M.size
  have hg1 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have hw1 : ∀ l, Alg_102 (G g) E.y (w l) := fun l => alg_of_size_mono hg1 (hwl l)
  set t : Fin M.dim → E.K := fun j => aeval w (M.base j) with ht
  set p : E.K := aeval w M.prim with hp
  set ζ : E.K := aeval w u with h_arg_9354
  have hqp : M.minimal.eval₂ (aeval t).toRingHom p = 0 := by
    have h := (M.polynomial_tower_condition_2 M.minimal).2 dvd_rfl
    rw [RingHom.mem_ker, aeval_eval_polynomial] at h
    exact h
  obtain ⟨D, β, hD0, h_le_3096, hβ, h_loc_8719, hind⟩ := exists_denominator_of_monic_relation hζ M.indep M.minimal M.mapped_monic hqp
  have h_le_4780 : D ≤ G g := h_le_3096.trans stable_subspace_of_commuting_span.1
  have hβ' : ∀ i, β i ∈ gen (fun o : Option (Fin M.dim) => o.elim ζ t) :=
    fun i => IntermediateField.algebra_adjoin_le_adjoin ℚ _ (hβ i)
  have nor_101 : ∀ o : Option (Fin M.dim), Alg_102 (G^[2] g) E.y (o.elim ζ t) := by
    intro o
    cases o with
    | none => exact alg_of_size_normalized_eval hS E w hw1 (bounded_of_lift hg1 hu)
    | some j => exact alg_of_size_normalized_eval hS E w hw1 (hbase j)
  have ten_101 : ∀ i ≤ D, Alg_102 (G^[3] g) E.y (p ^ i) := by
    intro i hi
    have hb : Bounded_1 (G^[2] g) (M.prim ^ i) :=
      bounded_of_lift (hG.mat_101 (i := 1) (hi.trans h_le_4780) le_rfl) (bounded_pow_1 hprim i)
    have h := alg_of_size_normalized_eval hS E w (fun l => alg_of_size_mono (hG.le_iterate_of_growth 2 g) (hwl l)) hb
    rw [map_pow] at h
    exact h
  have hcF : E.Inv_100 (G^[3] g) (fun o : Option (Fin M.dim) => o.elim ζ t) := by
    refine ⟨hτ.trans (hG.le_iterate_of_growth 3 g), ?_, fun o => alg_of_size_mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl) (nor_101 o)⟩
    rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt hdim (hG.weight_lt_of_boundary_bound (G g)))).trans (hG.iterate_le_size_add_mul (i := 2) (by norm_num) le_rfl)
  have h_loc_4881 : E.Inv_100 (G^[3] g) (fun i : Fin D => p ^ (i : ℕ)) :=
    ⟨hτ.trans (hG.le_iterate_of_growth 3 g), by rw [Fintype.card_fin]; exact h_le_4780.trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl),
      fun i => ten_101 i i.2.le⟩
  have hlo_136 : p ^ D ∈ Submodule.span (gen fun o : Option (Fin M.dim) => o.elim ζ t)
      (Set.range fun i : Fin D => p ^ (i : ℕ)) := by
    have h : p ^ D = ∑ i : Fin D, (⟨-β i, neg_mem (hβ' i)⟩ : gen fun o : Option (Fin M.dim) => o.elim ζ t) •
        p ^ (i : ℕ) := by
      rw [eq_neg_of_add_eq_zero_left h_loc_8719, Finset.sum_range (fun i => β i * p ^ i), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change -(β i * p ^ (i : ℕ)) = (-β i) * p ^ (i : ℕ)
      ring
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨a, ha, hpa⟩ := hS.1.2.2.2.2.2.1 E (G^[3] g) (Option (Fin M.dim)) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun i : Fin D => p ^ (i : ℕ)) (p ^ D) hcF h_loc_4881 (ten_101 D le_rfl) hlo_136
  have h_loc_16313 : ∀ j : Fin D, a j = -β j := by
    have h0 := hind (fun i => if h : i < D then a ⟨i, h⟩ + β i else 0)
      (fun i hi => by simp only [hi, ↓reduceDIte]; exact add_mem (ha _).1 (hβ' i)) (by
        rw [Finset.sum_range (fun i => (if h : i < D then a ⟨i, h⟩ + β i else 0) * p ^ i)]
        simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, add_mul, Finset.sum_add_distrib]
        rw [← hpa, ← Finset.sum_range (fun i => β i * p ^ i)]
        exact h_loc_8719)
    intro j
    have h := h0 j j.2
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta] at h
    exact eq_neg_of_add_eq_zero_left h
  have h1 : Alg_102 (G^[2] g) E.y (1 : E.K) := by
    have h := alg_of_size_normalized_eval hS E w hw1 (bounded_of_variable_or_constant (G g))
    rw [map_one] at h
    exact h
  have h0 : Alg_102 (G^[2] g) E.y (0 : E.K) := by
    have h := alg_of_size_normalized_eval hS E w hw1 (bounded_zero_1 (G g))
    rw [map_zero] at h
    exact h
  have h_loc_19667 : G^[2] g ≤ G^[4] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have h_le_1990 : D ≤ G^[4] g := h_le_4780.trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)
  have h_loc_12629 : E.Inv_100 (G^[4] g) (fun valuation_threshold_1 : Fin D × Fin D => if valuation_threshold_1.1 = valuation_threshold_1.2 then (1 : E.K) else 0) := by
    refine ⟨hτ.trans (hG.le_iterate_of_growth 4 g), ?_, fun valuation_threshold_1 => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      exact (hG.mat_101 (i := 1) h_le_4780 h_le_4780).trans h_loc_19667
    · show Alg_102 (G^[4] g) E.y (if valuation_threshold_1.1 = valuation_threshold_1.2 then (1 : E.K) else 0)
      split_ifs
      · exact alg_of_size_mono h_loc_19667 h1
      · exact alg_of_size_mono h_loc_19667 h0
  have haF : E.Inv_100 (G^[4] g) a :=
    ⟨hτ.trans (hG.le_iterate_of_growth 4 g), by rw [Fintype.card_fin]; exact h_le_1990, fun j => (ha j).2⟩
  obtain ⟨N, A, lie_103, h_le_6503, h_loc_23078, h_mem_1609⟩ := hM E (G^[4] g) (Option (Fin M.dim)) (Fin D) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun valuation_threshold_1 : Fin D × Fin D => if valuation_threshold_1.1 = valuation_threshold_1.2 then (1 : E.K) else 0) a
    (invariant_siegel_family_mono_4 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) hcF) h_loc_12629 haF (by rw [Fintype.card_fin]; exact h_le_1990)
    ⟨fun j => ⟨-β j, neg_mem (hβ j)⟩, fun s => by simp [h_loc_16313 s]⟩
  have hA' : ∀ s, (N : E.K) * a s = (aeval fun o : Option (Fin M.dim) => o.elim ζ t).toRingHom (A s) := by
    intro s
    rw [h_mem_1609 s]
    simp
  have polynomial_valuation_data : N ≤ G^[5] g := h_le_6503
  have h_le_5760 : ∀ e ≤ G^[5] g, N ^ e ≤ G^[6] g := fun e he => hG.pow_le_span_bounded_monomials polynomial_valuation_data he
  have matrix_submodule_geometry : D ≤ G^[5] g := h_le_4780.trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)
  have real_log_identity : G g ≤ G^[5] g := hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl
  have h_le_6345 : ∀ x y, x ≤ G^[6] g → y ≤ G^[6] g → x + y ≤ G^[40] g :=
    fun x y hx hy => hG.up (hG.lev_100 hx hy) (by norm_num)
  obtain ⟨h_loc_23711, h_loc_999⟩ := scaled_polynomial_monic_and_degree D N A
  refine ⟨N, scaled_monic_auxiliary_polynomial D N A, C ((N : ℤ) ^ G g) * M.den, fun l => polynomial_degree_transform (G g) N (M.num l), lie_103,
    hG.up polynomial_valuation_data (by norm_num), ⟨?_, fun k => ?_⟩, ?_, ?_, ⟨h_loc_23711, by rw [h_loc_999]; exact hD0, ?_, ?_⟩, fun l => ?_⟩
  · rw [h_loc_999]
    exact h_le_4780.trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)
  · refine bounded_scaled_polynomial_coeff (fun i => ?_) k
    refine bounded_of_lift (h_le_6345 _ _ le_rfl le_rfl) (mv_polynomial_mul_bounded_add (bounded_const_pow ?_) (bounded_of_lift ?_ (h_loc_23078 i)))
    · exact (Nat.pow_le_pow_right lie_103 (by omega)).trans (h_le_5760 D matrix_submodule_geometry)
    · exact hG.iterate_le_size_add_mul (i := 5) (by norm_num) le_rfl
  · refine bounded_of_lift (h_le_6345 _ _ le_rfl le_rfl) (mv_polynomial_mul_bounded_add (bounded_const_pow (h_le_5760 _ real_log_identity)) (bounded_of_lift ?_ hden))
    exact hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl
  · refine mul_ne_zero ?_ M.den_ne_zero
    rw [Ne, C_eq_zero]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 lie_103.ne')
  · exact scaled_polynomial_eval_eq_zero _ hA' hpa
  · intro R hR h_loc_23339 k _ ω hω
    rw [h_loc_999] at hR
    have h_loc_16179 : ∀ i < D, aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) = 0 := by
      have h := hind (fun i => aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) * (N : E.K) ^ i)
        (fun i _ => mul_mem (IntermediateField.algebra_adjoin_le_adjoin ℚ _ (aeval_mem_rat_adjoin_range _ _))
          (pow_mem (natCast_mem _ N) i)) (by
          have hR' := h_loc_23339
          unfold eval_nested_mv_polynomial at hR'
          rw [Polynomial.eval₂_eq_sum_range' _ hR] at hR'
          rw [← hR']
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          ring)
      intro i hi
      exact (mul_eq_zero.1 (h i hi)).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.2 lie_103.ne'))
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < D
    · exact specialize_integer_polynomial_relation hζ M.indep (h_loc_16179 i hi) k ω hω
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · have hdl := M.den_mul l
    rw [RingHom.mem_ker, map_sub, map_mul, aeval_aeval_eq_composite, aeval_X, aeval_eval_polynomial, sub_eq_zero] at hdl
    rw [eval_scaled_polynomial_2 _ N (hnum l).2.1 p, ← hdl, map_mul, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_natCast]
    ring

end w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
